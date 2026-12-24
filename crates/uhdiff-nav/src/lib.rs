//! Go to definition for editors and review tools, built on uhdiff's resolved graphs.
//!
//! [`Index::build`] parses a working tree with every language adapter uhdiff ships, resolves
//! its calls and type references the way `uh graph --layer both` does, and keeps two lists:
//!
//! * every [`Definition`]: functions, methods, bodyless declarations, and types with their
//!   [`DefinitionKind`] (`struct`, `class`, `interface`, `enum` or `alias`);
//! * every resolved [`Reference`]: a name on a line that uhdiff bound to one or more
//!   definitions, such as a call to `retry` on line 9 of `src/sync.rs`.
//!
//! [`Index::definition`] answers "where is this name on this line defined?": with the resolved
//! targets when uhdiff bound that name on that line, and otherwise with the definitions of that
//! name, the ones in the same file first. That is the part of a language server a code review
//! needs, without one per language.

extern crate alloc;

use alloc::collections::BTreeMap;
use core::cmp::Ordering;
use core::iter;
use core::mem;
use std::collections::HashMap;
use std::fs;
use std::io;
use std::path::Path;

use uhdiff_cpp::CppAdapter;
use uhdiff_go::GoAdapter;
use uhdiff_hir::hir::TypeKind;
use uhdiff_hir::language::Registry;
use uhdiff_java::JavaAdapter;
use uhdiff_pipeline::pipeline::{self, BoundaryMode, DagLayer, DagOptions};
use uhdiff_proto::ProtoAdapter;
use uhdiff_python::PythonAdapter;
use uhdiff_report::{Dag, DagNode, DagNodeKind};
use uhdiff_rust::RustAdapter;
use uhdiff_starlark::StarlarkAdapter;
use uhdiff_swift::SwiftAdapter;
use uhdiff_ts::{TsAdapter, TsxAdapter};
use uhdiff_zig::ZigAdapter;

/// Builds the [`Registry`] with every language adapter uhdiff ships.
#[must_use]
pub fn registry() -> Registry {
    let mut registry = Registry::new();
    registry.register(GoAdapter::default());
    registry.register(RustAdapter::default());
    registry.register(PythonAdapter::default());
    registry.register(JavaAdapter::default());
    registry.register(TsAdapter::default());
    registry.register(TsxAdapter::default());
    registry.register(TsAdapter::javascript());
    registry.register(TsxAdapter::javascript());
    registry.register(CppAdapter::default());
    registry.register(StarlarkAdapter::default());
    registry.register(ProtoAdapter::default());
    registry.register(SwiftAdapter::default());
    registry.register(ZigAdapter::default());
    registry
}

/// What a [`Definition`] declares.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum DefinitionKind {
    /// A function or method with a body.
    Function,
    /// A bodyless method declaration: an interface, trait, protocol or abstract method.
    Declaration,
    /// A struct, record or message type.
    Struct,
    /// A class.
    Class,
    /// An interface, trait, protocol or service.
    Interface,
    /// An enum or tagged union.
    Enum,
    /// A type alias or named defined type.
    Alias,
}

impl DefinitionKind {
    /// A short lowercase label (`"function"`, `"struct"`, ...).
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Function => "function",
            Self::Declaration => "declaration",
            Self::Struct => "struct",
            Self::Class => "class",
            Self::Interface => "interface",
            Self::Enum => "enum",
            Self::Alias => "alias",
        }
    }

    /// Whether this is a type rather than a function.
    #[must_use]
    pub const fn is_type(self) -> bool {
        !matches!(self, Self::Function | Self::Declaration)
    }

    /// The kind of a type graph node.
    const fn of_type(kind: Option<TypeKind>) -> Self {
        match kind {
            Some(TypeKind::Class) => Self::Class,
            Some(TypeKind::Interface) => Self::Interface,
            Some(TypeKind::Enum) => Self::Enum,
            Some(TypeKind::Alias) => Self::Alias,
            Some(TypeKind::Struct) | None => Self::Struct,
        }
    }
}

/// One definition in the working tree.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Definition {
    /// The name a reader would search for (`"retry"`, `"Editor"`): the last segment of the
    /// qualified name.
    pub name: String,
    /// uhdiff's qualified name (`"src/sync.rs::Engine.retry"`).
    pub qualified_name: String,
    /// What it declares.
    pub kind: DefinitionKind,
    /// File path relative to the indexed root, with `/` separators.
    pub file: String,
    /// 1-based first line of the definition.
    pub start_line: u32,
    /// 1-based last line of the definition.
    pub end_line: u32,
    /// Whether it is a test, as `uh graph` marks one: by the language's own marker (`#[test]`,
    /// `XCTest`, a Zig `test` block) or by the file it is in.
    pub is_test: bool,
}

/// A name on a line that uhdiff resolved to one or more definitions.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Reference {
    /// File path relative to the indexed root.
    pub file: String,
    /// 1-based line of the reference.
    pub line: u32,
    /// The name as it appears on that line (the definition's [`Definition::name`]).
    pub name: String,
    /// Indexes into [`Index::definitions`], in ascending order.
    pub targets: Vec<usize>,
}

/// Definitions and resolved references of a working tree.
#[derive(Debug, Clone, Default)]
pub struct Index {
    /// Every definition, sorted by file and line.
    definitions: Vec<Definition>,
    /// Every resolved reference, sorted by file and line.
    references: Vec<Reference>,
    /// Definition indexes by [`Definition::name`].
    by_name: HashMap<String, Vec<usize>>,
    /// Reference indexes by `(file, line, name)`.
    by_place: HashMap<(String, u32, String), usize>,
}

impl Index {
    /// Parses and resolves every supported file under `root` (tests included).
    ///
    /// # Errors
    ///
    /// Returns an error when `root` cannot be read.
    pub fn build(root: &Path) -> io::Result<Self> {
        let mut options = DagOptions::new(true);
        options.layer = DagLayer::Both;
        options.boundaries = BoundaryMode::None;
        let dag = pipeline::build_dag(root, &registry(), &options)?;
        let mut builder = Builder::of(&dag);
        builder.place_names(root);
        Ok(builder.finish())
    }

    /// Reads definitions and references from a call graph and its `companion_types_dag`.
    ///
    /// A graph has the line each call starts on and the name of what it reaches. Only
    /// [`Self::build`], which has the source too, puts a reference on the line its name is
    /// written on, under the name written there.
    #[must_use]
    pub fn from_dag(dag: &Dag) -> Self {
        Builder::of(dag).finish()
    }

    /// Every definition, sorted by file and line.
    #[must_use]
    pub fn definitions(&self) -> &[Definition] {
        &self.definitions
    }

    /// Every resolved reference, sorted by file and line.
    #[must_use]
    pub fn references(&self) -> &[Reference] {
        &self.references
    }

    /// The definitions named `name`, in file and line order.
    pub fn named<'index>(&'index self, name: &str) -> impl Iterator<Item = &'index Definition> {
        self.by_name
            .get(name)
            .into_iter()
            .flatten()
            .filter_map(|&idx| self.definitions.get(idx))
    }

    /// The reference uhdiff resolved for `name` on `line` of `file`, if any.
    #[must_use]
    pub fn reference(&self, file: &str, line: u32, name: &str) -> Option<&Reference> {
        self.by_place
            .get(&(file.to_owned(), line, name.to_owned()))
            .and_then(|&idx| self.references.get(idx))
    }

    /// Where `name` on `line` of `file` is defined.
    ///
    /// The resolved targets when uhdiff bound that name on that line; otherwise every
    /// definition of that name, those in `file` first, leaving out the one `line` itself
    /// declares when there are others.
    #[must_use]
    pub fn definition(&self, file: &str, line: u32, name: &str) -> Vec<&Definition> {
        if let Some(found) = self.reference(file, line, name) {
            let targets: Vec<&Definition> = found
                .targets
                .iter()
                .filter_map(|&idx| self.definitions.get(idx))
                .collect();
            if !targets.is_empty() {
                return targets;
            }
        }
        let mut named: Vec<&Definition> = self.named(name).collect();
        named.sort_by_key(|def| def.file != file);
        if named.len() > 1 {
            named.retain(|def| def.file != file || def.start_line != line);
        }
        named
    }
}

/// Collects definitions and references from one or two graphs.
#[derive(Debug, Default)]
struct Builder {
    /// Definitions in insertion order.
    definitions: Vec<Definition>,
    /// Definition index by qualified name, per graph (`false` = calls, `true` = types).
    ids: HashMap<(bool, String), usize>,
    /// The files of the module-level code that runs calls, by its node's ID. It is no
    /// definition, but the names in it are references.
    initializers: HashMap<String, String>,
    /// `(file, line, name) -> targets` while building.
    references: HashMap<(String, u32, String), Vec<usize>>,
}

impl Builder {
    /// Reads `dag` and its `companion_types_dag`.
    fn of(dag: &Dag) -> Self {
        let mut builder = Self::default();
        builder.add(dag, false);
        if let Some(types) = dag.companion_types_dag.as_deref() {
            builder.add(types, true);
        }
        builder
    }

    /// Moves each reference to where its name is written, as the files under `root` have it: a
    /// link of a chain over several lines (`.retry()` two lines under `client`) to its own
    /// line, a call through an alias (`use retry as again`) to the alias, and a constructor
    /// to the name of the type it makes.
    fn place_names(&mut self, root: &Path) {
        let mut sources: HashMap<String, Source> = HashMap::new();
        let mut placed: HashMap<(String, u32, String), Vec<usize>> = HashMap::new();
        let unplaced: BTreeMap<(String, u32, String), Vec<usize>> =
            mem::take(&mut self.references).into_iter().collect();
        for ((file, line, name), targets) in unplaced {
            let source = sources
                .entry(file.clone())
                .or_insert_with(|| Source::read(&root.join(&file)));
            let mut spots = source.written(line, &name);
            if spots.is_empty() {
                let owners = targets
                    .iter()
                    .filter_map(|&at| self.definitions.get(at))
                    .filter_map(|def| constructed(&def.qualified_name));
                spots = source.written_as(line, &name, owners);
            }
            if spots.is_empty() {
                spots.push((line, name));
            }
            for (at, written) in spots {
                let all = placed.entry((file.clone(), at, written)).or_default();
                for &target in &targets {
                    if !all.contains(&target) {
                        all.push(target);
                    }
                }
            }
        }
        self.references = placed;
    }

    /// Adds the nodes and edges of `dag`.
    fn add(&mut self, dag: &Dag, types: bool) {
        for node in &dag.nodes {
            self.add_node(node, types);
        }
        // Calls within a recursive group are kept apart from the graph's edges.
        for edge in dag.edges.iter().chain(&dag.intra_scc_edges) {
            let from_id = edge.from_member.as_deref().unwrap_or(&edge.from);
            let to_id = edge.to_member.as_deref().unwrap_or(&edge.to);
            let caller_file = self
                .ids
                .get(&(types, from_id.to_owned()))
                .and_then(|&from| self.definitions.get(from))
                .map(|def| &def.file)
                .or_else(|| self.initializers.get(from_id));
            let Some(&to) = self.ids.get(&(types, to_id.to_owned())) else {
                continue;
            };
            let (Some(source), Some(target)) = (caller_file, self.definitions.get(to)) else {
                continue;
            };
            let (file, name) = (source.clone(), target.name.clone());
            for &line in &edge.call_lines {
                let targets = self
                    .references
                    .entry((file.clone(), line, name.clone()))
                    .or_default();
                if !targets.contains(&to) {
                    targets.push(to);
                }
            }
        }
    }

    /// Adds the definitions behind one graph node (one per member of a recursive group).
    fn add_node(&mut self, node: &DagNode, types: bool) {
        if node.is_initializer {
            let _replaced: Option<String> =
                self.initializers.insert(node.id.clone(), node.file.clone());
            return;
        }
        let kind_of = |kind: DagNodeKind, type_kind: Option<TypeKind>| {
            if types {
                DefinitionKind::of_type(type_kind)
            } else if kind == DagNodeKind::Declaration {
                DefinitionKind::Declaration
            } else {
                DefinitionKind::Function
            }
        };
        if node.member_spans.is_empty() {
            self.push(
                types,
                Definition {
                    name: short_name(&node.id).to_owned(),
                    qualified_name: node.id.clone(),
                    kind: kind_of(node.kind, node.type_kind),
                    file: node.file.clone(),
                    start_line: node.start_line,
                    end_line: node.end_line,
                    is_test: node.is_test,
                },
            );
            return;
        }
        for member in &node.member_spans {
            if member.is_initializer {
                let _replaced: Option<String> = self
                    .initializers
                    .insert(member.id.clone(), member.file.clone());
                continue;
            }
            self.push(
                types,
                Definition {
                    name: short_name(&member.id).to_owned(),
                    qualified_name: member.id.clone(),
                    kind: kind_of(member.kind, member.type_kind),
                    file: member.file.clone(),
                    start_line: member.start_line,
                    end_line: member.end_line,
                    // The graph marks a recursive group as a whole.
                    is_test: node.is_test,
                },
            );
        }
    }

    /// Records one definition, unless its graph already has it.
    fn push(&mut self, types: bool, definition: Definition) {
        let key = (types, definition.qualified_name.clone());
        if self.ids.contains_key(&key) {
            return;
        }
        let _previous = self.ids.insert(key, self.definitions.len());
        self.definitions.push(definition);
    }

    /// Sorts everything into an [`Index`].
    fn finish(self) -> Index {
        let mut order: Vec<usize> = (0..self.definitions.len()).collect();
        order.sort_by(|&left, &right| {
            let (Some(first), Some(second)) =
                (self.definitions.get(left), self.definitions.get(right))
            else {
                return Ordering::Equal;
            };
            (&first.file, first.start_line, &first.name).cmp(&(
                &second.file,
                second.start_line,
                &second.name,
            ))
        });
        let mut new_index = vec![0_usize; self.definitions.len()];
        for (new, &old) in order.iter().enumerate() {
            if let Some(slot) = new_index.get_mut(old) {
                *slot = new;
            }
        }
        let mut slots: Vec<Option<Definition>> = self.definitions.into_iter().map(Some).collect();
        let definitions: Vec<Definition> = order
            .iter()
            .filter_map(|&old| slots.get_mut(old).and_then(Option::take))
            .collect();

        let mut references: Vec<Reference> = self
            .references
            .into_iter()
            .map(|((file, line, name), found)| {
                let mut targets: Vec<usize> = found
                    .into_iter()
                    .filter_map(|old| new_index.get(old).copied())
                    .collect();
                targets.sort_unstable();
                targets.dedup();
                Reference {
                    file,
                    line,
                    name,
                    targets,
                }
            })
            .collect();
        references.sort_by(|first, second| {
            (&first.file, first.line, &first.name).cmp(&(&second.file, second.line, &second.name))
        });

        let mut by_name: HashMap<String, Vec<usize>> = HashMap::new();
        for (idx, def) in definitions.iter().enumerate() {
            by_name.entry(def.name.clone()).or_default().push(idx);
        }
        let by_place = references
            .iter()
            .enumerate()
            .map(|(idx, found)| ((found.file.clone(), found.line, found.name.clone()), idx))
            .collect();
        Index {
            definitions,
            references,
            by_name,
            by_place,
        }
    }
}

/// How far under the start of a chain its last links are looked for.
const MAX_CHAIN_LINES: usize = 200;

/// A file's lines, for finding where a name is written.
#[derive(Debug, Default)]
struct Source {
    /// The lines, without their ends.
    lines: Vec<String>,
    /// What each alias in the file (`retry as again`) stands for.
    aliases: HashMap<String, Vec<String>>,
}

impl Source {
    /// Reads `path`; an unreadable file has no lines.
    fn read(path: &Path) -> Self {
        let text = fs::read(path).unwrap_or_default();
        let lines: Vec<String> = String::from_utf8_lossy(&text)
            .lines()
            .map(str::to_owned)
            .collect();
        let mut aliases: HashMap<String, Vec<String>> = HashMap::new();
        for line in lines.iter().filter(|line| line.contains(" as ")) {
            let words: Vec<&str> = words(line).map(|(_, word)| word).collect();
            for three in words.windows(3) {
                if let [name, "as", alias] = three {
                    aliases
                        .entry((*alias).to_owned())
                        .or_default()
                        .push((*name).to_owned());
                }
            }
        }
        Self { lines, aliases }
    }

    /// Where `name` is written for a call that starts on 1-based `line`: on that line, and by
    /// the links of the same chain on the lines under it. Lines inside the brackets of an
    /// argument or a closure are not the chain's own.
    fn written(&self, line: u32, name: &str) -> Vec<(u32, String)> {
        let start = usize::try_from(line).unwrap_or(1).saturating_sub(1);
        let mut found = Vec::new();
        let Some(first) = self.lines.get(start) else {
            return found;
        };
        if words(first).any(|(_, word)| word == name) {
            found.push((line, name.to_owned()));
        }
        let is_link = |at: usize| self.lines.get(at).is_some_and(|text| begins_link(text));
        let mut depth = nesting(first);
        // `send(client` with `.get()` under it: the chain itself is in the brackets.
        let level = if is_link(start.saturating_add(1)) {
            depth
        } else {
            0_i32
        };
        for (offset, text) in self
            .lines
            .iter()
            .skip(start)
            .take(MAX_CHAIN_LINES)
            .enumerate()
            .skip(1)
        {
            let at = start.saturating_add(offset);
            if depth <= level && !is_link(at) {
                break;
            }
            let own = text.trim_start_matches([' ', '\t', ')', ']', '}']);
            let closed = nesting(text.strip_suffix(own).unwrap_or_default());
            let called =
                words(own).any(|(before, word)| word == name && matches!(before, Some('.' | '>')));
            if depth.saturating_add(closed) == level && called {
                let below = u32::try_from(offset).unwrap_or(0);
                found.push((line.saturating_add(below), name.to_owned()));
            }
            depth = depth.saturating_add(nesting(text));
            if depth < level {
                break;
            }
        }
        found
    }

    /// Where a call at 1-based `line` that reaches something called `name` writes another name
    /// for it: an alias of it, or a type in `constructs`, whose constructor it is.
    fn written_as<'name>(
        &self,
        line: u32,
        name: &str,
        constructs: impl Iterator<Item = &'name str>,
    ) -> Vec<(u32, String)> {
        let start = usize::try_from(line).unwrap_or(1).saturating_sub(1);
        let Some(text) = self.lines.get(start) else {
            return Vec::new();
        };
        let owners: Vec<&str> = constructs.collect();
        let mut found: Vec<(u32, String)> = Vec::new();
        for (_, word) in words(text) {
            let stands_for = self.aliases.get(word).is_some_and(|names| {
                names
                    .iter()
                    .any(|of| of == name || owners.contains(&of.as_str()))
            });
            if (stands_for || owners.contains(&word)) && !found.iter().any(|(_, had)| had == word) {
                found.push((line, word.to_owned()));
            }
        }
        found
    }
}

/// Whether a line goes on with the chain above it: `.run()`, `?.run()` or `->run()`.
fn begins_link(text: &str) -> bool {
    let after = text.trim_start().trim_start_matches(['?', '!']);
    after.starts_with('.') || after.starts_with("->")
}

/// How many more brackets `text` opens than it closes.
fn nesting(text: &str) -> i32 {
    text.chars().fold(0_i32, |depth, ch| match ch {
        '(' | '[' | '{' => depth.saturating_add(1),
        ')' | ']' | '}' => depth.saturating_sub(1),
        _ => depth,
    })
}

/// The names in `line`, each with the character before it.
fn words(line: &str) -> impl Iterator<Item = (Option<char>, &str)> {
    let part = |ch: char| ch.is_alphanumeric() || ch == '_' || ch == '$';
    let mut rest = line;
    let mut before = None;
    iter::from_fn(move || {
        loop {
            let first = rest.chars().next()?;
            if part(first) {
                let end = rest.find(|ch| !part(ch)).unwrap_or(rest.len());
                let (word, after) = rest.split_at(end);
                rest = after;
                return Some((before.replace(first), word));
            }
            before = Some(first);
            rest = rest.get(first.len_utf8()..).unwrap_or_default();
        }
    })
}

/// The type a constructor makes: `"Shop"` for `"src/shop.ts::Shop.constructor"`, and `None`
/// for a function that is no constructor.
fn constructed(qualified: &str) -> Option<&str> {
    let unmarked = without_mark(qualified);
    let short = short_name(unmarked);
    let path = unmarked
        .strip_suffix(short)?
        .trim_end_matches(['.', '$', '/', ':']);
    let owner = short_name(path);
    (matches!(short, "constructor" | "__init__" | "init" | "<init>") && !owner.is_empty())
        .then_some(owner)
}

/// `qualified` without the `#<line>` uhdiff adds to tell overloads and other definitions of one
/// name in one file apart: `"A.java::A.go"` for `"A.java::A.go#12"`.
fn without_mark(qualified: &str) -> &str {
    let mut name = qualified;
    while let Some((before, mark)) = name.rsplit_once('#') {
        if mark.is_empty() || !mark.bytes().all(|byte| byte.is_ascii_digit()) {
            break;
        }
        name = before;
    }
    name
}

/// The last segment of a qualified name: `"src/a.rs::Engine.retry"` -> `"retry"`,
/// `"pkg/Outer$Inner"` -> `"Inner"`, `"A.java::A.go#12"` -> `"go"`.
fn short_name(qualified: &str) -> &str {
    let unmarked = without_mark(qualified);
    let after_path = unmarked.rsplit("::").next().unwrap_or(unmarked);
    after_path
        .rsplit(['.', '$', '/', ':'])
        .next()
        .unwrap_or(after_path)
}

#[cfg(test)]
mod tests;
