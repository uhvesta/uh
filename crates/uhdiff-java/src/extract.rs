//! Lowers a parsed Java CST into the language-agnostic [`uhdiff_hir::hir::File`].
//!
//! Every Java type is named by a canonical, package-qualified key in JVM binary-name style
//! (`com/acme/cas/Writes`, `com/acme/cas/Outer$Inner`). Keys never contain `.`,
//! so the language-agnostic index keeps them intact and two classes with the same simple name
//! in different packages never collide. Every type string emitted (owners, fields, supertypes,
//! parameters, returns, bindings) uses these keys, and receiver expressions are lowered into
//! chains rooted at `this`, a local variable, or a type key.

use core::mem;
use core::num::NonZeroU16;

use seated_tree::SeatedTree;
use uhdiff_hir::hir::{
    self, Binding, BindingSource, CallSite, Callable, CallableKind, Field, Import, Param, TypeDecl,
    TypeKind, Visibility,
};
use uhdiff_hir::parse::treesitter::{ParseError, ParsedTree, Span};

use crate::ast::{
    AstNode, CallableParts, callable_parts, fields, for_each_named_child, kinds, parse_with,
    three_fields, var_declarator_parts,
};
use crate::fx::{FxHashMap, FxHashSet};
use crate::{lombok, names};

/// Parses Java source text and lowers it directly into a [`hir::File`].
///
/// # Errors
///
/// Returns [`ParseError`] if the Java Tree-sitter parser cannot be initialized or
/// fails to return a syntax tree.
pub fn file(source: &str) -> Result<hir::File, ParseError> {
    parse_with(source, |parsed| tree_raw(parsed, source))
}

/// Lowers an already-parsed Java [`ParsedTree`] into a [`hir::File`].
#[must_use]
pub fn tree(_parsed: &ParsedTree, source: &str) -> hir::File {
    parse_with(source, |parsed| tree_raw(parsed, source)).unwrap_or_default()
}

/// Lowers a [`SeatedTree`] into a [`hir::File`] using cached integer kind/field IDs
/// and reusable cursor traversals.
fn tree_raw(parsed: &SeatedTree<'_>, source: &str) -> hir::File {
    let root = AstNode::new(parsed.root_node());
    let mut lowerer = Lowerer::new(source);
    lowerer.read_header(root);
    lowerer.collect_declared(root);
    lowerer.import_declared_members();
    let name_field = fields().name;
    for_each_named_child(root, |child| {
        if let Some(kind) = type_decl_kind(child)
            && let Some(name) = child.child_by_field_id(name_field)
        {
            let key = lowerer.top_level_key(name.text(source));
            lowerer.lower_type_decl(child, key, kind, false);
        }
    });
    lowerer.finish(root.span())
}

/// Member names declared directly in one named class body of the current file.
#[derive(Debug, Default, Clone)]
pub(crate) struct Members {
    /// Method names declared in the body (including abstract ones).
    pub methods: FxHashSet<String>,
    /// Field and enum-constant names declared in the body.
    pub fields: FxHashSet<String>,
    /// Enum-constant names declared in the body (non-empty only for enums).
    pub enum_constants: FxHashSet<String>,
    /// Lombok annotations on the type, which generate further members.
    pub lombok: lombok::Flags,
    /// Whether the type is a class declaration (so it has constructors).
    pub is_class: bool,
    /// Whether the type is an enum constant's body, keyed `Enum$CONSTANT`: a class with no
    /// name a type reference can spell, so it never shadows a type named like the constant.
    pub is_constant_body: bool,
}

/// Where a lambda goes, for typing a parameter the adapter cannot type itself.
#[derive(Debug, Clone)]
pub(crate) enum LambdaSite {
    /// Argument `arg_index` of the call site at `call`.
    Arg {
        /// The call site's span.
        call: Span,
        /// 0-based position among the call's arguments.
        arg_index: u32,
    },
    /// The value of a declaration (or assignment target) of this declared type.
    Declared(String),
    /// An expression whose type is the lambda's single element parameter (such as
    /// `items()[0]` for `Stream.of(items()).forEach(x -> ..)`).
    InferredElement(String),
}

/// One lexically enclosing class while lowering a class body.
#[derive(Debug)]
pub(crate) struct Frame {
    /// Canonical key of the class.
    pub key: String,
    /// Generic type parameters declared on the class.
    pub type_params: Vec<String>,
    /// Canonical key of the superclass (`java/lang/Object` when implicit).
    pub super_key: String,
    /// Members declared in this class body.
    pub members: Members,
    /// Record components, used as the parameters of a compact canonical constructor.
    pub record_params: Vec<Param>,
    /// Declared type of each field declared in this class body.
    pub field_types: FxHashMap<String, String>,
    /// The body class of each enum constant declared with a body (`A { .. }` maps `A` to
    /// `E$A`): the constant is that class's only instance.
    pub constant_bodies: FxHashMap<String, String>,
    /// Upper bound of each bounded class type parameter (`T extends Node` maps `T` to
    /// `[Node]`; `M extends A & B` maps `M` to `[A, B]`).
    pub type_bounds: FxHashMap<String, Vec<String>>,
    /// The `static_init` context running static field initializers and `static { }` blocks
    /// and creating enum constants, while lowering them (`None` when none of them calls
    /// anything).
    pub static_init: Option<CallCtx>,
    /// The `instance_init` context running instance field initializers and `{ }` blocks,
    /// which every constructor not delegating to `this(...)` calls.
    pub instance_init: Option<CallCtx>,
    /// Whether this is an inner class: each instance holds an instance of the enclosing
    /// class, whose methods a bare call may therefore run.
    pub inner: bool,
}

/// A local class declared in a callable body, visible by its simple name to the end of the
/// block declaring it (JLS 6.3), its own body included.
#[derive(Debug)]
pub(crate) struct LocalType {
    /// The simple name the source uses.
    pub name: String,
    /// Its key, in javac's binary-name form (`a/b/Outer$1Local`).
    pub key: String,
    /// The callable declaring it, as an index into [`hir::File::callables`].
    pub call: usize,
    /// The span of the scope declaring it.
    pub scope: Span,
}

/// One local scope (block, lambda, loop, catch, ...) inside a callable body.
#[derive(Debug)]
pub(crate) struct Scope {
    /// Span in which bindings declared in this scope are visible.
    pub span: Span,
    /// Locals declared in this scope, with their explicit type when known.
    pub locals: FxHashMap<String, Option<String>>,
    /// Raw intersection-bounded type parameter names for locals in this scope.
    pub type_params: FxHashMap<String, String>,
}

/// The callable whose body is currently being lowered.
#[derive(Debug)]
pub(crate) struct CallCtx {
    /// Index of the callable in [`hir::File::callables`].
    pub idx: usize,
    /// Span of the whole callable declaration.
    pub span: Span,
    /// Declared return type of this callable, when non-`void`.
    pub return_type: Option<String>,
    /// Generic type parameters declared on the callable.
    pub type_params: Vec<String>,
    /// Upper bounds of each bounded callable type parameter (`M extends A & B` -> `[A, B]`).
    pub type_bounds: FxHashMap<String, Vec<String>>,
    /// Stack of local scopes, innermost last.
    pub scopes: Vec<Scope>,
    /// Type keys for which a self-typed shadow binding was already emitted.
    pub shadowed: FxHashSet<String>,
    /// The lambdas whose block bodies enclose the code being lowered, innermost last: the
    /// name its returned values are bound under ([`hir::lambda_result_binding`]), or `None`
    /// for a lambda that is no call argument.
    pub lambda_results: Vec<Option<String>>,
}

/// Per-file lowering state.
#[derive(Debug)]
pub(crate) struct Lowerer<'src> {
    /// Full source text of the file.
    pub source: &'src str,
    /// Package in key form (`com/acme/cas`), empty for the default package.
    pub package: String,
    /// Simple name to type key, from single-type imports.
    pub imports: FxHashMap<String, String>,
    /// Statically imported member name to the keys of its declaring classes (in import order).
    pub static_members: FxHashMap<String, Vec<String>>,
    /// Keys of classes whose static members are imported on demand.
    pub static_globs: Vec<String>,
    /// The packages (or classes, for their member types) this file imports on demand, as
    /// written (`java.util`), in order.
    pub glob_imports: Vec<String>,
    /// Every named type declared in this file, by key.
    pub declared: FxHashMap<String, Members>,
    /// Simple names of all non-constant-body types declared in this file (fast-reject for `declared_key`).
    pub declared_simple_names: FxHashSet<String>,
    /// Supertype keys (superclass and interfaces) of each class lowered so far, by key.
    pub supers: FxHashMap<String, Vec<String>>,
    /// Every external-candidate type key referenced.
    pub used: FxHashSet<String>,
    /// Package-qualified keys for JDK type names a same-package declaration may shadow
    /// (implicitly imported `java.lang` names and names from on-demand JDK imports), mapped
    /// to the dotted JDK name they denote when the package declares no such type.
    pub jdk_fallbacks: FxHashMap<String, String>,
    /// The dotted name each package-keyed type denotes through the file's one on-demand
    /// import of an unlisted package, when the package declares no type of its name.
    pub import_fallbacks: FxHashMap<String, String>,
    /// JDK keys the file reaches by simple name through `java.lang.*` or an on-demand
    /// import: a type of the file's package with that name shadows them (JLS 6.4.1), which
    /// only the core can tell ([`Import::yields_to_package`]).
    pub yielding: FxHashSet<String>,
    /// Lexically enclosing classes, innermost last.
    pub frames: Vec<Frame>,
    /// Callable currently being lowered, if any.
    pub call: Option<CallCtx>,
    /// Locals of enclosing callables visible from anonymous and local class bodies.
    pub captured: Vec<FxHashMap<String, Option<String>>>,
    /// Intersection-bounded type parameters of captured locals from enclosing callables.
    pub captured_type_params: Vec<FxHashMap<String, String>>,
    /// Reusable pool of cleared local-scope maps.
    pub scope_pool: Vec<FxHashMap<String, Option<String>>>,
    /// Next anonymous-class number per enclosing class key.
    pub anon_counters: FxHashMap<String, u32>,
    /// Last number given to a local class, by `Outer$Name` (javac's `Outer$1Name`,
    /// `Outer$2Name`, ...).
    pub local_counters: FxHashMap<String, u32>,
    /// Local classes in scope, innermost last: a simple name means the latest of them.
    pub local_types: Vec<LocalType>,
    /// Parameter types inferred for lambda arguments, by the lambda's start byte.
    pub lambda_hints: FxHashMap<u32, Vec<String>>,
    /// Where each lambda goes (a call argument or a declared functional type), by the
    /// lambda's start byte: a parameter `lambda_hints` does not type is left to the core
    /// ([`BindingSource::LambdaParam`]).
    pub lambda_sites: FxHashMap<u32, LambdaSite>,
    /// Output under construction.
    pub hir: hir::File,
}

/// Parsed Java declaration modifiers extracted in a single pass.
#[derive(Debug, Default, Clone, Copy)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "one flag per independent Java modifier keyword"
)]
pub(crate) struct Modifiers {
    /// Whether `private` is present.
    pub is_private: bool,
    /// Whether `public` is present.
    pub is_public: bool,
    /// Whether `protected` is present.
    pub is_protected: bool,
    /// Whether `static` is present.
    pub is_static: bool,
    /// Whether `final` is present.
    pub is_final: bool,
    /// Whether `abstract` is present.
    pub is_abstract: bool,
    /// Whether `native` is present.
    pub is_native: bool,
}

impl Modifiers {
    /// Parses a `modifiers` node directly.
    pub(crate) fn from_node(modifiers_node: AstNode<'_>, source: &str) -> Self {
        let mut mods = Self::default();
        for token in modifiers_node
            .text(source)
            .split(|ch: char| !ch.is_ascii_alphanumeric() && ch != '@')
        {
            match token {
                "private" => mods.is_private = true,
                "public" => mods.is_public = true,
                "protected" => mods.is_protected = true,
                "static" => mods.is_static = true,
                "final" => mods.is_final = true,
                "abstract" => mods.is_abstract = true,
                "native" => mods.is_native = true,
                _ => {}
            }
        }
        mods
    }

    /// Parses the `modifiers` child of `node` in a single pass.
    pub(crate) fn of(node: AstNode<'_>, source: &str) -> Self {
        let modifiers_kind = kinds().modifiers;
        let mut cursor = node.walk();
        if cursor.goto_first_child() {
            loop {
                let raw = cursor.node();
                if raw.is_named() && raw.kind_id() == modifiers_kind {
                    return Self::from_node(AstNode::new(raw), source);
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        Self::default()
    }

    /// Returns the [`Visibility`] implied by these modifiers.
    pub(crate) const fn visibility(self, in_interface: bool) -> Visibility {
        if self.is_private {
            Visibility::File
        } else if in_interface || self.is_public || self.is_protected {
            Visibility::Public
        } else {
            Visibility::Module
        }
    }
}

/// Returns the [`TypeKind`] of a type declaration node, or `None` if `node` is not one.
pub(crate) fn type_decl_kind(node: AstNode<'_>) -> Option<TypeKind> {
    let ks = kinds();
    let kind = node.kind_id();
    if kind == ks.class_declaration || kind == ks.record_declaration {
        Some(TypeKind::Class)
    } else if kind == ks.interface_declaration || kind == ks.annotation_type_declaration {
        Some(TypeKind::Interface)
    } else if kind == ks.enum_declaration {
        Some(TypeKind::Enum)
    } else {
        None
    }
}

/// Returns `true` if a declaration's `modifiers` child contains the keyword `word`.
pub(crate) fn has_modifier(node: AstNode<'_>, source: &str, word: &str) -> bool {
    let modifiers_kind = kinds().modifiers;
    let mut cursor = node.walk();
    if cursor.goto_first_child() {
        loop {
            let raw = cursor.node();
            if raw.is_named() && raw.kind_id() == modifiers_kind {
                return AstNode::new(raw)
                    .text(source)
                    .split(|ch: char| !ch.is_ascii_alphanumeric() && ch != '@')
                    .any(|token| token == word);
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    false
}

/// Returns the output name of a class key (`a/b/Outer$Inner` to `Outer.Inner`).
pub(crate) fn display_name(key: &str) -> String {
    key.rsplit('/').next().unwrap_or(key).replace('$', ".")
}

/// Returns the declared access level of a member: interface members are public, Java's
/// package-private default is module-scoped, and `private` members are visible only inside
/// the top-level class, hence the file.
pub(crate) fn member_visibility(node: AstNode<'_>, source: &str, in_interface: bool) -> Visibility {
    Modifiers::of(node, source).visibility(in_interface)
}

/// Returns the constructor keyword (`"this"` or `"super"`) if a constructor body starts with
/// an `explicit_constructor_invocation`, or `None` otherwise.
fn explicit_ctor_kind(body: AstNode<'_>) -> Option<&'static str> {
    let ks = kinds();
    let ctor_field = fields().constructor;
    let mut cursor = body.walk();
    if cursor.goto_first_child() {
        loop {
            let raw = cursor.node();
            if raw.is_named() {
                let kind = raw.kind_id();
                if ks.is_comment(kind) {
                    if !cursor.goto_next_sibling() {
                        break;
                    }
                    continue;
                }
                if kind == ks.explicit_constructor_invocation
                    && let Some(ctor) = AstNode::new(raw).child_by_field_id(ctor_field)
                {
                    let ctor_kind = ctor.kind_id();
                    if ctor_kind == ks.this_kw {
                        return Some("this");
                    }
                    if ctor_kind == ks.super_kw {
                        return Some("super");
                    }
                    return Some("");
                }
                break;
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    None
}

/// Returns `true` if a field of a class body is static (always in an interface).
fn is_static_member(node: AstNode<'_>, source: &str, in_interface: bool) -> bool {
    in_interface
        || node.kind_id() == kinds().constant_declaration
        || has_modifier(node, source, "static")
}

/// Returns `true` if `node` contains a call, a construction or a method reference.
fn has_calls(node: AstNode<'_>) -> bool {
    let ks = kinds();
    let mut cursor = node.walk();
    loop {
        let raw = cursor.node();
        if raw.is_named() {
            let kind = raw.kind_id();
            if kind == ks.method_invocation
                || kind == ks.object_creation_expression
                || kind == ks.method_reference
            {
                return true;
            }
            if !ks.is_walk_leaf(kind) && cursor.goto_first_child() {
                continue;
            }
        }
        while !cursor.goto_next_sibling() {
            if !cursor.goto_parent() {
                return false;
            }
        }
    }
}

/// Returns the member declarations of a class or enum body (enum members flattened).
fn body_members(body: AstNode<'_>) -> Vec<AstNode<'_>> {
    let enum_body_decls = kinds().enum_body_declarations;
    let mut out = Vec::new();
    for_each_named_child(body, |member| {
        if member.kind_id() == enum_body_decls {
            out.extend(body_members(member));
        } else {
            out.push(member);
        }
    });
    out
}

/// Returns the simple name of a class key (`a/b/Outer$Inner` to `Inner`, a local class's
/// `a/b/Outer$1Local` to `Local`; an anonymous class's `a/b/Outer$1` stays `1`).
pub(crate) fn simple_name(key: &str) -> &str {
    let last = key.rsplit(['/', '$']).next().unwrap_or(key);
    let named = last.trim_start_matches(|ch: char| ch.is_ascii_digit());
    if named.is_empty() { last } else { named }
}

impl<'src> Lowerer<'src> {
    /// Creates an empty lowerer for `source`.
    pub(crate) fn new(source: &'src str) -> Self {
        Self {
            source,
            package: String::new(),
            imports: FxHashMap::default(),
            static_members: FxHashMap::default(),
            static_globs: Vec::new(),
            glob_imports: Vec::new(),
            declared: FxHashMap::default(),
            declared_simple_names: FxHashSet::default(),
            supers: FxHashMap::default(),
            used: FxHashSet::default(),
            jdk_fallbacks: FxHashMap::default(),
            import_fallbacks: FxHashMap::default(),
            yielding: FxHashSet::default(),
            frames: Vec::new(),
            call: None,
            captured: Vec::new(),
            captured_type_params: Vec::new(),
            scope_pool: Vec::new(),
            anon_counters: FxHashMap::default(),
            local_counters: FxHashMap::default(),
            local_types: Vec::new(),
            lambda_hints: FxHashMap::default(),
            lambda_sites: FxHashMap::default(),
            hir: hir::File::default(),
        }
    }

    /// Registers a declared type in `self.declared` and its simple-name index.
    pub(crate) fn register_declared(&mut self, key: String, members: Members) {
        if !members.is_constant_body {
            let _inserted = self
                .declared_simple_names
                .insert(simple_name(&key).to_owned());
        }
        let _previous = self.declared.insert(key, members);
    }

    /// Returns the source text of `node`.
    pub(crate) fn text(&self, node: AstNode<'_>) -> &'src str {
        node.text(self.source)
    }

    /// Reads the package declaration and imports.
    pub(crate) fn read_header(&mut self, root: AstNode<'_>) {
        let ks = kinds();
        for_each_named_child(root, |child| {
            let kind = child.kind_id();
            if kind == ks.package_declaration {
                for_each_named_child(child, |name| {
                    let name_kind = name.kind_id();
                    if name_kind == ks.scoped_identifier || name_kind == ks.identifier {
                        self.package = names::dotted_to_path(self.text(name));
                    }
                });
            } else if kind == ks.import_declaration {
                self.read_import(child);
            } else {
                // Type declarations and comments are handled in later passes.
            }
        });
    }

    /// Reads one `import` declaration.
    pub(crate) fn read_import(&mut self, node: AstNode<'_>) {
        let ks = kinds();
        let mut path = None;
        let mut is_glob = false;
        for_each_named_child(node, |child| {
            let kind = child.kind_id();
            if kind == ks.scoped_identifier || kind == ks.identifier {
                path = Some(self.text(child));
            } else if kind == ks.asterisk {
                is_glob = true;
            } else {
                // Comments or punctuation.
            }
        });
        let Some(dotted) = path else {
            return;
        };
        let is_static = self
            .text(node)
            .trim_start_matches("import")
            .trim_start()
            .starts_with("static");
        match (is_static, is_glob) {
            (false, false) => {
                let key = names::fqn_to_key(dotted);
                let _previous = self.imports.insert(simple_name(&key).to_owned(), key);
            }
            (false, true) => {
                if !self.glob_imports.iter().any(|known| known == dotted) {
                    self.glob_imports.push(dotted.to_owned());
                }
                self.hir.imports.push(Import::new(
                    dotted.to_owned(),
                    None,
                    None,
                    true,
                    node.span(),
                ));
            }
            (true, false) => {
                if let Some((class, member)) = dotted.rsplit_once('.') {
                    let key = names::fqn_to_key(class);
                    let owners = self.static_members.entry(member.to_owned()).or_default();
                    if !owners.contains(&key) {
                        owners.push(key);
                    }
                }
            }
            (true, true) => self.static_globs.push(names::fqn_to_key(dotted)),
        }
    }

    /// Returns the key of a top-level type named `name` in this file's package.
    pub(crate) fn top_level_key(&self, name: &str) -> String {
        if self.package.is_empty() {
            name.to_owned()
        } else {
            format!("{}/{name}", self.package)
        }
    }

    /// Treats `import p.Outer.Inner.*;` of a class declared in this file as importing each of
    /// its member types; single-type imports keep precedence.
    pub(crate) fn import_declared_members(&mut self) {
        let globs: FxHashSet<&str> = self
            .hir
            .imports
            .iter()
            .filter(|import| import.is_glob)
            .map(|import| import.path.as_str())
            .collect();
        if globs.is_empty() {
            return;
        }
        let mut nested_keys: Vec<&String> = self
            .declared
            .keys()
            .filter(|nested| {
                nested.rsplit_once('$').is_some_and(|(outer, _name)| {
                    globs.contains(outer.replace(['/', '$'], ".").as_str())
                })
            })
            .collect();
        nested_keys.sort_unstable();
        for nested in nested_keys {
            if let Some((_outer, name)) = nested.rsplit_once('$') {
                let _key = self
                    .imports
                    .entry(name.to_owned())
                    .or_insert_with(|| nested.clone());
            }
        }
    }

    /// Records every named (non-local) type declared in the file with its members.
    pub(crate) fn collect_declared(&mut self, root: AstNode<'_>) {
        let name_field = fields().name;
        for_each_named_child(root, |child| {
            if type_decl_kind(child).is_some()
                && let Some(name) = child.child_by_field_id(name_field)
            {
                let key = self.top_level_key(self.text(name));
                self.collect_type(child, key);
            }
        });
    }

    /// Records `node` under `key` and recurses into its nested type declarations.
    pub(crate) fn collect_type(&mut self, node: AstNode<'_>, key: String) {
        let ks = kinds();
        let fs = fields();
        let kind = node.kind_id();
        let mut members = Members {
            is_class: kind == ks.class_declaration,
            ..Members::default()
        };
        if kind == ks.record_declaration
            && let Some(params) = node.child_by_field_id(fs.parameters)
        {
            for_each_named_child(params, |param| {
                if let Some(name) = param.child_by_field_id(fs.name) {
                    let text = self.text(name);
                    let _field = members.fields.insert(text.to_owned());
                    let _accessor = members.methods.insert(text.to_owned());
                }
            });
        }
        if let Some(body) = node.child_by_field_id(fs.body) {
            self.collect_members(body, &key, &mut members);
        }
        self.collect_lombok(node, &mut members);
        self.register_declared(key, members);
    }

    /// Records the members of one class/interface/enum body.
    pub(crate) fn collect_members(&mut self, body: AstNode<'_>, key: &str, members: &mut Members) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(body, |member| {
            let kind = member.kind_id();
            if kind == ks.method_declaration || kind == ks.annotation_type_element_declaration {
                if let Some(name) = member.child_by_field_id(fs.name) {
                    let _new = members.methods.insert(self.text(name).to_owned());
                }
            } else if kind == ks.field_declaration || kind == ks.constant_declaration {
                for_each_named_child(member, |decl| {
                    if decl.kind_id() == ks.variable_declarator
                        && let Some(name) = decl.child_by_field_id(fs.name)
                    {
                        let _new = members.fields.insert(self.text(name).to_owned());
                    }
                });
            } else if kind == ks.enum_constant {
                if let Some(name) = member.child_by_field_id(fs.name) {
                    let text = self.text(name).to_owned();
                    let _const = members.enum_constants.insert(text.clone());
                    let _new = members.fields.insert(text);
                }
            } else if kind == ks.enum_body_declarations {
                self.collect_members(member, key, members);
            } else if type_decl_kind(member).is_some()
                && let Some(name) = member.child_by_field_id(fs.name)
            {
                let nested = format!("{key}${}", self.text(name));
                self.collect_type(member, nested);
            } else {
                // Other body items (initializers, constructors, comments).
            }
        });
    }

    /// Lowers a named type declaration (top-level, nested, or local) registered as `key`.
    pub(crate) fn lower_type_decl(
        &mut self,
        node: AstNode<'_>,
        key: String,
        kind: TypeKind,
        inner: bool,
    ) {
        let ks = kinds();
        let fs = fields();
        let node_kind = node.kind_id();
        let body_node = node.child_by_field_id(fs.body);
        let type_params = self.type_params(node);
        let members = self.declared.get(&key).cloned().unwrap_or_default();
        self.frames.push(Frame {
            key: key.clone(),
            type_params: type_params.clone(),
            super_key: String::new(),
            members,
            record_params: Vec::new(),
            field_types: FxHashMap::default(),
            constant_bodies: FxHashMap::default(),
            type_bounds: FxHashMap::default(),
            static_init: None,
            instance_init: None,
            inner,
        });
        let type_bounds = self.type_bounds(node);
        if let Some(frame) = self.frames.last_mut() {
            frame.type_bounds = type_bounds;
        }

        let (super_key, mut fields_out) = self.supertypes(node);
        let supers = fields_out
            .iter()
            .filter(|field| field.name.is_none())
            .map(|field| names::strip_generics(&field.type_name))
            .collect();
        let _previous = self.supers.insert(key.clone(), supers);
        let record_params = if node_kind == ks.record_declaration
            && let Some(params) = node.child_by_field_id(fs.parameters)
        {
            let parsed = self.params(params);
            let params_span = params.span();
            for param in &parsed {
                fields_out.push(Field::new(
                    param.name.clone(),
                    param.type_name.clone(),
                    params_span,
                ));
            }
            parsed
        } else {
            Vec::new()
        };
        let field_types = body_node.map_or_default(|body| self.field_types(body));
        let constant_bodies = body_node.map_or_default(|body| self.constant_bodies(body));
        if let Some(frame) = self.frames.last_mut() {
            frame.super_key = super_key;
            frame.record_params = record_params;
            frame.field_types = field_types;
            frame.constant_bodies = constant_bodies;
        }

        if let Some(body) = body_node {
            let in_interface = kind == TypeKind::Interface;
            self.init_contexts(body, &key, in_interface);
            self.lower_members(body, &key, in_interface, &mut fields_out);
        }
        if let Some(frame) = self.frames.last() {
            let lombok_flags = frame
                .members
                .lombok
                .any()
                .then(|| frame.members.lombok.clone());
            let declared_params =
                (node_kind == ks.record_declaration).then(|| frame.record_params.clone());
            if let Some(flags) = lombok_flags {
                self.lower_lombok(node, &key, &flags, &mut fields_out);
            }
            if let Some(params) = declared_params {
                self.lower_record_members(node, &key, &params);
            }
        }
        if node_kind == ks.class_declaration || node_kind == ks.enum_declaration {
            self.lower_default_ctor(node, &key);
        }
        let _frame = self.frames.pop();

        let display = display_name(&key);
        self.hir.types.push(
            TypeDecl::new(
                key,
                kind,
                type_params,
                fields_out,
                Vec::new(),
                None,
                node.span(),
            )
            .with_display_name(display),
        );
    }

    /// Lowers an anonymous class body (`new Base() { ... }` or an enum constant body).
    ///
    /// The class is keyed `Outer$N` in javac's numbering, except that an enum constant body
    /// is keyed `Enum$CONST` when no nested type of the enum has that name. It still takes a
    /// number, so later anonymous classes keep javac's numbering.
    pub(crate) fn lower_anonymous(
        &mut self,
        body: AstNode<'_>,
        base: Option<String>,
        constant: Option<&str>,
    ) {
        let outer = self
            .frames
            .last()
            .map_or_else(|| self.package.clone(), |frame| frame.key.clone());
        let counter = self.anon_counters.entry(outer.clone()).or_insert(0);
        *counter = counter.saturating_add(1);
        let numbered = format!("{outer}${counter}");
        let key = constant
            .map(|name| format!("{outer}${name}"))
            .filter(|named| !self.declared.contains_key(named))
            .unwrap_or(numbered);

        let mut members = Members {
            is_constant_body: constant.is_some_and(|name| key == format!("{outer}${name}")),
            ..Members::default()
        };
        self.collect_members(body, &key, &mut members);
        self.register_declared(key.clone(), members.clone());
        let super_key = base
            .as_deref()
            .map_or_else(|| names::OBJECT.to_owned(), names::strip_generics);
        let _replaced = self.supers.insert(key.clone(), vec![super_key.clone()]);
        let inner = !self.frames.is_empty() && self.in_instance_context();
        self.frames.push(Frame {
            key: key.clone(),
            type_params: Vec::new(),
            super_key,
            members,
            record_params: Vec::new(),
            field_types: FxHashMap::default(),
            constant_bodies: FxHashMap::default(),
            type_bounds: FxHashMap::default(),
            static_init: None,
            instance_init: None,
            inner,
        });
        let field_types = self.field_types(body);
        if let Some(frame) = self.frames.last_mut() {
            frame.field_types = field_types;
        }
        let saved = self.detach_call();
        let body_span = body.span();
        let mut fields: Vec<Field> = base
            .into_iter()
            .map(|base_ty| Field::new(None, base_ty, body_span))
            .collect();
        self.init_contexts(body, &key, false);
        self.lower_members(body, &key, false, &mut fields);
        self.restore_call(saved);
        let frame = self.frames.pop();
        // The anonymous class's implicit constructor runs its instance initializers where
        // the class is instantiated.
        if frame.is_some_and(|done| done.instance_init.is_some()) {
            let root = self.type_root(&key);
            self.emit_init_call(root);
        }
        let display = display_name(&key);
        self.hir.types.push(
            TypeDecl::new(
                key,
                TypeKind::Class,
                Vec::new(),
                fields,
                Vec::new(),
                None,
                body_span,
            )
            .with_display_name(display),
        );
    }

    /// Lowers a local class declared inside a callable body.
    pub(crate) fn lower_local_type(&mut self, node: AstNode<'_>, kind: TypeKind) {
        let Some(name) = node.child_by_field_id(fields().name) else {
            return;
        };
        let outer = self
            .frames
            .last()
            .map_or_else(|| self.package.clone(), |frame| frame.key.clone());
        // javac's binary name: two local classes of one name in one class (in different
        // methods or blocks) are `Outer$1Local` and `Outer$2Local`.
        let simple = self.text(name);
        let counter = self
            .local_counters
            .entry(format!("{outer}${simple}"))
            .or_insert(0);
        *counter = counter.saturating_add(1);
        let key = format!("{outer}${counter}{simple}");
        if let Some(call) = self.call.as_ref() {
            let scope = call.scopes.last().map_or(call.span, |scope| scope.span);
            self.local_types.push(LocalType {
                name: simple.to_owned(),
                key: key.clone(),
                call: call.idx,
                scope,
            });
        }
        self.collect_type(node, key.clone());
        // A local class is inner unless declared in a static context; local records, enums
        // and interfaces are implicitly static.
        let inner = node.kind_id() == kinds().class_declaration && self.in_instance_context();
        let saved = self.detach_call();
        self.lower_type_decl(node, key, kind, inner);
        self.restore_call(saved);
    }

    /// Whether the current callable has a `this` (an instance method, constructor or instance
    /// initializer); `false` when no callable is current.
    fn in_instance_context(&self) -> bool {
        self.call.as_ref().is_some_and(|call| {
            self.hir
                .callables
                .get(call.idx)
                .is_some_and(|callable| !callable.is_static)
        })
    }

    /// Returns the superclass key and the unnamed supertype fields of a type declaration.
    pub(crate) fn supertypes(&mut self, node: AstNode<'_>) -> (String, Vec<Field>) {
        let ks = kinds();
        let fs = fields();
        let mut fields_out = Vec::new();
        let mut components = Vec::new();
        let node_kind = node.kind_id();
        let mut super_key = if node_kind == ks.enum_declaration {
            names::ENUM.to_owned()
        } else if node_kind == ks.record_declaration {
            names::RECORD.to_owned()
        } else {
            names::OBJECT.to_owned()
        };
        if let Some(superclass) = node.child_by_field_id(fs.superclass)
            && let Some(ty) = superclass.named_child(0)
        {
            let ty_str = self.type_str(ty);
            super_key = names::strip_generics(&ty_str);
            let ty_span = ty.span();
            self.import_inherited_members(&super_key, ty_span);
            fields_out.push(Field::new(None, ty_str, ty_span));
            self.type_arg_components(ty, &mut components);
        }
        for_each_named_child(node, |clause| {
            let clause_kind = clause.kind_id();
            if clause_kind == ks.super_interfaces || clause_kind == ks.extends_interfaces {
                for_each_named_child(clause, |list| {
                    if list.kind_id() == ks.type_list {
                        for_each_named_child(list, |ty| {
                            let ty_str = self.type_str(ty);
                            let ty_key = names::strip_generics_str(&ty_str);
                            let ty_span = ty.span();
                            self.import_inherited_members(ty_key, ty_span);
                            fields_out.push(Field::new(None, ty_str, ty_span));
                            self.type_arg_components(ty, &mut components);
                        });
                    }
                });
            }
        });
        // Supertype arguments are type refs (`extends TypeAdapter<JsonElement>`). `extends#k` is
        // not a Java identifier, so no field access resolves to these entries.
        if !components.is_empty() {
            let node_span = node.span();
            for (ordinal, component) in components.into_iter().enumerate() {
                fields_out.push(Field::new(
                    Some(format!("extends#{}", ordinal.saturating_add(1))),
                    component,
                    node_span,
                ));
            }
        }
        (super_key, fields_out)
    }

    /// Makes the member types a class inherits from its supertype `key` visible by simple name,
    /// as an on-demand import of `key`'s members (`new View()` in `class Impl implements Base`
    /// names `Base.View`). The import only fills names that no file declares in this package.
    fn import_inherited_members(&mut self, key: &str, span: Span) {
        if self.is_jdk_key(key) || !key.contains('/') {
            return;
        }
        let dotted = names::key_to_dotted(key);
        if !self
            .hir
            .imports
            .iter()
            .any(|import| import.is_glob && import.path == dotted)
        {
            self.hir
                .imports
                .push(Import::new(dotted, None, None, true, span));
        }
    }

    /// Lowers the members of a class/interface/enum body owned by `key`.
    pub(crate) fn lower_members(
        &mut self,
        body: AstNode<'_>,
        key: &str,
        in_interface: bool,
        fields_out: &mut Vec<Field>,
    ) {
        let ks = kinds();
        let fs = fields();
        for_each_named_child(body, |member| {
            let kind = member.kind_id();
            if kind == ks.field_declaration || kind == ks.constant_declaration {
                self.lower_field_decl(member, fields_out, in_interface);
            } else if kind == ks.method_declaration {
                // Abstract methods are bodyless requirements; a native method is
                // bodyless too, but still a declared target calls bind to (JLS 8.4.3.4).
                let parts = callable_parts(member);
                let mods = parts
                    .modifiers
                    .map_or_else(Modifiers::default, |mods_node| {
                        Modifiers::from_node(mods_node, self.source)
                    });
                if parts.body.is_some() || in_interface || mods.is_abstract || mods.is_native {
                    self.lower_callable(
                        member,
                        parts,
                        key,
                        CallableKind::Method,
                        in_interface,
                        mods,
                    );
                }
            } else if kind == ks.annotation_type_element_declaration {
                // Annotation elements (`String name() default "";`) are abstract methods.
                let parts = callable_parts(member);
                let mods = parts
                    .modifiers
                    .map_or_else(Modifiers::default, |mods_node| {
                        Modifiers::from_node(mods_node, self.source)
                    });
                self.lower_callable(member, parts, key, CallableKind::Method, true, mods);
            } else if kind == ks.constructor_declaration
                || kind == ks.compact_constructor_declaration
            {
                let parts = callable_parts(member);
                let mods = parts
                    .modifiers
                    .map_or_else(Modifiers::default, |mods_node| {
                        Modifiers::from_node(mods_node, self.source)
                    });
                self.lower_callable(
                    member,
                    parts,
                    key,
                    CallableKind::Constructor,
                    in_interface,
                    mods,
                );
            } else if kind == ks.static_initializer {
                self.lower_static_init(member);
            } else if kind == ks.enum_constant {
                self.lower_enum_constant(member, key, fields_out);
            } else if kind == ks.enum_body_declarations {
                self.lower_members(member, key, in_interface, fields_out);
            } else if kind == ks.block {
                self.walk_in_init(false, member);
            } else if let Some(type_kind) = type_decl_kind(member)
                && let Some(name) = member.child_by_field_id(fs.name)
            {
                let nested = format!("{key}${}", self.text(name));
                // A member class is inner unless `static` or an interface member.
                let inner = !in_interface
                    && kind == ks.class_declaration
                    && !has_modifier(member, self.source, "static");
                let saved = self.call.take();
                self.lower_type_decl(member, nested, type_kind, inner);
                self.call = saved;
            } else {
                // Comments or punctuation.
            }
        });
    }

    /// Lowers a field declaration into named [`Field`]s and walks its initializers.
    pub(crate) fn lower_field_decl(
        &mut self,
        node: AstNode<'_>,
        fields_out: &mut Vec<Field>,
        in_interface: bool,
    ) {
        let ks = kinds();
        let fs = fields();
        let mut is_static = in_interface || node.kind_id() == ks.constant_declaration;
        let mut ty_node = None;
        let mut decls = Vec::new();
        let mut cursor = node.walk();
        if cursor.goto_first_child() {
            loop {
                let raw = cursor.node();
                if raw.is_named() {
                    let child = AstNode::new(raw);
                    let child_kind = child.kind_id();
                    if child_kind == ks.modifiers {
                        if !is_static {
                            is_static = Modifiers::from_node(child, self.source).is_static;
                        }
                    } else if cursor.field_id().map_or(0, NonZeroU16::get) == fs.type_ {
                        ty_node = Some(child);
                    } else if child_kind == ks.variable_declarator {
                        decls.push(child);
                    } else {
                        // Comments or other trivia.
                    }
                }
                if !cursor.goto_next_sibling() {
                    break;
                }
            }
        }
        let Some(ty) = ty_node else {
            return;
        };
        // A field of a bounded class type parameter (`P workerPool` under `P extends
        // ObjectPool<K, W>`) holds a value of the bound's type, as a local of one does.
        let declared = self.type_str(ty);
        let ty_str = match declared.strip_suffix("[]") {
            Some(elem) if !elem.ends_with("[]") => {
                format!("{}[]", self.erase_type_param(elem.to_owned()))
            }
            _ => self.erase_type_param(declared.clone()),
        };
        let mut components = Vec::new();
        self.type_arg_components(ty, &mut components);
        for decl in decls {
            let parts = var_declarator_parts(decl);
            if let Some(name) = parts.name {
                let field_name = self.text(name).to_owned();
                let decl_span = decl.span();
                // Type arguments are type refs too. `name#k` is not a valid Java identifier,
                // so no field access can resolve to these synthetic entries.
                fields_out.push(Field::new(
                    Some(field_name.clone()),
                    if parts.has_dimensions {
                        format!("{ty_str}[]")
                    } else {
                        ty_str.clone()
                    },
                    decl_span,
                ));
                for (ordinal, component) in components.iter().enumerate() {
                    fields_out.push(Field::new(
                        Some(format!("{field_name}#{}", ordinal.saturating_add(1))),
                        component.clone(),
                        decl_span,
                    ));
                }
                // A field of a bounded class type parameter is typed by the bound above; the
                // parameter itself is kept as `<name>#param`, so a subclass binding it
                // (`Repo extends Base<User>`) or a `Base<Order>` receiver reads the argument.
                if !parts.has_dimensions && !declared.ends_with("[]") && ty_str != declared {
                    fields_out.push(Field::new(
                        Some(format!("{field_name}#param")),
                        declared.clone(),
                        decl_span,
                    ));
                }
                if let Some(value) = parts.value {
                    self.hint_lambda_target(&ty_str, value);
                    self.walk_in_init(is_static, value);
                }
            }
        }
    }

    /// Lowers an enum constant into a self-typed field and lowers its optional body.
    pub(crate) fn lower_enum_constant(
        &mut self,
        node: AstNode<'_>,
        key: &str,
        fields_out: &mut Vec<Field>,
    ) {
        let fs = fields();
        let (name_node, args, body) = three_fields(node, fs.name, fs.arguments, fs.body);
        let span = node.span();
        let name = name_node.map(|n| self.text(n).to_owned());
        if let Some(name_text) = name.as_ref() {
            fields_out.push(Field::new(Some(name_text.clone()), key.to_owned(), span));
        }
        // The constant is created in the enum's static initializer, calling its constructor.
        let saved = self.enter_init(true);
        if let Some(list) = args {
            let root = self.type_root(key);
            let callee = simple_name(&root).to_owned();
            self.emit_call(&callee, root, span, Some(list));
            self.walk(list);
        } else {
            self.emit_ctor_call(key, span, 0);
        }
        if let Some(body_node) = body {
            self.lower_anonymous(body_node, Some(key.to_owned()), name.as_deref());
        }
        self.leave_init(true, saved);
    }

    /// Emits the `static_init` and `instance_init` callables of a class `body` whose
    /// initializers call something, storing their contexts in the innermost frame.
    ///
    /// Each spans its first through last initializer. Enum constants always count: each
    /// calls a constructor.
    pub(crate) fn init_contexts(&mut self, body: AstNode<'_>, key: &str, in_interface: bool) {
        let ks = kinds();
        let value_field = fields().value;
        let mut statics: Vec<Span> = Vec::new();
        let mut instance: Vec<Span> = Vec::new();
        for member in body_members(body) {
            let kind = member.kind_id();
            if kind == ks.enum_constant {
                statics.push(member.span());
            } else if kind == ks.field_declaration || kind == ks.constant_declaration {
                let mut initializes = false;
                for_each_named_child(member, |decl| {
                    if !initializes
                        && let Some(val) = decl.child_by_field_id(value_field)
                        && has_calls(val)
                    {
                        initializes = true;
                    }
                });
                if initializes {
                    if is_static_member(member, self.source, in_interface) {
                        statics.push(member.span());
                    } else {
                        instance.push(member.span());
                    }
                }
            } else if kind == ks.block && has_calls(member) {
                instance.push(member.span());
            } else if kind == ks.static_initializer && has_calls(member) {
                // Static blocks run in the one class initializer, in textual order with the
                // static field initializers (JLS 12.4.2).
                statics.push(member.span());
            } else {
                // Non-initializer member.
            }
        }
        let static_init = self.init_callable(key, "static_init", &statics);
        let instance_init = self.init_callable(key, "instance_init", &instance);
        if let Some(frame) = self.frames.last_mut() {
            frame.static_init = static_init;
            frame.instance_init = instance_init;
        }
    }

    /// Emits an initializer callable spanning `spans`, returning its context.
    fn init_callable(&mut self, key: &str, name: &str, spans: &[Span]) -> Option<CallCtx> {
        let (first, last) = (spans.first()?, spans.last()?);
        let span = Span::new(
            first.start_line,
            last.end_line,
            first.start_byte,
            last.end_byte,
        );
        let is_static = name == "static_init";
        let idx = self.hir.callables.len();
        self.hir.callables.push(
            Callable::new(
                name.to_owned(),
                CallableKind::Method,
                Some(key.to_owned()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span,
            )
            .with_static(is_static)
            .with_visibility(Visibility::File)
            .with_initializer(true),
        );
        let ctx = CallCtx::new(idx, span, Vec::new());
        if is_static {
            return Some(ctx);
        }
        // Instance initializers of a local or anonymous class see the enclosing callable's
        // locals, as its methods do.
        let saved = self.call.replace(ctx);
        self.seed_captured(span);
        mem::replace(&mut self.call, saved)
    }

    /// Makes the innermost frame's static or instance initializer the current callable.
    ///
    /// Returns the replaced context, for [`Self::leave_init`]. Without an initializer
    /// callable, code is walked detached (its calls are not attributed).
    fn enter_init(&mut self, is_static: bool) -> Option<CallCtx> {
        let init = self.frames.last_mut().and_then(|frame| {
            if is_static {
                frame.static_init.take()
            } else {
                frame.instance_init.take()
            }
        });
        mem::replace(&mut self.call, init)
    }

    /// Restores the context replaced by [`Self::enter_init`].
    fn leave_init(&mut self, is_static: bool, saved: Option<CallCtx>) {
        let init = mem::replace(&mut self.call, saved);
        if let Some(frame) = self.frames.last_mut() {
            if is_static {
                frame.static_init = init;
            } else {
                frame.instance_init = init;
            }
        }
    }

    /// Walks a field initializer or instance block inside its initializer callable.
    pub(crate) fn walk_in_init(&mut self, is_static: bool, node: AstNode<'_>) {
        let saved = self.enter_init(is_static);
        self.walk(node);
        self.leave_init(is_static, saved);
    }

    /// Emits the non-virtual call of the `instance_init` of the type at `qualifier`.
    pub(crate) fn emit_init_call(&mut self, qualifier: String) {
        if let Some(call) = self.call.as_ref() {
            let mut site = CallSite::new(
                "instance_init".to_owned(),
                Some(qualifier),
                Vec::new(),
                Some(call.idx),
                call.span,
            )
            .with_arg_count(0)
            .with_runs_initializer(true);
            site.non_virtual = true;
            self.hir.calls.push(site);
        }
    }

    /// Lowers a `static { ... }` block inside the class's `static_init` callable.
    pub(crate) fn lower_static_init(&mut self, node: AstNode<'_>) {
        let saved = self.enter_init(true);
        for_each_named_child(node, |child| self.walk(child));
        self.leave_init(true, saved);
    }

    /// Lowers a method or constructor declaration with a body and walks the body.
    pub(crate) fn lower_callable(
        &mut self,
        node: AstNode<'_>,
        parts: CallableParts<'_>,
        key: &str,
        kind: CallableKind,
        in_interface: bool,
        mods: Modifiers,
    ) {
        let ks = kinds();
        let name = if kind == CallableKind::Constructor {
            simple_name(key).to_owned()
        } else if let Some(name_node) = parts.name {
            self.text(name_node).to_owned()
        } else {
            return;
        };
        let node_kind = node.kind_id();
        let span = node.span();
        let params_node = parts.parameters;
        let body_node = parts.body;
        let type_names = self.type_params_from(parts.type_parameters);
        let idx = self.hir.callables.len();
        let mut ctx = CallCtx::new(idx, span, type_names.clone());
        if let Some(locals) = self.scope_pool.pop()
            && let Some(scope) = ctx.scopes.first_mut()
        {
            scope.locals = locals;
        }
        let saved = self.call.replace(ctx);
        let type_bounds = self.type_bounds_from(parts.type_parameters);
        // A bounded type parameter is recorded with its bound (`T: java/lang/Number`), which
        // decides what the method accepts where a parameter is typed by it.
        let type_params: Vec<String> = type_names
            .into_iter()
            .map(
                |param| match type_bounds.get(&param).and_then(|bounds| bounds.first()) {
                    Some(bound) => format!("{param}: {bound}"),
                    None => param,
                },
            )
            .collect();
        if let Some(call) = self.call.as_mut() {
            call.type_bounds = type_bounds;
        }

        let params = if node_kind == ks.compact_constructor_declaration {
            self.record_params()
        } else {
            params_node.map_or_else(Vec::new, |list| self.params(list))
        };
        let return_types = parts
            .return_type
            .filter(|ret| ret.kind_id() != ks.void_type)
            .map_or_else(Vec::new, |ret| {
                let ret_str = self.type_str(ret);
                if parts.has_dimensions {
                    vec![format!("{ret_str}[]")]
                } else {
                    vec![ret_str]
                }
            });
        if let Some(call) = self.call.as_mut() {
            call.return_type = return_types.first().cloned();
        }

        let is_variadic = is_variadic_params(params_node, self.source);
        let visibility = mods.visibility(in_interface);
        self.hir.callables.push(
            Callable::new(
                name,
                kind,
                Some(key.to_owned()),
                type_params,
                params.clone(),
                return_types,
                span,
            )
            .with_static(mods.is_static)
            .with_final(mods.is_final)
            .with_body(kind == CallableKind::Constructor || body_node.is_some())
            .with_arity(is_variadic, 0)
            .with_visibility(visibility),
        );

        self.seed_captured(span);
        for param in params {
            if let Some(param_name) = param.name {
                self.declare_local(param_name, Some(param.type_name), span);
            }
        }
        if let Some(body) = body_node {
            if node_kind == ks.constructor_declaration {
                let explicit = explicit_ctor_kind(body);
                if explicit.is_none() {
                    self.emit_implicit_super(body.span());
                }
                if explicit != Some("this") {
                    self.emit_own_init_call();
                }
            }
            self.walk(body);
        }
        self.recycle_call(saved);
    }

    /// Restores `saved` as the current callable context and recycles the finished one's scopes.
    fn recycle_call(&mut self, saved: Option<CallCtx>) {
        if let Some(finished) = mem::replace(&mut self.call, saved) {
            self.local_types.retain(|local| local.call != finished.idx);
            for mut scope in finished.scopes {
                if scope.locals.capacity() > 0 {
                    scope.locals.clear();
                    self.scope_pool.push(scope.locals);
                }
            }
        }
    }

    /// Emits the default constructor javac generates for a class declaring none.
    ///
    /// Its body invokes the superclass no-arg constructor, so it is only emitted when that
    /// call is modelled (see [`Self::emit_implicit_super`]). Lombok classes are skipped, since
    /// their annotations may generate constructors instead.
    pub(crate) fn lower_default_ctor(&mut self, node: AstNode<'_>, key: &str) {
        let ks = kinds();
        let fs = fields();
        let Some(frame) = self.frames.last() else {
            return;
        };
        if frame.members.lombok.any()
            || ((node.kind_id() == ks.enum_declaration || self.is_jdk_key(&frame.super_key))
                && frame.instance_init.is_none())
        {
            return;
        }
        let declares_ctor = node.child_by_field_id(fs.body).is_some_and(|body| {
            let mut found = false;
            for_each_named_child(body, |member| {
                if !found && member.kind_id() == ks.constructor_declaration {
                    found = true;
                }
            });
            found
        });
        if declares_ctor {
            return;
        }
        let span = node
            .child_by_field_id(fs.name)
            .map_or_else(|| node.span(), AstNode::span);
        let idx = self.hir.callables.len();
        self.hir.callables.push(
            Callable::new(
                simple_name(key).to_owned(),
                CallableKind::Constructor,
                Some(key.to_owned()),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                span,
            )
            .with_visibility(member_visibility(node, self.source, false)),
        );
        let saved = self.call.replace(CallCtx::new(idx, span, Vec::new()));
        self.emit_implicit_super(span);
        self.emit_own_init_call();
        self.recycle_call(saved);
    }

    /// Emits a constructor's call of its class's `instance_init`, if the class has one.
    pub(crate) fn emit_own_init_call(&mut self) {
        let Some(frame) = self.frames.last() else {
            return;
        };
        if frame.instance_init.is_some() {
            let root = self.type_root(&frame.key.clone());
            self.emit_init_call(root);
        }
    }

    /// Returns the record components of the innermost record as constructor parameters.
    pub(crate) fn record_params(&self) -> Vec<Param> {
        self.frames
            .last()
            .map_or_else(Vec::new, |frame| frame.record_params.clone())
    }

    /// Takes the current callable context, remembering its locals as captured variables.
    pub(crate) fn detach_call(&mut self) -> Option<CallCtx> {
        let saved = self.call.take();
        if let Some(call) = saved.as_ref() {
            let mut locals = FxHashMap::default();
            let mut type_params = FxHashMap::default();
            for scope in &call.scopes {
                #[expect(
                    clippy::iter_over_hash_type,
                    reason = "entries are inserted into a map keyed by local name and sorted on emission"
                )]
                for (name, ty) in &scope.locals {
                    let _previous = locals.insert(name.clone(), ty.clone());
                }
                #[expect(
                    clippy::iter_over_hash_type,
                    reason = "copied into a hash map keyed by local name"
                )]
                for (name, tp) in &scope.type_params {
                    let _previous = type_params.insert(name.clone(), tp.clone());
                }
            }
            self.captured.push(locals);
            self.captured_type_params.push(type_params);
        }
        saved
    }

    /// Restores a callable context taken by [`Self::detach_call`].
    pub(crate) fn restore_call(&mut self, saved: Option<CallCtx>) {
        if saved.is_some() {
            let _locals = self.captured.pop();
            let _type_params = self.captured_type_params.pop();
        }
        self.call = saved;
    }

    /// Declares the locals captured from enclosing callables in the new current callable.
    pub(crate) fn seed_captured(&mut self, decl_span: Span) {
        if self.captured.is_empty() {
            return;
        }
        let mut captured: Vec<(String, Option<String>)> = Vec::new();
        for locals in &self.captured {
            let start = captured.len();
            captured.extend(locals.iter().map(|(name, ty)| (name.clone(), ty.clone())));
            if let Some(slice) = captured.get_mut(start..) {
                slice.sort_unstable_by(|lhs, rhs| lhs.0.cmp(&rhs.0));
            }
        }
        for (name, ty) in captured {
            self.declare_local(name, ty, decl_span);
        }
        if let Some(scope) = self.call.as_mut().and_then(|call| call.scopes.last_mut()) {
            for type_params in &self.captured_type_params {
                #[expect(
                    clippy::iter_over_hash_type,
                    reason = "copied into a hash map keyed by local name"
                )]
                for (name, tp) in type_params {
                    let _previous = scope.type_params.insert(name.clone(), tp.clone());
                }
            }
        }
    }

    /// Declares a local variable in the innermost scope, emitting a binding if its type is known.
    pub(crate) fn declare_local(
        &mut self,
        name: String,
        type_name: Option<String>,
        decl_span: Span,
    ) {
        let intersection_tp = type_name
            .as_deref()
            .filter(|ty| self.intersection_bounds(ty).is_some())
            .map(str::to_owned);
        let erased = type_name.map(|ty| self.erase_type_param(ty));
        self.declare_local_source(
            name.clone(),
            erased.map(|ty| BindingSource::ExplicitType { type_name: ty }),
            decl_span,
        );
        if let Some(tp) = intersection_tp
            && let Some(scope) = self.call.as_mut().and_then(|call| call.scopes.last_mut())
        {
            let _previous = scope.type_params.insert(name, tp);
        }
    }

    /// Declares a local variable in the innermost scope with an optional binding source.
    pub(crate) fn declare_local_source(
        &mut self,
        name: String,
        source: Option<BindingSource>,
        decl_span: Span,
    ) {
        let Some(call) = self.call.as_mut() else {
            return;
        };
        let explicit = if let Some(BindingSource::ExplicitType { type_name }) = source.as_ref() {
            Some(type_name.clone())
        } else {
            None
        };
        let scope_span = call.scopes.last().map_or(call.span, |scope| scope.span);
        if let Some(scope) = call.scopes.last_mut() {
            let _previous = scope.locals.insert(name.clone(), explicit);
        }
        if let Some(binding_source) = source {
            self.hir.bindings.push(Binding::new(
                name,
                binding_source,
                Some(call.idx),
                scope_span,
                decl_span,
            ));
        }
    }

    /// Extracts generic `<T, U>` type parameter names.
    pub(crate) fn type_params(&self, node: AstNode<'_>) -> Vec<String> {
        self.type_params_from(node.child_by_field_id(fields().type_parameters))
    }

    /// Extracts generic `<T, U>` type parameter names from an optional `type_parameters` node.
    fn type_params_from(&self, list_opt: Option<AstNode<'_>>) -> Vec<String> {
        let ks = kinds();
        let mut params = Vec::new();
        let Some(list) = list_opt else {
            return params;
        };
        for_each_named_child(list, |child| {
            if child.kind_id() == ks.type_parameter {
                let mut found = false;
                for_each_named_child(child, |id| {
                    let id_kind = id.kind_id();
                    if !found && (id_kind == ks.type_identifier || id_kind == ks.identifier) {
                        params.push(self.text(id).to_owned());
                        found = true;
                    }
                });
            }
        });
        params
    }

    /// Extracts all upper bounds of each bounded generic type parameter (`T extends A & B`
    /// maps `T` to `[A, B]`).
    pub(crate) fn type_bounds(&mut self, node: AstNode<'_>) -> FxHashMap<String, Vec<String>> {
        self.type_bounds_from(node.child_by_field_id(fields().type_parameters))
    }

    /// Extracts all upper bounds of each bounded generic type parameter from an optional
    /// `type_parameters` node.
    fn type_bounds_from(
        &mut self,
        list_opt: Option<AstNode<'_>>,
    ) -> FxHashMap<String, Vec<String>> {
        let ks = kinds();
        let mut bounds = FxHashMap::default();
        let Some(list) = list_opt else {
            return bounds;
        };
        for_each_named_child(list, |param| {
            let mut name_node = None;
            let mut type_bound_node = None;
            for_each_named_child(param, |child| {
                let kind = child.kind_id();
                if (kind == ks.type_identifier || kind == ks.identifier) && name_node.is_none() {
                    name_node = Some(child);
                } else if kind == ks.type_bound && type_bound_node.is_none() {
                    type_bound_node = Some(child);
                } else {
                    // Annotations or other children.
                }
            });
            if let (Some(name), Some(type_bound)) = (name_node, type_bound_node) {
                let name_text = self.text(name).to_owned();
                let mut bound_tys = Vec::new();
                for_each_named_child(type_bound, |bound| {
                    if !ks.is_comment(bound.kind_id()) {
                        let ty = self.type_str(bound);
                        if !ty.is_empty() {
                            bound_tys.push(ty);
                        }
                    }
                });
                if !bound_tys.is_empty() {
                    let _previous = bounds.insert(name_text, bound_tys);
                }
            }
        });
        bounds
    }

    /// Returns all bounds of `ty` if it is an intersection-bounded type parameter in scope
    /// (`bounds.len() > 1`).
    pub(crate) fn intersection_bounds(&self, ty: &str) -> Option<&[String]> {
        if let Some(call) = self.call.as_ref()
            && call.type_params.iter().any(|param| param == ty)
        {
            return call
                .type_bounds
                .get(ty)
                .filter(|bounds| bounds.len() > 1)
                .map(Vec::as_slice);
        }
        for frame in self.frames.iter().rev() {
            if frame.type_params.iter().any(|param| param == ty) {
                return frame
                    .type_bounds
                    .get(ty)
                    .filter(|bounds| bounds.len() > 1)
                    .map(Vec::as_slice);
            }
        }
        None
    }

    /// Returns the borrowed upper bound of `ty` if it is a bounded type parameter in scope.
    pub(crate) fn erase_type_param_ref(&self, ty: &str) -> Option<&str> {
        if let Some(call) = self.call.as_ref()
            && call.type_params.iter().any(|param| param == ty)
        {
            return call
                .type_bounds
                .get(ty)
                .and_then(|bounds| bounds.first())
                .map(String::as_str);
        }
        for frame in self.frames.iter().rev() {
            if frame.type_params.iter().any(|param| param == ty) {
                return frame
                    .type_bounds
                    .get(ty)
                    .and_then(|bounds| bounds.first())
                    .map(String::as_str);
            }
        }
        None
    }

    /// Returns the upper bound of `ty` when it is a bounded type parameter in scope, so a
    /// local of type `T extends Node` dispatches like a `Node`.
    pub(crate) fn erase_type_param(&self, ty: String) -> String {
        self.erase_type_param_ref(&ty).map_or(ty, str::to_owned)
    }

    /// Extracts parameters from a `formal_parameters` node with canonical type strings.
    pub(crate) fn params(&mut self, list: AstNode<'_>) -> Vec<Param> {
        let ks = kinds();
        let fs = fields();
        let mut params = Vec::new();
        for_each_named_child(list, |child| {
            let kind = child.kind_id();
            if kind == ks.formal_parameter {
                let (ty_node, name_node, dims_node) =
                    three_fields(child, fs.type_, fs.name, fs.dimensions);
                if let Some(ty) = ty_node {
                    let name = name_node.map(|id| self.text(id).to_owned());
                    let ty_str = self.type_str(ty);
                    let full_ty = if dims_node.is_some() {
                        format!("{ty_str}[]")
                    } else {
                        ty_str
                    };
                    params.push(Param::new(name, full_ty));
                }
            } else if child.is_error() {
                if let Some((ty, name)) = misparsed_spread(child, self.source) {
                    let ty_str = self.type_str(ty);
                    params.push(Param::new(Some(name.to_owned()), format!("{ty_str}[]")));
                }
            } else if kind == ks.spread_parameter {
                let mut ty_str = None;
                let mut name = None;
                for_each_named_child(child, |part| {
                    let part_kind = part.kind_id();
                    if part_kind == ks.variable_declarator {
                        name = part
                            .child_by_field_id(fs.name)
                            .map(|id| self.text(id).to_owned());
                    } else if part_kind != ks.modifiers && ty_str.is_none() {
                        ty_str = Some(self.type_str(part));
                    } else {
                        // Annotations and modifiers carry no type information.
                    }
                });
                if let Some(ty) = ty_str {
                    params.push(Param::new(name, format!("{ty}[]")));
                }
            } else {
                // Receiver parameters or comments.
            }
        });
        params
    }

    /// Finalizes the file: emits synthetic alias imports for every referenced type key.
    pub(crate) fn finish(mut self, span: Span) -> hir::File {
        let mut external: Vec<String> = mem::take(&mut self.used)
            .into_iter()
            .filter(|key| !self.declared.contains_key(key))
            .collect();
        external.sort_unstable();
        for key in external {
            let dotted = self.fallback_name(&key);
            // A member type named through an on-demand outer type (`Map.Entry`) yields with it.
            let outer = key.split_once('$').map_or(key.as_str(), |(outer, _)| outer);
            let yields = self.yielding.contains(outer);
            self.hir
                .imports
                .push(Import::new(dotted, None, Some(key), false, span).with_yielding(yields));
        }
        self.hir.package = None;
        self.hir
    }
}

impl Lowerer<'_> {
    /// The dotted name the external type `key` is imported as: the JDK or on-demand-imported
    /// type a package-keyed name falls back to (a member type of one through its outer
    /// type), else the key's own name.
    fn fallback_name(&self, key: &str) -> String {
        let mut outer = key;
        loop {
            if let Some(dotted) = self
                .jdk_fallbacks
                .get(outer)
                .or_else(|| self.import_fallbacks.get(outer))
            {
                let nested = key.get(outer.len()..).unwrap_or_default();
                return format!("{dotted}{}", nested.replace('$', "."));
            }
            match outer.rsplit_once('$') {
                Some((enclosing, _nested)) => outer = enclosing,
                None => return names::key_to_dotted(key),
            }
        }
    }
}

impl CallCtx {
    /// Creates a context for the callable at `idx` with a single top-level scope.
    pub(crate) fn new(idx: usize, span: Span, type_params: Vec<String>) -> Self {
        Self {
            idx,
            span,
            return_type: None,
            type_params,
            type_bounds: FxHashMap::default(),
            scopes: vec![Scope {
                span,
                locals: FxHashMap::default(),
                type_params: FxHashMap::default(),
            }],
            shadowed: FxHashSet::default(),
            lambda_results: Vec::new(),
        }
    }
}

/// Returns `true` if `params_node` declares a varargs parameter (including tree-sitter's
/// misparsed annotated spread parameter).
fn is_variadic_params(params_node: Option<AstNode<'_>>, source: &str) -> bool {
    let spread_kind = kinds().spread_parameter;
    params_node.is_some_and(|list| {
        let mut found = false;
        for_each_named_child(list, |param| {
            if !found
                && (param.kind_id() == spread_kind || misparsed_spread(param, source).is_some())
            {
                found = true;
            }
        });
        found
    })
}

/// The type node and name of an annotated varargs parameter (`Object @Nullable ... args`)
/// that tree-sitter misparses into an `ERROR` node of the parameter list: a loose type node
/// followed by an annotation spanning `@Nullable ... args`.
fn misparsed_spread<'tree, 'src>(
    param: AstNode<'tree>,
    source: &'src str,
) -> Option<(AstNode<'tree>, &'src str)> {
    let ks = kinds();
    let mut loose_type = None;
    let mut cursor = param.walk();
    if cursor.goto_first_child() {
        loop {
            let raw = cursor.node();
            if raw.is_named() {
                let child = AstNode::new(raw);
                let kind = child.kind_id();
                if kind == ks.type_identifier
                    || kind == ks.generic_type
                    || kind == ks.scoped_type_identifier
                    || kind == ks.integral_type
                    || kind == ks.floating_point_type
                    || kind == ks.boolean_type
                    || kind == ks.array_type
                {
                    loose_type = Some(child);
                } else if kind == ks.marker_annotation || kind == ks.annotation {
                    let (_annotation, tail) = child.text(source).rsplit_once("...")?;
                    let name = tail.trim();
                    let is_name = !name.is_empty()
                        && name
                            .chars()
                            .all(|ch| ch.is_alphanumeric() || ch == '_' || ch == '$');
                    return loose_type.filter(|_ty| is_name).map(|ty| (ty, name));
                } else {
                    // Other error children.
                }
            }
            if !cursor.goto_next_sibling() {
                break;
            }
        }
    }
    None
}
