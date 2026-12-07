//! Canonical type keys: resolves Java type names to package-qualified, `.`-free keys.

use alloc::borrow::Cow;

use crate::ast::{AstNode, fields, for_each_named_child, kinds, two_fields};
use crate::body::is_tabled_jdk_type;
use crate::extract::Lowerer;
use crate::jdk;

/// Where a simple type name comes from when neither its file nor (as far as the file shows)
/// its package declares it ([`Lowerer::on_demand`]).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum OnDemand {
    /// The JDK type of this key: exactly one of `java.lang` and the on-demand imports the
    /// JDK's API table lists has it.
    Jdk(String),
    /// This dotted name: none of the listed packages has the name, and one on-demand import
    /// of a package the table does not list (a library's or the workspace's) may.
    Import(String),
    /// No import, or several, may declare it.
    Unknown,
}

/// Key of `java.lang.Object`, the implicit superclass.
pub(crate) const OBJECT: &str = "java/lang/Object";
/// Methods every class inherits from `java.lang.Object`.
pub(crate) const OBJECT_METHODS: &[&str] = &[
    "clone",
    "equals",
    "finalize",
    "getClass",
    "hashCode",
    "notify",
    "notifyAll",
    "toString",
    "wait",
];
/// Key of `java.lang.Enum`, the implicit superclass of enums.
pub(crate) const ENUM: &str = "java/lang/Enum";
/// Key of `java.lang.Record`, the implicit superclass of records.
pub(crate) const RECORD: &str = "java/lang/Record";
/// Key of `java.lang.String`, the type of string literals.
pub(crate) const STRING: &str = "java/lang/String";
/// Non-yielding key for explicit `java.lang.String` references and string/text-block
/// literals, immune to same-package `String` shadowing (JLS 6.4.1 / JAVA5-5).
pub(crate) const STRING_EXPLICIT: &str = "java/lang#fqn/String";
/// The argument type of a lambda or method reference (`map(s -> 1)`, `run(this::go)`): it
/// passes only to a functional interface parameter, never to a class, array or primitive
/// one ([`uhdiff_hir::CallSite::arg_types`]). Lambdas encode their syntactic parameter count
/// as `<lambda>:N` so overloads can also be narrowed by SAM arity (JAVA5-7).
pub(crate) const FUNCTION_ARG: &str = "<lambda>";

/// Encodes [`FUNCTION_ARG`] with an optional syntactic parameter count (`<lambda>:N`).
pub(crate) fn function_arg_with_arity(arity: Option<usize>) -> String {
    arity.map_or_else(
        || FUNCTION_ARG.to_owned(),
        |count| format!("{FUNCTION_ARG}:{count}"),
    )
}

/// Returns `true` if `ty` is [`FUNCTION_ARG`] or an arity-qualified `<lambda>:N` marker.
pub(crate) fn is_function_arg(ty: &str) -> bool {
    ty == FUNCTION_ARG
        || ty
            .strip_prefix(FUNCTION_ARG)
            .and_then(|rest| rest.strip_prefix(':'))
            .is_some_and(|digits| {
                !digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit())
            })
}
/// Key of `java.lang.Class`, the type of class literals.
pub(crate) const CLASS: &str = "java/lang/Class";

/// Whether the JDK type `key` (`java/lang/Thread`, `java/util/TimerTask`) declares or
/// inherits a method named `method`, read from the JDK's API table ([`jdk::declares_method`]):
/// `Some(true)` it does, `Some(false)` it surely does not. `None` when the table does not
/// have the type (a library type, or a JDK type outside the table), whose members are
/// unknown: a bare call of the name in a subclass may be the base's.
pub(crate) fn jdk_type_declares(key: &str, method: &str) -> Option<bool> {
    jdk::declares_method(key, method)
}

/// [`jdk_type_declares`] for a field (`out` of `java/io/FilterWriter`).
pub(crate) fn jdk_type_has_field(key: &str, field: &str) -> Option<bool> {
    jdk::declares_field(key, field)
}

/// Returns `true` if `key` names a JDK type (`java/...` or `javax/...`).
pub(crate) fn is_jdk(key: &str) -> bool {
    key.starts_with("java/") || key.starts_with("javax/")
}

/// Returns `true` if `name` is a `java.lang` type whose JDK identity the adapter relies on
/// (the root types, the type of string and class literals, and the types its typing tables
/// read), so it keeps its canonical `java/lang/<name>` key. Every other `java.lang` name
/// defers to a same-package declaration first (JLS 6.4.1: a type declared in the
/// compilation unit's package shadows the implicit `java.lang.*` import).
fn is_core_java_lang(name: &str) -> bool {
    matches!(
        name,
        "AutoCloseable"
            | "CharSequence"
            | "Class"
            | "Cloneable"
            | "Comparable"
            | "Enum"
            | "Iterable"
            | "Object"
            | "String"
            | "StringBuffer"
            | "StringBuilder"
            | "ThreadLocal"
    )
}

/// Whether `java.lang` has a public type named `name` (every compilation unit imports the
/// package on demand).
fn is_java_lang(name: &str) -> bool {
    jdk::package_has_type("java/lang", name) == Some(true)
}

/// Converts a dotted package name (`a.b.c`) into key form (`a/b/c`).
pub(crate) fn dotted_to_path(dotted: &str) -> String {
    dotted
        .split('.')
        .map(str::trim)
        .filter(|seg| !seg.is_empty())
        .collect::<Vec<_>>()
        .join("/")
}

/// Converts a fully qualified name (`a.b.Outer.Inner`) into a key (`a/b/Outer$Inner`).
///
/// Lowercase leading segments are the package; the first capitalized segment starts the
/// class nest. A name without capitalized segments treats its last segment as the class.
pub(crate) fn fqn_to_key(dotted: &str) -> String {
    let segs: Vec<&str> = dotted
        .split('.')
        .map(str::trim)
        .filter(|seg| !seg.is_empty())
        .collect();
    let class_start = segs
        .iter()
        .position(|seg| seg.starts_with(|ch: char| ch.is_ascii_uppercase()))
        .unwrap_or_else(|| segs.len().saturating_sub(1));
    let (pkg, classes) = segs.split_at(class_start.min(segs.len()));
    let class_part = classes.join("$");
    if pkg.is_empty() {
        class_part
    } else {
        format!("{}/{class_part}", pkg.join("/"))
    }
}

/// Strips any `#fqn/` non-yielding marker back to a canonical `/` separator.
pub(crate) fn strip_fqn_marker(key: &str) -> Cow<'_, str> {
    if key.contains("#fqn/") {
        Cow::Owned(key.replace("#fqn/", "/"))
    } else {
        Cow::Borrowed(key)
    }
}

/// Marks a JDK `fqn_to_key` result with `#fqn/` so explicit FQN references (`java.lang.String`,
/// `java.util.List`) do not share a yielding synthetic import with unqualified names.
pub(crate) fn fqn_explicit_key(fqn: &str) -> String {
    if is_jdk(fqn)
        && let Some((pkg, cls)) = fqn.rsplit_once('/')
    {
        format!("{pkg}#fqn/{cls}")
    } else {
        fqn.to_owned()
    }
}

/// Converts a key (`a/b/Outer$Inner`) back into its dotted name (`a.b.Outer.Inner`).
pub(crate) fn key_to_dotted(key: &str) -> String {
    strip_fqn_marker(key).replace(['/', '$'], ".")
}

/// Strips generic arguments and array dimensions (`a/List<a/Foo>[]` to `a/List`) without allocating.
pub(crate) fn strip_generics_str(ty: &str) -> &str {
    ty.split(['<', '[']).next().unwrap_or(ty).trim()
}

/// Strips generic arguments and array dimensions (`a/List<a/Foo>[]` to `a/List`).
pub(crate) fn strip_generics(ty: &str) -> String {
    strip_generics_str(ty).to_owned()
}

/// Returns `true` if `name` reads like a class name (`CamelCase`, not `ALL_CAPS`).
fn is_camel_case(name: &str) -> bool {
    name.starts_with(|ch: char| ch.is_ascii_uppercase()) && name.chars().any(char::is_lowercase)
}

impl<'src> Lowerer<'src> {
    /// The JDK key that `key` denotes when this file's package declares no type of its name
    /// (a deferred `java.lang` or on-demand JDK name), otherwise `key` itself.
    pub(crate) fn jdk_view(&self, key: &str) -> String {
        let normalized = strip_fqn_marker(key);
        let bare = strip_generics_str(normalized.as_ref());
        if let Some(dotted) = self.jdk_fallbacks.get(bare) {
            let rest = normalized.get(bare.len()..).unwrap_or_default();
            format!("{}{rest}", fqn_to_key(dotted))
        } else {
            normalized.into_owned()
        }
    }

    /// Whether `key` names a JDK type, reading a deferred JDK name ([`Self::jdk_view`]) as
    /// the JDK type it denotes unless the package declares one of its name.
    pub(crate) fn is_jdk_key(&self, key: &str) -> bool {
        is_jdk(key) || self.jdk_fallbacks.contains_key(key)
    }

    /// Returns `true` if `name` is a generic type parameter in scope.
    pub(crate) fn is_type_param(&self, name: &str) -> bool {
        self.call
            .as_ref()
            .is_some_and(|call| call.type_params.iter().any(|param| param == name))
            || self
                .frames
                .iter()
                .any(|frame| frame.type_params.iter().any(|param| param == name))
    }

    /// Returns `true` if `key` may be a class of this repository: a class declared in this
    /// file, or a type not declared here whose package shares this file's first three
    /// package segments (all of them for shorter packages).
    pub(crate) fn may_be_repo_class(&self, key: &str) -> bool {
        if let Some(members) = self.declared.get(key) {
            return members.is_class;
        }
        if self.jdk_fallbacks.contains_key(key) {
            return false;
        }
        let own: Vec<&str> = self.package.split('/').take(3).collect();
        let theirs: Vec<&str> = key.split('/').collect();
        !self.package.is_empty()
            && theirs.len() > own.len()
            && theirs
                .iter()
                .zip(&own)
                .all(|(theirs_seg, own_seg)| theirs_seg == own_seg)
    }

    /// Records `key` as referenced so a synthetic alias import is emitted for it.
    pub(crate) fn use_key(&mut self, key: &str) {
        if !self.used.contains(key) {
            let _inserted = self.used.insert(key.to_owned());
        }
    }

    /// Returns the key of a type nested in an enclosing class or declared at top level.
    pub(crate) fn declared_key(&self, name: &str) -> Option<String> {
        if !self.declared_simple_names.contains(name) {
            return None;
        }
        // A local class in scope shadows member and top-level types of its name (JLS 6.4.1).
        if let Some(local) = self
            .local_types
            .iter()
            .rev()
            .find(|local| local.name == name)
        {
            return Some(local.key.clone());
        }
        for frame in self.frames.iter().rev() {
            let nested = format!("{}${name}", frame.key);
            if self
                .declared
                .get(&nested)
                .is_some_and(|members| !members.is_constant_body)
            {
                return Some(nested);
            }
        }
        let top = self.top_level_key(name);
        self.declared.contains_key(&top).then_some(top)
    }

    /// Returns `true` if `name` is a type that is declared, imported, or in `java.lang`.
    pub(crate) fn is_known_type(&self, name: &str) -> bool {
        self.is_type_param(name)
            || self.declared_key(name).is_some()
            || self.imports.contains_key(name)
            || self.jdk_glob_key(name).is_some()
    }

    /// Where the simple type name `name` comes from when this file neither declares nor
    /// single-type-imports it and its package has no type of the name (JLS 6.4.1, 7.5.2): the
    /// implicit `java.lang.*` and this file's on-demand imports, read from the JDK's API
    /// table where it lists the imported package in full.
    pub(crate) fn on_demand(&self, name: &str) -> OnDemand {
        let mut found: Option<String> = None;
        let mut ambiguous = false;
        let mut unlisted: Vec<&str> = Vec::new();
        if is_java_lang(name) {
            found = Some(format!("java/lang/{name}"));
        }
        for dotted in &self.glob_imports {
            let package = dotted_to_path(dotted);
            // `import java.util.Map.*;` brings in the member types of a class.
            let member = format!("{}${name}", fqn_to_key(dotted));
            let hit = match jdk::package_has_type(&package, name) {
                Some(true) => Some(format!("{package}/{name}")),
                Some(false) => None,
                None if jdk::is_public(&member) => Some(member),
                None if jdk::is_known(&fqn_to_key(dotted)) => None,
                None => {
                    unlisted.push(dotted.as_str());
                    None
                }
            };
            if let Some(key) = hit {
                ambiguous |= found.as_ref().is_some_and(|known| *known != key);
                found = Some(key);
            }
        }
        match (found, unlisted.as_slice()) {
            (Some(_), _) if ambiguous => OnDemand::Unknown,
            (Some(key), _) => OnDemand::Jdk(key),
            (None, [only]) => OnDemand::Import(format!("{only}.{name}")),
            (None, _) => OnDemand::Unknown,
        }
    }

    /// Returns the key of the JDK type the simple name `name` denotes through an on-demand
    /// import (`import java.util.*;`) or the implicit `java.lang.*`.
    pub(crate) fn jdk_glob_key(&self, name: &str) -> Option<String> {
        match self.on_demand(name) {
            OnDemand::Jdk(key) => Some(key),
            OnDemand::Import(_) | OnDemand::Unknown => None,
        }
    }

    /// Returns `true` if an identifier in expression position likely denotes a type.
    pub(crate) fn is_type_like(&self, name: &str) -> bool {
        self.is_known_type(name) || is_camel_case(name)
    }

    /// Resolves a simple type name to its key, following Java's scoping order.
    pub(crate) fn resolve_simple(&mut self, name: &str) -> String {
        if self.is_type_param(name) {
            return name.to_owned();
        }
        if let Some(key) = self.declared_key(name) {
            return key;
        }
        // JLS 6.4.1: a single-type import, then a type of this package, then the on-demand
        // imports and `java.lang`. Another file of the package is not visible here, so a JDK
        // name is keyed in this package with its JDK name as the fallback import.
        let key = self.imports.get(name).cloned().unwrap_or_else(|| {
            match self.on_demand(name) {
                OnDemand::Jdk(jdk_key) => {
                    let keep = if jdk_key.starts_with("java/lang/") {
                        is_core_java_lang(name)
                    } else {
                        is_tabled_jdk_type(&jdk_key)
                    };
                    if self.package.is_empty() {
                        return jdk_key;
                    }
                    if keep {
                        // The JDK key the adapter's typing reads; the core gives the name
                        // to a type of this package when there is one.
                        if !jdk_key.contains('$') {
                            let _new = self.yielding.insert(jdk_key.clone());
                        }
                        return jdk_key;
                    }
                    let pkg_key = self.top_level_key(name);
                    let _prev = self
                        .jdk_fallbacks
                        .insert(pkg_key.clone(), key_to_dotted(&jdk_key));
                    pkg_key
                }
                // The package's own type of the name, if it has one (the core knows), else
                // the one on-demand import that may declare it.
                OnDemand::Import(dotted) => {
                    let pkg_key = self.top_level_key(name);
                    let _prev = self
                        .import_fallbacks
                        .entry(pkg_key.clone())
                        .or_insert(dotted);
                    pkg_key
                }
                OnDemand::Unknown => self.top_level_key(name),
            }
        });
        self.use_key(&key);
        key
    }

    /// Resolves a dotted type reference (`Outer.Inner`, `java.util.Map.Entry`) to its key.
    pub(crate) fn resolve_dotted(&mut self, segs: &[&str]) -> String {
        let Some((first, rest)) = segs.split_first() else {
            return String::new();
        };
        if rest.is_empty() {
            return self.resolve_simple(first);
        }
        let mut key = if self.is_known_type(first) || is_camel_case(first) {
            let base = self.resolve_simple(first);
            rest.iter().fold(base, |acc, seg| format!("{acc}${seg}"))
        } else {
            let fqn = fqn_to_key(&segs.join("."));
            fqn_explicit_key(&fqn)
        };
        if key.is_empty() {
            key = segs.join("/");
        }
        self.use_key(&key);
        key
    }

    /// Collects the class types named inside the type arguments of `node`
    /// (`CodeBlock` for `Map<String, List<CodeBlock>>`), skipping type parameters in scope.
    pub(crate) fn type_arg_components(&mut self, node: AstNode<'_>, out: &mut Vec<String>) {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.type_arguments {
            for_each_named_child(node, |arg| self.type_arg_leaf(arg, out));
        } else if kind == ks.generic_type
            || kind == ks.array_type
            || kind == ks.wildcard
            || kind == ks.annotated_type
        {
            for_each_named_child(node, |child| self.type_arg_components(child, out));
        } else {
            // Other type nodes have no nested type arguments.
        }
    }

    /// Records one type argument and recurses into its own type arguments.
    fn type_arg_leaf(&mut self, arg: AstNode<'_>, out: &mut Vec<String>) {
        let ks = kinds();
        let kind = arg.kind_id();
        if kind == ks.type_identifier || kind == ks.scoped_type_identifier {
            if !self.is_type_param(self.text(arg)) {
                let ty = self.type_str(arg);
                if !out.contains(&ty) {
                    out.push(ty);
                }
            }
        } else if kind == ks.generic_type {
            if let Some(base) = arg.named_child(0) {
                self.type_arg_leaf(base, out);
            }
            self.type_arg_components(arg, out);
        } else if kind == ks.array_type {
            if let Some(elem) = arg.child_by_field_id(fields().element) {
                self.type_arg_leaf(elem, out);
            }
        } else if kind == ks.wildcard || kind == ks.annotated_type {
            for_each_named_child(arg, |child| self.type_arg_leaf(child, out));
        } else {
            // Primitive or other non-reference type argument.
        }
    }

    /// Lowers a type node into its canonical type string (generic arguments included).
    pub(crate) fn type_str(&mut self, node: AstNode<'_>) -> String {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.type_identifier || kind == ks.identifier {
            let name = self.text(node);
            self.resolve_simple(name)
        } else if kind == ks.scoped_type_identifier || kind == ks.scoped_identifier {
            let mut segs = Vec::new();
            self.scoped_segments(node, &mut segs);
            self.resolve_dotted(&segs)
        } else if kind == ks.generic_type {
            let mut base = String::new();
            let mut args = Vec::new();
            for_each_named_child(node, |child| {
                if child.kind_id() == ks.type_arguments {
                    for_each_named_child(child, |arg| {
                        args.push(self.type_str(arg));
                    });
                } else if base.is_empty() {
                    base = self.type_str(child);
                } else {
                    // Annotations on the generic type carry no type information.
                }
            });
            if args.is_empty() {
                base
            } else {
                format!("{base}<{}>", args.join(", "))
            }
        } else if kind == ks.array_type {
            let fs = fields();
            let (elem_node, dims_node) = two_fields(node, fs.element, fs.dimensions);
            if let Some(elem) = elem_node {
                // `T[][]` is one `array_type` whose `dimensions` holds every `[]`.
                let depth = dims_node.map_or(1, |dims| self.text(dims).matches('[').count().max(1));
                format!("{}{}", self.type_str(elem), "[]".repeat(depth))
            } else {
                self.text(node).to_owned()
            }
        } else if kind == ks.wildcard || kind == ks.annotated_type {
            let mut inner = None;
            for_each_named_child(node, |child| {
                let child_kind = child.kind_id();
                if child_kind != ks.annotation
                    && child_kind != ks.marker_annotation
                    && child_kind != ks.super_kw
                {
                    inner = Some(child);
                }
            });
            inner.map_or_else(|| "?".to_owned(), |child| self.type_str(child))
        } else {
            self.text(node).split_whitespace().collect()
        }
    }

    /// Collects the identifier segments of a scoped type, skipping generics and annotations.
    pub(crate) fn scoped_segments(&self, node: AstNode<'_>, out: &mut Vec<&'src str>) {
        let ks = kinds();
        for_each_named_child(node, |child| {
            let kind = child.kind_id();
            if kind == ks.type_identifier || kind == ks.identifier {
                out.push(self.text(child));
            } else if kind == ks.scoped_type_identifier || kind == ks.scoped_identifier {
                self.scoped_segments(child, out);
            } else if kind == ks.generic_type {
                if let Some(base) = child.named_child(0) {
                    let base_kind = base.kind_id();
                    if base_kind == ks.type_identifier || base_kind == ks.identifier {
                        out.push(self.text(base));
                    } else {
                        self.scoped_segments(base, out);
                    }
                }
            } else {
                // Annotations and other trivia carry no path segment.
            }
        });
    }
}
