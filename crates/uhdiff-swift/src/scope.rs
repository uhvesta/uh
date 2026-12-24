//! Keys for nested Swift types and lexical resolution of type references to those keys.
//!
//! The core indexes types and methods by the last `.`-separated segment of a name, so two
//! nested types `SplitArguments.Element` and `NameSpecification.Element` would collide on
//! `Element`. Nested types are therefore keyed `Outer~Inner`: `~` survives the core's name
//! normalization and, unlike `.` or `$`, is not split by its nested-name matching, which
//! would let a bare `Element` match a nested `Outer~Element` out of scope. Every type
//! reference is rewritten to the key it denotes: a simple name is looked up from the
//! innermost enclosing type outwards, and a dotted path `Outer.Inner` becomes `Outer~Inner`.

use alloc::collections::{BTreeMap, BTreeSet};
use core::cell::RefCell;
use core::mem;

use uhdiff_hir::hir::{self, BindingSource};

use crate::stdlib;
use crate::types::{starts_uppercase, strip_generics};

/// Separator between the segments of a nested type key.
const NESTED: char = '~';

/// Associated types of `Sequence`/`Collection` that conforming types usually declare.
const COLLECTION_ASSOCIATED: [&str; 5] = ["Element", "Index", "Indices", "Iterator", "SubSequence"];

/// Returns the key of a type named `simple` declared inside the type keyed `outer`.
pub(crate) fn nested_key(outer: Option<&str>, simple: &str) -> String {
    outer.map_or_else(|| simple.to_owned(), |key| format!("{key}{NESTED}{simple}"))
}

/// Resolves type references of one file to nested type keys.
#[derive(Debug, Default)]
pub(crate) struct Resolver {
    /// Keys of the types declared or extended in the file.
    pub declared: BTreeSet<String>,
    /// Keys of the types declared (not merely extended) in the file.
    pub defined: BTreeSet<String>,
    /// Keys of the types extended in the file.
    pub extended: BTreeSet<String>,
    /// Inherited types (as written) of the types declared or extended in the file.
    pub inherits: BTreeMap<String, Vec<String>>,
    /// Unconditional inherited types declared on a type's primary `struct`/`class`/`enum` header.
    pub primary_inherits: BTreeMap<String, Vec<String>>,
    /// Same-file non-function `typealias` keys mapped to their raw target type path.
    pub aliases: BTreeMap<String, String>,
    /// Same-file parameterized `typealias` keys (`BigString~_Rope`) mapped to their full
    /// canonical target (`Rope<_Chunk>`) so generic arguments survive into fields and calls.
    pub generic_aliases: BTreeMap<String, String>,
    /// Modules imported by the file.
    pub modules: BTreeSet<String>,
    /// Keys of the aliases whose targets are being resolved, outermost first.
    pub expanding: RefCell<Vec<String>>,
}

/// Associated types of `Sequence`/`Collection` that are never top-level types and inside a
/// workspace type extension almost always refer to that type's nested associated type.
const IMPLICIT_NESTED_ASSOCIATED: [&str; 4] = ["Index", "Indices", "Iterator", "SubSequence"];

impl Resolver {
    /// Rewrites every type path in `raw` (a type string, receiver expression or qualifier)
    /// to nested keys, resolving simple names from `scope` (the enclosing type key) outwards.
    pub(crate) fn resolve(&self, raw: &str, scope: Option<&str>) -> String {
        self.resolve_with(raw, scope, false)
    }

    /// Like [`Self::resolve`], but also qualifies undeclared collection associated types
    /// (`Index`, `Iterator`, `Indices`, `SubSequence`) under `scope` when `scope` is a
    /// workspace type (for cross-file `extension BigString { ... Index(...) }`).
    pub(crate) fn resolve_with_assoc(&self, raw: &str, scope: Option<&str>) -> String {
        self.resolve_with(raw, scope, true)
    }

    /// Rewrites every type path in `raw` to nested keys.
    fn resolve_with(&self, raw: &str, scope: Option<&str>, qualify_assoc: bool) -> String {
        let mut out = String::with_capacity(raw.len());
        let mut rest = raw;
        while let Some(ch) = rest.chars().next() {
            if !is_ident_char(ch) {
                out.push(ch);
                rest = rest.get(ch.len_utf8()..).unwrap_or_default();
                continue;
            }
            let (segments, remainder) = split_path(rest);
            let mut resolved = self.resolve_path(&segments, scope, qualify_assoc);
            if remainder.starts_with('<')
                && is_key(&resolved)
                && starts_uppercase(&resolved)
                && !self.generic_aliases.contains_key(&resolved)
            {
                resolved = self.expand_alias_head(&resolved);
            }
            // Generic outer type followed by a nested type (`Outer<A, B>.Inner` ->
            // `Outer~Inner<A, B>`, or `Outer<A>.Inner<B>` -> `Outer~Inner<B>`).
            if is_key(&resolved)
                && starts_uppercase(&resolved)
                && let Some((inner_args, after_angles)) = split_balanced_generics(remainder)
                && let Some(after_dot) = after_angles.strip_prefix('.')
                && after_dot.chars().next().is_some_and(is_ident_char)
            {
                let (nested_segs, after_nested) = split_path(after_dot);
                if nested_segs
                    .first()
                    .is_some_and(|head| starts_uppercase(head))
                {
                    let mut consumed = 0_usize;
                    for seg in &nested_segs {
                        if !starts_uppercase(seg) {
                            break;
                        }
                        resolved = nested_key(Some(&resolved), seg);
                        consumed = consumed.saturating_add(1);
                    }
                    let tail = nested_segs.get(consumed..).unwrap_or_default();
                    out.push_str(&resolved);
                    if !tail.is_empty() {
                        out.push('.');
                        out.push_str(&tail.join("."));
                    } else if !after_nested.starts_with('<') {
                        let resolved_args = self.resolve_with(inner_args, scope, qualify_assoc);
                        out.push('<');
                        out.push_str(&resolved_args);
                        out.push('>');
                    } else {
                        // Inner nested type carries its own generic arguments; keep those.
                    }
                    rest = after_nested;
                    continue;
                }
            }
            out.push_str(&resolved);
            rest = remainder;
        }
        out
    }

    /// Resolves one dotted identifier path.
    fn resolve_path(&self, segments: &[&str], scope: Option<&str>, qualify_assoc: bool) -> String {
        let Some((&head, rest)) = segments.split_first() else {
            return String::new();
        };
        if stdlib::is_module(head) {
            return resolve_stdlib_module_path(head, rest);
        }
        if self.modules.contains(head) {
            // A workspace or package module prefix (`Lib.Foo`) names no type itself.
            return match rest {
                [] => head.to_owned(),
                _ => self.resolve_path(rest, None, false),
            };
        }
        if !starts_uppercase(head) || head.contains(NESTED) {
            return segments.join(".");
        }
        let mut key = self.resolve_simple(head, scope);
        if qualify_assoc
            && key == head
            && IMPLICIT_NESTED_ASSOCIATED.contains(&head)
            && !self.declared.contains(head)
            && let Some(owner) = scope
            && !stdlib::is_type(owner)
        {
            key = nested_key(Some(owner), head);
        }
        if !rest.is_empty() {
            key = self.expand_alias_head(&key);
        }
        let mut consumed = 0_usize;
        for seg in rest {
            if !starts_uppercase(seg) {
                break;
            }
            key = nested_key(Some(&key), seg);
            consumed = consumed.saturating_add(1);
        }
        let tail = rest.get(consumed..).unwrap_or_default();
        if tail.is_empty() {
            key
        } else {
            format!("{key}.{}", tail.join("."))
        }
    }

    /// Resolves a simple type name from the innermost enclosing type of `scope` outwards.
    fn resolve_simple(&self, name: &str, scope: Option<&str>) -> String {
        let mut current = scope;
        while let Some(key) = current {
            let candidate = nested_key(Some(key), name);
            if self.declared.contains(&candidate) {
                return candidate;
            }
            current = key.rsplit_once(NESTED).map(|(outer, _)| outer);
        }
        name.to_owned()
    }

    /// Expands a same-file `typealias` key (`Outer~Word`) to its resolved target key
    /// (`_HTable~Word`) when used as the prefix of a dotted path (`Word.wordShift`). An alias
    /// met again while its own target is resolved (`typealias Body = Body.Content`, or
    /// `A = B.X` beside `B = A.X`) stands for itself.
    fn expand_alias_head(&self, initial: &str) -> String {
        let mut current = initial.to_owned();
        for _ in 0..4_u8 {
            let Some(target) = self.aliases.get(&current) else {
                break;
            };
            if self.expanding.borrow().contains(&current) {
                break;
            }
            let alias_scope = current.rsplit_once(NESTED).map(|(outer, _)| outer);
            self.expanding.borrow_mut().push(current.clone());
            let resolved = self.resolve(target, alias_scope);
            let _done = self.expanding.borrow_mut().pop();
            if resolved.is_empty() || resolved == current || !is_key(&resolved) {
                break;
            }
            current = resolved;
        }
        current
    }

    /// Returns the nested keys a type path `raw` may denote when its head is declared in
    /// another file: inside `A~B`, an undeclared `Bitmap` may be `A~B~Bitmap` or `A~Bitmap`
    /// (a type nested by an extension elsewhere). Only plain uppercase paths whose head is
    /// not a file-level type, stdlib type or module qualify; keys that exist nowhere resolve
    /// to nothing, so the caller appends them after the lexical reading.
    fn outer_candidates(&self, raw: &str, scope: Option<&str>) -> Vec<String> {
        let path = raw.split('<').next().unwrap_or(raw).trim();
        let segments: Vec<&str> = path.split('.').collect();
        let plain = segments.iter().all(|seg| {
            starts_uppercase(seg)
                && seg
                    .chars()
                    .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
        });
        let Some(&head) = segments.first() else {
            return Vec::new();
        };
        if !plain
            || stdlib::is_type(head)
            || stdlib::is_module(head)
            || self.modules.contains(head)
            || self.declared.contains(head)
            || self.resolve_simple(head, scope) != head
        {
            return Vec::new();
        }
        let suffix = segments.join(&NESTED.to_string());
        // A type with extensions may declare nested types in other files, which shadow the
        // outer ones. Collection associated types are redeclared at nearly every level, so
        // for those the walk stops at the first scope this file does not define in one piece.
        let common = COLLECTION_ASSOCIATED.contains(&head);
        let mut out = Vec::new();
        let mut current = scope;
        while let Some(key) = current {
            let outer = key.rsplit_once(NESTED).map(|(parent, _)| parent);
            out.push(nested_key(Some(key), &suffix));
            // Nested types of a superclass, and typealiases of protocol extensions, are
            // members of the inheriting type too.
            for base in self.inherits.get(key).into_iter().flatten() {
                let base_key = self.resolve(base, outer);
                if !stdlib::is_type(&base_key) && is_key(&base_key) {
                    out.push(nested_key(Some(&base_key), &suffix));
                }
            }
            if common && (!self.defined.contains(key) || self.extended.contains(key)) {
                break;
            }
            current = outer;
        }
        out
    }

    /// Expands a same-file parameterized `typealias` key (`BigString~_Rope`) to its full
    /// resolved generic target (`Rope<BigString~_Chunk>`), preserving generic arguments.
    fn expand_generic_alias(&self, initial: &str) -> Option<String> {
        let mut current = initial.to_owned();
        let mut expanded = false;
        for _ in 0..4_u8 {
            let Some(target) = self.generic_aliases.get(&current) else {
                break;
            };
            let alias_scope = current.rsplit_once(NESTED).map(|(outer, _)| outer);
            let resolved = self.resolve(target, alias_scope);
            if resolved.is_empty() || resolved == current {
                break;
            }
            current = resolved;
            expanded = true;
        }
        expanded.then_some(current)
    }

    /// Qualifies undeclared single-segment underscore-prefixed nested generic arguments inside a
    /// `typealias` target (`Rope<_Chunk>` inside `BigString` -> `Rope<BigString~_Chunk>`) when
    /// the argument is not declared at top-level in this file, not a stdlib type, and not a
    /// generic parameter of `scope`.
    fn qualify_generic_args(&self, resolved: &str, scope: Option<&str>) -> String {
        let Some(owner) = scope else {
            return resolved.to_owned();
        };
        if stdlib::is_type(owner) {
            return resolved.to_owned();
        }
        let Some((base, rest)) = resolved.split_once('<') else {
            return resolved.to_owned();
        };
        let Some(inner) = rest.strip_suffix('>') else {
            return resolved.to_owned();
        };
        let trimmed = inner.trim();
        if trimmed.starts_with('_')
            && !trimmed.contains([',', '<', '>', '.', '~', ' '])
            && starts_uppercase(trimmed)
            && !self.declared.contains(trimmed)
            && !stdlib::is_type(trimmed)
        {
            return format!("{base}<{}>", nested_key(Some(owner), trimmed));
        }
        resolved.to_owned()
    }

    /// Expands a same-file `typealias` key whose underlying target is a Swift standard library
    /// type (`_Bitmap~Value` -> `UInt32`, `MyArray~Index` -> `Int`) so stdlib protocol extensions
    /// (`FixedWidthInteger`, `Strideable`, ...) resolve on it.
    fn expand_stdlib_alias(&self, initial: &str) -> Option<String> {
        let expanded = self.expand_alias_head(initial);
        (expanded != initial && stdlib::is_type(&expanded)).then_some(expanded)
    }

    /// Rewrites every type reference of `file` to nested keys.
    pub(crate) fn apply(&self, file: &mut hir::File) {
        for decl in &mut file.types {
            let scope = if decl.kind == hir::TypeKind::Alias {
                decl.name
                    .rsplit_once(NESTED)
                    .map(|(outer, _)| outer.to_owned())
            } else {
                Some(decl.name.clone())
            };
            // The inheritance and generic clauses see the enclosing scopes, not the members.
            let header_scope = scope
                .as_deref()
                .and_then(|key| key.rsplit_once(NESTED).map(|(outer, _)| outer.to_owned()));
            let mut outer_candidates = Vec::new();
            for field in &mut decl.fields {
                let raw = mem::take(&mut field.type_name);
                let resolved = self.resolve(&raw, scope.as_deref());
                field.type_name = self.expand_stdlib_alias(&resolved).unwrap_or(resolved);
                let header = field
                    .name
                    .as_deref()
                    .is_none_or(|name| matches!(name, "<bound>" | "<inherits>"));
                let at = if header && decl.kind != hir::TypeKind::Alias {
                    header_scope.as_deref()
                } else {
                    scope.as_deref()
                };
                for candidate in self.outer_candidates(&raw, at) {
                    let mut extra = field.clone();
                    extra.type_name = candidate;
                    outer_candidates.push(extra);
                }
            }
            decl.fields.extend(outer_candidates);
            if let Some(target) = decl.alias_target.as_mut() {
                let resolved = self.resolve(target, scope.as_deref());
                *target = self.qualify_generic_args(&resolved, scope.as_deref());
            }
        }
        let owners: Vec<Option<String>> = file
            .callables
            .iter()
            .map(|callable| callable.owner_type.clone())
            .collect();
        for callable in &mut file.callables {
            let scope = callable.owner_type.as_deref();
            for param in &mut callable.params {
                let resolved = self.resolve_with_assoc(&param.type_name, scope);
                param.type_name = self
                    .expand_generic_alias(&resolved)
                    .or_else(|| self.expand_stdlib_alias(&resolved))
                    .unwrap_or(resolved);
            }
            for ret in &mut callable.return_types {
                let resolved = self.resolve_with_assoc(ret, scope);
                *ret = self
                    .expand_generic_alias(&resolved)
                    .or_else(|| self.expand_stdlib_alias(&resolved))
                    .unwrap_or(resolved);
            }
            if let Some(implements) = callable.implements.as_mut() {
                *implements = self.resolve(implements, None);
            }
        }
        let scope_of = |enclosing: Option<usize>| -> Option<&str> {
            owners.get(enclosing?).and_then(Option::as_deref)
        };
        for binding in &mut file.bindings {
            self.apply_binding(binding, scope_of(binding.enclosing_callable));
        }
        for call in &mut file.calls {
            let scope = scope_of(call.enclosing_callable);
            if let Some(qualifier) = call.qualifier.as_mut() {
                let resolved = self.resolve_with_assoc(qualifier, scope);
                *qualifier = self
                    .expand_generic_alias(&resolved)
                    .map_or(resolved, |expanded| strip_generics(&expanded));
            }
        }
        for trait_impl in &mut file.trait_impls {
            let owner_scope = trait_impl
                .owner
                .rsplit_once(NESTED)
                .map(|(outer, _)| outer.to_owned());
            trait_impl.owner = self.resolve(&trait_impl.owner, owner_scope.as_deref());
            trait_impl.supertype = self.resolve(&trait_impl.supertype, owner_scope.as_deref());
        }
    }

    /// Rewrites type references inside one local binding's source.
    fn apply_binding(&self, binding: &mut hir::Binding, scope: Option<&str>) {
        match &mut binding.source {
            BindingSource::ExplicitType { type_name: text } => {
                let resolved = self.resolve_with_assoc(text, scope);
                *text = self
                    .expand_generic_alias(&resolved)
                    .or_else(|| self.expand_stdlib_alias(&resolved))
                    .unwrap_or(resolved);
            }
            BindingSource::CallReturn {
                expr: text,
                return_index: _,
            }
            | BindingSource::FieldAccess { expr: text }
            | BindingSource::CollectionElem { collection: text }
            | BindingSource::CollectionKey { collection: text }
            | BindingSource::Alias { target: text }
            | BindingSource::FunctionValue { target: text }
            | BindingSource::LambdaParam {
                call: _,
                arg_index: _,
                param_index: _,
                declared: Some(text),
            } => {
                *text = self.resolve_with_assoc(text, scope);
            }
            BindingSource::LambdaParam {
                call: _,
                arg_index: _,
                param_index: _,
                declared: None,
            }
            | BindingSource::OrFallback {
                declared: _,
                fallback: _,
            }
            | BindingSource::Merged { targets: _ } => {}
        }
    }
}

/// Renders a stdlib/SDK module-qualified path (`Foundation.JSONEncoder`, `Swift.Array`).
///
/// Swift collection types (`Swift.Array`) keep `.` so core element-type extraction sees the
/// collection name; other module-qualified types use `~` so core name normalization never
/// strips the module prefix onto a workspace type of the same name.
fn resolve_stdlib_module_path(head: &str, rest: &[&str]) -> String {
    if rest.is_empty() {
        return head.to_owned();
    }
    if head == "Swift"
        && rest.first().is_some_and(|seg| {
            matches!(
                *seg,
                "Array" | "ArraySlice" | "ContiguousArray" | "Set" | "Dictionary" | "Optional"
            )
        })
    {
        return format!("{head}.{}", rest.join("."));
    }
    let mut key = head.to_owned();
    let mut consumed = 0_usize;
    for seg in rest {
        if !starts_uppercase(seg) {
            break;
        }
        key = nested_key(Some(&key), seg);
        consumed = consumed.saturating_add(1);
    }
    let tail = rest.get(consumed..).unwrap_or_default();
    if tail.is_empty() {
        key
    } else {
        format!("{key}.{}", tail.join("."))
    }
}

/// Splits the dotted identifier path at the start of `text` from the remainder.
fn split_path(text: &str) -> (Vec<&str>, &str) {
    let mut segments = Vec::new();
    let mut rest = text;
    loop {
        let end = rest
            .find(|ch: char| !is_ident_char(ch))
            .unwrap_or(rest.len());
        let (segment, after) = rest.split_at(end);
        segments.push(segment);
        rest = after;
        let continues = rest
            .strip_prefix('.')
            .is_some_and(|tail| tail.chars().next().is_some_and(is_ident_char));
        if !continues {
            return (segments, rest);
        }
        rest = rest.get(1..).unwrap_or_default();
    }
}

/// Splits a leading balanced `<...>` generic argument list from `text`, returning the inner
/// arguments (without `<` / `>`) and the remainder after `>`.
fn split_balanced_generics(text: &str) -> Option<(&str, &str)> {
    let rest = text.strip_prefix('<')?;
    let mut depth: u32 = 1;
    for (idx, ch) in rest.char_indices() {
        match ch {
            '<' => depth = depth.saturating_add(1),
            '>' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    let inner = rest.get(..idx)?;
                    let after = rest.get(idx.saturating_add(1)..)?;
                    return Some((inner, after));
                }
            }
            _ => {}
        }
    }
    None
}

/// Returns `true` if `raw` is a bare type key (`Outer~Inner`), not an expression or path.
fn is_key(raw: &str) -> bool {
    !raw.is_empty() && raw.chars().all(is_ident_char)
}

/// Returns `true` for characters of a Swift identifier or nested key.
const fn is_ident_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_' || ch == NESTED
}

#[cfg(test)]
mod tests {
    use super::Resolver;

    /// A resolver for a file declaring `Outer`, `Outer~Inner` and `Outer~Inner~Leaf`.
    fn resolver() -> Resolver {
        let mut res = Resolver::default();
        for key in ["Outer", "Outer~Inner", "Outer~Inner~Leaf"] {
            let _: bool = res.declared.insert(key.to_owned());
        }
        let _: bool = res.modules.insert("Lib".to_owned());
        res
    }

    #[test]
    fn aliases_that_name_themselves_end() {
        let mut res = resolver();
        for (key, target) in [("Body", "Body.Content"), ("A", "B.X"), ("B", "A.X")] {
            let _: bool = res.declared.insert(key.to_owned());
            drop(res.aliases.insert(key.to_owned(), target.to_owned()));
        }
        assert_eq!(res.resolve("Body.Element", None), "Body~Content~Element");
        assert!(res.resolve("A.Y", None).ends_with("~Y"));
    }

    #[test]
    fn simple_names_resolve_from_the_innermost_scope() {
        let res = resolver();
        assert_eq!(
            res.resolve("Inner", Some("Outer~Inner~Leaf")),
            "Outer~Inner"
        );
        assert_eq!(res.resolve("Leaf", Some("Outer~Inner")), "Outer~Inner~Leaf");
        assert_eq!(res.resolve("Leaf", Some("Outer")), "Leaf");
        assert_eq!(res.resolve("Inner", None), "Inner");
    }

    #[test]
    fn undeclared_names_get_nested_candidates_from_other_files() {
        let mut res = resolver();
        let _: bool = res.defined.insert("Outer~Inner".to_owned());
        assert_eq!(
            res.outer_candidates("Bitmap", Some("Outer~Inner")),
            vec!["Outer~Inner~Bitmap", "Outer~Bitmap"]
        );
        assert_eq!(
            res.outer_candidates("Chunk.Index<T>", Some("Outer")),
            vec!["Outer~Chunk~Index"]
        );
        // Collection associated types stop at a scope not defined here in one piece.
        assert_eq!(
            res.outer_candidates("Index", Some("Outer~Inner~Leaf")),
            vec!["Outer~Inner~Leaf~Index"]
        );
        for declared in ["Inner", "Lib", "Int", "Foo.bar", "func()"] {
            assert_eq!(
                res.outer_candidates(declared, Some("Outer~Inner")),
                Vec::<String>::new()
            );
        }
        assert_eq!(res.outer_candidates("Bitmap", None), Vec::<String>::new());
    }

    #[test]
    fn dotted_paths_become_nested_keys() {
        let res = resolver();
        assert_eq!(res.resolve("Outer.Inner", None), "Outer~Inner");
        assert_eq!(res.resolve("Other.Thing.init", None), "Other~Thing.init");
        assert_eq!(
            res.resolve("Array<Outer.Inner>", None),
            "Array<Outer~Inner>"
        );
        assert_eq!(
            res.resolve("Dictionary<Inner, Leaf>", Some("Outer~Inner")),
            "Dictionary<Outer~Inner, Outer~Inner~Leaf>"
        );
    }

    #[test]
    fn expressions_modules_and_stdlib_paths_are_kept() {
        let res = resolver();
        assert_eq!(
            res.resolve("self.store.get()", Some("Outer")),
            "self.store.get()"
        );
        assert_eq!(res.resolve("Lib.Inner", Some("Outer")), "Inner");
        assert_eq!(res.resolve("Lib.Outer.Inner", None), "Outer~Inner");
        assert_eq!(res.resolve("String.Index", None), "String~Index");
        assert_eq!(
            res.resolve("Foundation.JSONEncoder", None),
            "Foundation~JSONEncoder"
        );
        assert_eq!(
            res.resolve("Dispatch.DispatchQueue.main", None),
            "Dispatch~DispatchQueue.main"
        );
        assert_eq!(
            res.resolve("Swift.Array<Inner>", Some("Outer")),
            "Swift.Array<Outer~Inner>"
        );
        assert_eq!(res.resolve("Swift.Error", None), "Swift~Error");
        assert_eq!(
            res.resolve("Inner.make().value", Some("Outer")),
            "Outer~Inner.make().value"
        );
        assert_eq!(res.resolve("func()", None), "func()");
    }

    #[test]
    fn same_file_aliases_expand_in_dotted_paths() {
        let mut res = resolver();
        let _: bool = res.declared.insert("_HTable".to_owned());
        let _: bool = res.declared.insert("_HTable~Bucket".to_owned());
        let _: bool = res.declared.insert("_HTable~Bucket~Word".to_owned());
        drop(
            res.aliases
                .insert("_HTable~Bucket~Word".to_owned(), "_HTable.Word".to_owned()),
        );
        assert_eq!(
            res.resolve("Word.wordShift", Some("_HTable~Bucket")),
            "_HTable~Word.wordShift"
        );
    }
}
