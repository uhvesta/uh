//! Canonicalization of Swift type syntax into the type strings `uhdiff-core` understands.
//!
//! The core normalizes type strings by stripping pointer sigils, generic arguments and
//! module qualifiers (`"Foo.Bar<Baz>"` becomes `"Bar"`). Swift sugar such as `[T]`, `T?`
//! or `some P` would confuse that normalization, so it is rewritten here first.

#![expect(
    clippy::return_and_then,
    reason = "`and_then` chains in match arms read better than early returns"
)]

use crate::ast::{
    AstNode, fields, find_last_named_child, find_named_child, for_each_named_child, kinds,
    two_fields,
};

/// Rewrites a Swift type node into a canonical type string.
///
/// `self_type` substitutes `Self` (the enclosing type, if known). Returns `None` for types
/// with no single nominal meaning (multi-element tuples).
pub(crate) fn canonical(node: AstNode<'_>, src: &str, self_type: Option<&str>) -> Option<String> {
    let ks = kinds();
    let fs = fields();
    let nk = node.kind_id();
    if nk == ks.user_type {
        Some(canonical_user_type(node, src, self_type))
    } else if nk == ks.optional_type
        || nk == ks.opaque_type
        || nk == ks.existential_type
        || nk == ks.type_annotation
    {
        let (wrapped, name) = two_fields(node, fs.wrapped, fs.name);
        wrapped
            .or(name)
            .or_else(|| find_named_child(node, |child| ks.is_type_kind(child.kind_id())))
            .and_then(|inner| canonical(inner, src, self_type))
    } else if nk == ks.array_type {
        let (elem_field, name_field) = two_fields(node, fs.element, fs.name);
        let elem = elem_field
            .or(name_field)
            .and_then(|inner| canonical(inner, src, self_type))?;
        Some(format!("Array<{elem}>"))
    } else if nk == ks.dictionary_type {
        let mut parts = Vec::new();
        for_each_named_child(node, |child| {
            if ks.is_type_kind(child.kind_id())
                && let Some(ty) = canonical(child, src, self_type)
            {
                parts.push(ty);
            }
        });
        Some(format!("Dictionary<{}>", parts.join(", ")))
    } else if nk == ks.function_type {
        Some(canonical_function_type(node, src, self_type))
    } else if nk == ks.tuple_type {
        let mut items = Vec::new();
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.tuple_type_item {
                items.push(child);
            }
        });
        match items.as_slice() {
            [single] => find_last_named_child(*single, |child| ks.is_type_kind(child.kind_id()))
                .and_then(|inner| canonical(inner, src, self_type)),
            [] => Some("Void".to_owned()),
            _ => None,
        }
    } else if nk == ks.metatype || nk == ks.protocol_composition_type {
        find_named_child(node, |child| ks.is_type_kind(child.kind_id()))
            .and_then(|inner| canonical(inner, src, self_type))
    } else {
        let raw = node.text(src).trim().trim_end_matches(['?', '!']).trim();
        (!raw.is_empty()).then(|| raw.to_owned())
    }
}

/// Renders a `user_type` (`Foo.Bar<Baz>`) with canonical generic arguments.
fn canonical_user_type(node: AstNode<'_>, src: &str, self_type: Option<&str>) -> String {
    let ks = kinds();
    let mut out = String::new();
    for_each_named_child(node, |child| {
        let ck = child.kind_id();
        if ck == ks.type_identifier {
            let seg = child.text(src);
            if !out.is_empty() && matches!(seg, "Type" | "Protocol") {
                return;
            }
            if !out.is_empty() {
                out.push('.');
            }
            match (seg, self_type) {
                ("Self", Some(owner)) => out.push_str(owner),
                _ => out.push_str(seg),
            }
        } else if ck == ks.type_arguments {
            let mut args = Vec::new();
            for_each_named_child(child, |arg| {
                if ks.is_type_kind(arg.kind_id())
                    && let Some(ty) = canonical(arg, src, self_type)
                {
                    args.push(ty);
                }
            });
            if !args.is_empty() {
                // `Optional<T>` and `Swift.Optional<T>` are identical to `T?` in Swift:
                // unwrap them to `T` just like `optional_type` so method calls on optional
                // bindings/chains resolve to `T` instead of `ext::Optional`.
                if matches!(out.as_str(), "Optional" | "Swift.Optional")
                    && let [inner] = args.as_slice()
                {
                    out.clear();
                    out.push_str(inner);
                    return;
                }
                out.push('<');
                out.push_str(&args.join(", "));
                out.push('>');
            }
        } else {
            // Other child.
        }
    });
    out
}

/// Renders a `function_type` (`(inout Value, Int) throws -> Bool`) as `"func(Value, Int)"`,
/// preserving parameter types for [`uhdiff_hir::language::Adapter::library_lambda_param`].
fn canonical_function_type(node: AstNode<'_>, src: &str, self_type: Option<&str>) -> String {
    let ks = kinds();
    let Some(params_node) = node.child_by_field_id(fields().params) else {
        return "func()".to_owned();
    };
    let pk = params_node.kind_id();
    let param_types: Vec<String> = if pk == ks.tuple_type {
        let mut out = Vec::new();
        for_each_named_child(params_node, |child| {
            if child.kind_id() == ks.tuple_type_item {
                let ty = find_last_named_child(child, |part| ks.is_type_kind(part.kind_id()))
                    .and_then(|inner| canonical(inner, src, self_type))
                    .unwrap_or_else(|| "_".to_owned());
                out.push(ty);
            }
        });
        out
    } else if ks.is_type_kind(pk) {
        vec![canonical(params_node, src, self_type).unwrap_or_else(|| "_".to_owned())]
    } else {
        Vec::new()
    };
    format!("func({})", param_types.join(", "))
}

/// Extracts the canonical return type of a `function_type` node (`(Input) -> Output` yields
/// `Some("Output")`), unwrapping optional/annotated wrappers around the function type.
pub(crate) fn function_return_type(
    node: AstNode<'_>,
    src: &str,
    self_type: Option<&str>,
) -> Option<String> {
    let ks = kinds();
    let fs = fields();
    let nk = node.kind_id();
    if nk == ks.function_type {
        let (ret_opt, params_opt) = two_fields(node, fs.return_type, fs.params);
        let ret = ret_opt.or_else(|| {
            let params_id = params_opt.map(AstNode::id);
            find_last_named_child(node, |child| {
                ks.is_type_kind(child.kind_id()) && Some(child.id()) != params_id
            })
        })?;
        canonical(ret, src, self_type).filter(|ty| ty != "Void")
    } else if nk == ks.optional_type || nk == ks.type_annotation {
        let (wrapped, name) = two_fields(node, fs.wrapped, fs.name);
        wrapped
            .or(name)
            .or_else(|| find_named_child(node, |child| ks.is_type_kind(child.kind_id())))
            .and_then(|inner| function_return_type(inner, src, self_type))
    } else if nk == ks.tuple_type {
        let mut items = Vec::new();
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.tuple_type_item {
                items.push(child);
            }
        });
        match items.as_slice() {
            [single] => find_last_named_child(*single, |child| ks.is_type_kind(child.kind_id()))
                .and_then(|inner| function_return_type(inner, src, self_type)),
            _ => None,
        }
    } else {
        None
    }
}

/// Collects the dotted paths (`Outer.Inner`, generic arguments dropped) of every nominal
/// type referenced by `node`, including generic arguments, collection elements, optionals,
/// tuple members and function parameter, return and thrown types. A leading `Self` becomes
/// `self_type`; attributes (`@Sendable`) are skipped.
pub(crate) fn referenced(
    node: AstNode<'_>,
    src: &str,
    self_type: Option<&str>,
    out: &mut Vec<String>,
) {
    let ks = kinds();
    let nk = node.kind_id();
    if nk == ks.user_type {
        let mut path = String::new();
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.type_identifier {
                if !path.is_empty() {
                    path.push('.');
                }
                match (child.text(src), self_type) {
                    ("Self", Some(owner)) if path.is_empty() => path.push_str(owner),
                    (name, _) => path.push_str(name),
                }
            }
        });
        if !path.is_empty() && !out.contains(&path) {
            out.push(path);
        }
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.type_arguments {
                for_each_named_child(child, |arg| referenced(arg, src, self_type, out));
            }
        });
    } else if nk == ks.type_modifiers || nk == ks.attribute {
        // Attributes and type modifiers are skipped.
    } else {
        for_each_named_child(node, |child| referenced(child, src, self_type, out));
    }
}

/// Returns the element type of a canonical collection or pointer type (`Array<T>`, `Set<T>`,
/// `UnsafeBufferPointer<T>`, `Span<T>`, ...).
pub(crate) fn element_type(canonical_ty: &str) -> Option<String> {
    let (base, rest) = canonical_ty.split_once('<')?;
    let inner = rest.strip_suffix('>')?;
    match base.trim().trim_start_matches("Swift.") {
        "Array"
        | "Set"
        | "ArraySlice"
        | "ContiguousArray"
        | "Optional"
        | "DictionaryValues"
        | "DictionaryKeys"
        | "UnsafeBufferPointer"
        | "UnsafeMutableBufferPointer"
        | "UnsafePointer"
        | "UnsafeMutablePointer"
        | "Span"
        | "MutableSpan" => {
            let first = first_generic_arg(inner)?;
            Some(first.to_owned())
        }
        _ => None,
    }
}

/// Returns the sole generic argument of a parameterized type (`Rope<BigString~_Chunk>.Builder`
/// -> `Some("BigString~_Chunk")`), returning `None` if there are zero or multiple top-level args.
pub(crate) fn single_generic_arg(canonical_ty: &str) -> Option<String> {
    let (_, after_open) = canonical_ty.split_once('<')?;
    let mut depth: u32 = 1;
    let mut close_idx = None;
    for (idx, ch) in after_open.char_indices() {
        match ch {
            '<' => depth = depth.saturating_add(1),
            '>' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    close_idx = Some(idx);
                    break;
                }
            }
            ',' if depth == 1 => return None,
            _ => {}
        }
    }
    let inner = after_open.get(..close_idx?)?.trim();
    (!inner.is_empty()).then(|| inner.to_owned())
}

/// Returns the first top-level comma-separated generic argument of `args`.
fn first_generic_arg(args: &str) -> Option<&str> {
    let mut depth: u32 = 0;
    for (idx, ch) in args.char_indices() {
        match ch {
            '<' => depth = depth.saturating_add(1),
            '>' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => return args.get(..idx).map(str::trim),
            _ => {}
        }
    }
    let trimmed = args.trim();
    (!trimmed.is_empty()).then_some(trimmed)
}

/// Returns the last `.`-separated segment of a type path without generic arguments.
pub(crate) fn simple_name(raw: &str) -> &str {
    let without_generics = raw.split('<').next().unwrap_or(raw).trim();
    without_generics
        .rsplit('.')
        .next()
        .unwrap_or(without_generics)
        .trim()
        .trim_end_matches(['?', '!'])
}

/// Returns a type path (`Outer.Inner`) without generic arguments or optional markers.
pub(crate) fn type_path(raw: &str) -> &str {
    raw.split('<')
        .next()
        .unwrap_or(raw)
        .trim()
        .trim_end_matches(['?', '!'])
}

/// Strips balanced generic argument lists (`<...>`) from a canonical type path while keeping
/// trailing nested segments (`"Rope<BigString._Chunk>.Builder"` becomes `"Rope.Builder"`).
pub(crate) fn strip_generics(raw: &str) -> String {
    let trimmed = raw.trim().trim_end_matches(['?', '!']).trim();
    if !trimmed.contains('<') {
        return trimmed.to_owned();
    }
    let mut out = String::with_capacity(trimmed.len());
    let mut depth: u32 = 0;
    for ch in trimmed.chars() {
        match ch {
            '<' => depth = depth.saturating_add(1),
            '>' => depth = depth.saturating_sub(1),
            _ if depth == 0 => out.push(ch),
            _ => {}
        }
    }
    out.trim().trim_end_matches(['?', '!']).trim().to_owned()
}

/// Returns `true` if `node` denotes an optional Swift type (`T?`, `T!`, `Optional<T>`,
/// `Swift.Optional<T>`), unwrapping `type_annotation` and single-item parenthesized wrappers.
pub(crate) fn is_optional_type(node: AstNode<'_>, src: &str) -> bool {
    let ks = kinds();
    let fs = fields();
    let nk = node.kind_id();
    if nk == ks.optional_type {
        true
    } else if nk == ks.type_annotation {
        let (wrapped, name) = two_fields(node, fs.wrapped, fs.name);
        wrapped
            .or(name)
            .or_else(|| find_named_child(node, |child| ks.is_type_kind(child.kind_id())))
            .is_some_and(|inner| is_optional_type(inner, src))
    } else if nk == ks.tuple_type {
        let mut items = Vec::new();
        for_each_named_child(node, |child| {
            if child.kind_id() == ks.tuple_type_item {
                items.push(child);
            }
        });
        match items.as_slice() {
            [single] => find_last_named_child(*single, |child| ks.is_type_kind(child.kind_id()))
                .is_some_and(|inner| is_optional_type(inner, src)),
            _ => false,
        }
    } else if nk == ks.user_type {
        let raw = node.text(src).trim();
        let base = type_path(raw);
        matches!(base, "Optional" | "Swift.Optional")
    } else {
        false
    }
}

/// Extracts the element types of a multi-element `tuple_type` (`(Foo, Bar)` ->
/// `Some(vec![Some("Foo"), Some("Bar")])`), returning `None` for non-tuples or 0/1-element tuples.
pub(crate) fn tuple_element_types(
    node: AstNode<'_>,
    src: &str,
    self_type: Option<&str>,
) -> Option<Vec<Option<String>>> {
    let ks = kinds();
    let tuple = unwrap_tuple_type(node)?;
    let mut items = Vec::new();
    for_each_named_child(tuple, |child| {
        if child.kind_id() == ks.tuple_type_item {
            items.push(child);
        }
    });
    if items.len() < 2 {
        return None;
    }
    Some(
        items
            .into_iter()
            .map(|item| {
                find_last_named_child(item, |child| ks.is_type_kind(child.kind_id()))
                    .and_then(|inner| canonical(inner, src, self_type))
            })
            .collect(),
    )
}

/// Extracts `(label, canonical_type)` pairs for every labeled element of a multi-element
/// `tuple_type` (unwrapping `optional_type` / `type_annotation` wrappers, e.g.
/// `(copied: Bool, node: Node)?`). Returns `None` if no element is labeled.
pub(crate) fn named_tuple_fields(
    node: AstNode<'_>,
    src: &str,
    self_type: Option<&str>,
) -> Option<Vec<(String, String)>> {
    let ks = kinds();
    let fs = fields();
    let tuple = unwrap_tuple_type(node)?;
    let mut items = Vec::new();
    for_each_named_child(tuple, |child| {
        if child.kind_id() == ks.tuple_type_item {
            items.push(child);
        }
    });
    if items.len() < 2 {
        return None;
    }
    let fields: Vec<(String, String)> = items
        .into_iter()
        .filter_map(|item| {
            let label = item
                .child_by_field_id(fs.name)
                .or_else(|| find_named_child(item, |child| child.kind_id() == ks.simple_identifier))
                .map(|ident| ident.text(src).trim_matches('`').to_owned())
                .filter(|name| !name.is_empty() && name != "_")?;
            let ty = find_last_named_child(item, |child| ks.is_type_kind(child.kind_id()))
                .and_then(|inner| canonical(inner, src, self_type))?;
            Some((label, ty))
        })
        .collect();
    (!fields.is_empty()).then_some(fields)
}

/// Unwraps `optional_type` / `type_annotation` wrappers around a `tuple_type` node.
fn unwrap_tuple_type(node: AstNode<'_>) -> Option<AstNode<'_>> {
    let ks = kinds();
    let fs = fields();
    let nk = node.kind_id();
    if nk == ks.tuple_type {
        Some(node)
    } else if nk == ks.optional_type || nk == ks.type_annotation {
        let (wrapped, name) = two_fields(node, fs.wrapped, fs.name);
        wrapped
            .or(name)
            .or_else(|| find_named_child(node, |child| ks.is_type_kind(child.kind_id())))
            .and_then(unwrap_tuple_type)
    } else {
        None
    }
}

/// Returns `true` if `name` starts with an ASCII uppercase letter (Swift type naming),
/// after any leading underscores (`_Lock`).
pub(crate) fn starts_uppercase(name: &str) -> bool {
    name.trim_start_matches('_')
        .chars()
        .next()
        .is_some_and(|ch| ch.is_ascii_uppercase())
}

#[cfg(test)]
mod tests {
    use super::{element_type, simple_name};

    #[test]
    fn element_type_unwraps_arrays_and_sets() {
        assert_eq!(element_type("Array<Item>").as_deref(), Some("Item"));
        assert_eq!(
            element_type("Set<Dictionary<A, B>>").as_deref(),
            Some("Dictionary<A, B>")
        );
        assert_eq!(element_type("Dictionary<String, Item>"), None);
        assert_eq!(element_type("Item"), None);
    }

    #[test]
    fn simple_name_strips_modules_and_generics() {
        assert_eq!(simple_name("CliParser.Foo<Int>"), "Foo");
        assert_eq!(simple_name("Bar?"), "Bar");
    }
}
