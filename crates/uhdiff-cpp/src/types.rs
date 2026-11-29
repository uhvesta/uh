//! Helpers for normalizing C/C++ type and scope strings.

/// Standard library wrapper templates (`std::unique_ptr<T>`) whose first type argument is
/// unwrapped only when qualified with `std::`, so user-defined `unique_ptr` classes preserve
/// their own methods (`.reset()`, `.get()`).
const STD_TRANSPARENT_WRAPPERS: &[&str] = &["unique_ptr"];

/// Wrapper templates whose first type argument is always the effective receiver type.
const NON_STD_TRANSPARENT_WRAPPERS: &[&str] = &[
    "shared_ptr",
    "weak_ptr",
    "optional",
    "reference_wrapper",
    "scoped_refptr",
    "not_null",
];

/// Single-element standard container templates whose trailing template arguments are allocators,
/// comparators, bounds, or safety flags (`vector<T, Alloc>` -> `vector<T>`, `array<T, N>` ->
/// `array<T>`) so the core's element-type extractor sees a 1-arg container instead of a K/V map.
const SINGLE_ELEM_CONTAINERS: &[&str] = &[
    "array",
    "deque",
    "forward_list",
    "list",
    "multiset",
    "set",
    "unordered_multiset",
    "unordered_set",
    "vector",
];

/// Two-element standard associative map templates whose trailing template arguments are
/// comparators, hashers, or allocators (`unordered_map<K, V, Hash, Eq, Alloc>` ->
/// `unordered_map<K, V>`).
const TWO_ELEM_MAP_CONTAINERS: &[&str] =
    &["map", "multimap", "unordered_map", "unordered_multimap"];

/// Standard container/smart-pointer template names whose `::reference` / `::value_type` /
/// `::pointer` member typedefs name their first template argument.
const ELEMENT_TYPEDEF_CONTAINERS: &[&str] = &[
    "array",
    "deque",
    "forward_list",
    "list",
    "multiset",
    "optional",
    "set",
    "shared_ptr",
    "span",
    "unique_ptr",
    "unordered_set",
    "vector",
    "weak_ptr",
];

/// ISO C++ `<type_traits>` single-type identity transformations (`std::add_lvalue_reference<T>::type`,
/// `std::remove_cv_t<T>`, etc.) whose result type is `T`.
const STD_IDENTITY_TRAITS: &[&str] = &[
    "add_const",
    "add_cv",
    "add_lvalue_reference",
    "add_pointer",
    "add_rvalue_reference",
    "add_volatile",
    "decay",
    "remove_const",
    "remove_cv",
    "remove_cvref",
    "remove_pointer",
    "remove_reference",
    "remove_volatile",
];

/// Leading specifier keywords that do not change the named type.
const TYPE_PREFIXES: &[&str] = &[
    "const ",
    "volatile ",
    "typename ",
    "struct ",
    "class ",
    "enum ",
    "union ",
    "mutable ",
    "static ",
    "constexpr ",
    "inline ",
    "extern ",
    "thread_local ",
    "explicit ",
    "virtual ",
];

/// Splits a string on commas that are not nested inside `<>`, `()`, `[]` or `{}`.
pub(crate) fn split_top_level(raw: &str) -> Vec<String> {
    let mut parts = Vec::new();
    let mut depth: i32 = 0;
    let mut current = String::new();
    for ch in raw.chars() {
        match ch {
            '<' | '(' | '[' | '{' => depth = depth.saturating_add(1),
            '>' | ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0_i32 => {
                parts.push(current.trim().to_owned());
                current.clear();
                continue;
            }
            _ => {}
        }
        current.push(ch);
    }
    if !current.trim().is_empty() {
        parts.push(current.trim().to_owned());
    }
    parts
}

/// Splits `a::b<T>::c` on top-level `::` into (`["a", "b<T>"]`, `"c"`).
pub(crate) fn split_scope(raw: &str) -> (Vec<String>, String) {
    let mut segments = Vec::new();
    let mut depth: i32 = 0;
    let mut current = String::new();
    let mut chars = raw.trim().chars().peekable();
    while let Some(ch) = chars.next() {
        match ch {
            '<' | '(' => depth = depth.saturating_add(1),
            '>' | ')' => depth = depth.saturating_sub(1),
            ':' if depth == 0_i32 && chars.peek() == Some(&':') => {
                let _: Option<char> = chars.next();
                segments.push(current.trim().to_owned());
                current.clear();
                continue;
            }
            _ => {}
        }
        current.push(ch);
    }
    let base = current.trim().to_owned();
    segments.retain(|seg| !seg.is_empty());
    (segments, base)
}

/// Removes a trailing template argument list (`foo<T>` -> `foo`); keeps operator names
/// (preserving a single space for keyword operators like `operator new` / `operator delete`).
pub(crate) fn strip_template_args(raw: &str) -> String {
    let trimmed = raw.trim();
    if let Some(rest) = trimmed.strip_prefix("operator") {
        let op = rest.trim();
        if op.starts_with("new") || op.starts_with("delete") || op.starts_with("co_await") {
            let compact_op: String = op.chars().filter(|ch| !ch.is_whitespace()).collect();
            return format!("operator {compact_op}");
        }
        return trimmed.chars().filter(|ch| !ch.is_whitespace()).collect();
    }
    if trimmed.starts_with('~') {
        return trimmed.chars().filter(|ch| !ch.is_whitespace()).collect();
    }
    trimmed
        .split('<')
        .next()
        .unwrap_or(trimmed)
        .trim()
        .to_owned()
}

/// Normalizes a C/C++ type expression for the core (`const std::shared_ptr<logger> &`
/// -> `logger`, `typename T::value_type` -> `T::value_type`).
pub(crate) fn clean_type(raw: &str) -> String {
    let collapsed = raw.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut ty: &str = &collapsed;
    loop {
        let before = ty.len();
        for prefix in TYPE_PREFIXES {
            if let Some(rest) = ty.strip_prefix(prefix) {
                ty = rest;
            }
        }
        if let Some(rest) = ty.strip_prefix("::") {
            ty = rest;
        }
        let stripped = ty
            .trim_end_matches(['&', '*', ' '])
            .trim_end_matches("...")
            .trim_end_matches(['&', '*', ' ']);
        let no_const = stripped.strip_suffix(" const").unwrap_or(stripped);
        ty = no_const
            .strip_suffix(" volatile")
            .unwrap_or(no_const)
            .trim();
        if ty.len() == before {
            break;
        }
    }
    let (scope, base) = split_scope(ty);
    // Unwrap `std::<identity_trait><T>::type` -> `T`.
    if base == "type"
        && scope.len() >= 2
        && scope.get(scope.len().saturating_sub(2)).map(String::as_str) == Some("std")
        && let Some(trait_seg) = scope.last()
        && STD_IDENTITY_TRAITS.contains(&strip_template_args(trait_seg).as_str())
        && let Some(first) = first_template_arg(trait_seg)
    {
        return clean_type(&first);
    }
    // Unwrap `Container<T, ...>::reference` / `::value_type` / `::pointer` -> `T`.
    if matches!(
        base.as_str(),
        "reference" | "const_reference" | "value_type" | "pointer" | "const_pointer"
    ) && let Some(container_seg) = scope.last()
        && ELEMENT_TYPEDEF_CONTAINERS.contains(&strip_template_args(container_seg).as_str())
        && let Some(first) = first_template_arg(container_seg)
    {
        return clean_type(&first);
    }
    let base_name = strip_template_args(&base);
    let is_std_qualified = scope.last().map(String::as_str) == Some("std");
    // Unwrap `std::<identity_trait>_t<T>` -> `T`.
    if is_std_qualified
        && let Some(trait_stem) = base_name.strip_suffix("_t")
        && STD_IDENTITY_TRAITS.contains(&trait_stem)
        && let Some(first) = first_template_arg(&base)
    {
        return clean_type(&first);
    }
    let is_transparent = (is_std_qualified
        && STD_TRANSPARENT_WRAPPERS.contains(&base_name.as_str()))
        || NON_STD_TRANSPARENT_WRAPPERS.contains(&base_name.as_str());
    if is_transparent && let Some(first) = first_template_arg(&base) {
        return clean_type(&first);
    }
    if !base_name.is_empty()
        && base.ends_with('>')
        && let Some(open) = base.find('<')
        && let Some(inner) = base
            .get(open.saturating_add(1)..)
            .and_then(|rest| rest.strip_suffix('>'))
    {
        let raw_args = split_top_level(inner);
        let prefix = if scope.is_empty() {
            String::new()
        } else {
            format!("{}::", scope.join("::"))
        };
        if SINGLE_ELEM_CONTAINERS.contains(&base_name.as_str())
            && raw_args.len() > 1
            && let Some(first) = raw_args.first()
        {
            return format!("{prefix}{base_name}<{}>", clean_type(first));
        }
        if TWO_ELEM_MAP_CONTAINERS.contains(&base_name.as_str())
            && raw_args.len() > 2
            && let (Some(key), Some(val)) = (raw_args.first(), raw_args.get(1))
        {
            return format!(
                "{prefix}{base_name}<{}, {}>",
                clean_type(key),
                clean_type(val)
            );
        }
        let cleaned_args: Vec<String> = raw_args.iter().map(|arg| clean_type(arg)).collect();
        if cleaned_args != raw_args {
            return format!("{prefix}{base_name}<{}>", cleaned_args.join(", "));
        }
    }
    ty.to_owned()
}

/// Extracts the first top-level template argument from `Foo<A, B>` (`Some("A")`).
fn first_template_arg(segment: &str) -> Option<String> {
    let open = segment.find('<')?;
    let inner = segment
        .get(open.saturating_add(1)..)
        .map(|rest| rest.strip_suffix('>').unwrap_or(rest))?;
    split_top_level(inner).into_iter().next()
}

#[cfg(test)]
mod tests {
    use super::{clean_type, split_scope, strip_template_args};

    #[test]
    fn cleans_types_and_scopes() {
        assert_eq!(clean_type("const std::shared_ptr<logger> &"), "logger");
        assert_eq!(clean_type("std::unique_ptr<sinks::sink>"), "sinks::sink");
        assert_eq!(clean_type("const char *"), "char");
        assert_eq!(clean_type("std::vector<sink_ptr>"), "std::vector<sink_ptr>");
        assert_eq!(
            clean_type("std::unordered_map<std::string, std::shared_ptr<OptionDetails>>"),
            "std::unordered_map<std::string, OptionDetails>"
        );
        assert_eq!(
            clean_type("std::unordered_map<char, std::unique_ptr<custom_flag_formatter>>"),
            "std::unordered_map<char, custom_flag_formatter>"
        );
        assert_eq!(clean_type("typename T::value_type"), "T::value_type");
        let (scope, base) = split_scope("sample::foo<a::b>::bar");
        assert_eq!(scope, vec!["sample".to_owned(), "foo<a::b>".to_owned()]);
        assert_eq!(base, "bar");
        assert_eq!(strip_template_args("foo<T>"), "foo");
        assert_eq!(strip_template_args("operator<<"), "operator<<");
    }
}
