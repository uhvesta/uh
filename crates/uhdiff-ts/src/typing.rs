//! TypeScript type-text reading for the core's inference hooks: type arguments a call infers
//! for a generic workspace function ([`infer`], for
//! [`uhdiff_hir::language::Adapter::infer_type_arguments`]), the parameter types of a function
//! type written `(x: T) => R` ([`function_type_param`], for a lambda passed where one is
//! expected), and what the platform hands the callbacks of its everyday APIs
//! ([`library_callback_param`]).

use uhdiff_hir::hir::LAMBDA_ARG;
use uhdiff_hir::language::LAMBDA_RESULT;

/// The name a type parameter is declared under (`T` of `T: Base`).
fn param_name(param: &str) -> &str {
    param.split([':', ' ']).next().map_or(param, str::trim)
}

/// Splits `text` at top-level occurrences of `sep` (outside `<>`, `()`, `[]`, `{}`).
fn split_top(text: &str, sep: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut depth = 0_i32;
    let mut start = 0_usize;
    let mut prev = '\0';
    for (at, ch) in text.char_indices() {
        match ch {
            '<' | '(' | '[' | '{' => depth = depth.saturating_add(1),
            // `=>` is no closing bracket.
            '>' if prev != '=' => depth = depth.saturating_sub(1),
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            _ if ch == sep && depth == 0_i32 => {
                parts.push(text.get(start..at).unwrap_or("").trim());
                start = at.saturating_add(ch.len_utf8());
            }
            _ => {}
        }
        prev = ch;
    }
    parts.push(text.get(start..).unwrap_or("").trim());
    parts
}

/// `(head, args)` of `Name<A, B>`, or `None` for a text that is not one generic application.
fn generic_parts(raw: &str) -> Option<(&str, Vec<&str>)> {
    let text = raw.trim();
    let open = text.find('<')?;
    let inner = text.strip_suffix('>')?.get(open.saturating_add(1)..)?;
    let head = text.get(..open)?.trim();
    (!head.is_empty() && !head.contains(['(', ' ', '|'])).then(|| (head, split_top(inner, ',')))
}

/// The element type of an array type text (`T[]`, `readonly T[]`, `Array<T>`,
/// `ReadonlyArray<T>`), or `None`.
fn array_element(raw: &str) -> Option<&str> {
    let trimmed = raw.trim();
    let text = trimmed.strip_prefix("readonly ").unwrap_or(trimmed).trim();
    if let Some(written) = text.strip_suffix("[]") {
        let elem = written.trim();
        return Some(
            elem.strip_prefix('(')
                .and_then(|inner| inner.strip_suffix(')'))
                .unwrap_or(elem),
        );
    }
    match generic_parts(text)? {
        ("Array" | "ReadonlyArray", args) => match args.as_slice() {
            [elem] => Some(elem),
            _ => None,
        },
        _ => None,
    }
}

/// The parameter type texts and the result text of a function type `(a: A, b?: B) => R`.
fn function_type(raw: &str) -> Option<(Vec<&str>, &str)> {
    let trimmed = raw.trim();
    // `((x: T) => R)`, parenthesised whole.
    let unwrapped = if trimmed.starts_with("((") {
        trimmed
            .strip_prefix('(')
            .and_then(|inner| inner.strip_suffix(')'))
            .map_or(trimmed, str::trim)
    } else {
        trimmed
    };
    // The extractor writes a function type as `func(x: T) R`.
    let lowered = unwrapped.strip_prefix("func");
    let text = lowered.unwrap_or(unwrapped);
    if !text.starts_with('(') {
        return None;
    }
    let params_end = {
        let mut depth = 0_i32;
        let mut end = None;
        let mut prev = '\0';
        for (at, ch) in text.char_indices() {
            match ch {
                '(' | '<' | '[' | '{' => depth = depth.saturating_add(1),
                ')' | ']' | '}' => {
                    depth = depth.saturating_sub(1);
                    if depth == 0_i32 && ch == ')' {
                        end = Some(at);
                        break;
                    }
                }
                '>' if prev != '=' => depth = depth.saturating_sub(1),
                _ => {}
            }
            prev = ch;
        }
        end?
    };
    let written = text.strip_prefix('(')?.get(..params_end.checked_sub(1)?)?;
    let after = text.get(params_end.saturating_add(1)..)?.trim();
    let result = if lowered.is_some() {
        after
    } else {
        after.strip_prefix("=>")?
    };
    let params = if written.trim().is_empty() {
        Vec::new()
    } else {
        split_top(written, ',')
            .into_iter()
            .map(|param| {
                // A rest parameter's type is its elements' array.
                if param.starts_with("...") {
                    return "";
                }
                param.split_once(':').map_or("", |(_, ty)| ty.trim())
            })
            .collect()
    };
    Some((params, result.trim()))
}

/// The declared type of parameter `param_index` of the function type `text`
/// (`(x: Pet, i: number) => void` gives `Pet` for 0): `None` when the text is no function type
/// or the parameter is untyped, a rest parameter or `any` / `unknown`.
pub(crate) fn function_type_param(text: &str, param_index: u32) -> Option<String> {
    let (params, _) = function_type(text)?;
    let ty = params.get(usize::try_from(param_index).ok()?)?.trim();
    (!ty.is_empty() && !matches!(ty, "any" | "unknown" | "never") && !ty.ends_with("[]>"))
        .then(|| ty.to_owned())
}

/// Binds the type parameters `params` that the declared type `declared` mentions to the parts
/// of the argument type `arg` they stand for, into `out` (one slot per parameter). Returns
/// `false` on a conflict: two arguments fixing one parameter differently.
fn unify(params: &[&str], declared_raw: &str, arg_raw: &str, out: &mut [Option<String>]) -> bool {
    let declared = declared_raw.trim();
    let arg = arg_raw.trim();
    if arg.is_empty() || arg == LAMBDA_ARG || arg.contains('?') && arg.len() == 1 {
        return true;
    }
    if let Some(pos) = params.iter().position(|param| *param == declared) {
        if arg.starts_with(LAMBDA_ARG) || matches!(arg, "any" | "unknown" | "null" | "undefined") {
            return true;
        }
        return match out.get_mut(pos) {
            Some(slot @ None) => {
                *slot = Some(arg.to_owned());
                true
            }
            Some(Some(prev)) => prev == arg,
            None => true,
        };
    }
    // `T | undefined` / `T | null`: the argument fills the one member that mentions a
    // parameter.
    let members = split_top(declared, '|');
    if members.len() > 1 {
        let mentioning: Vec<&str> = members
            .into_iter()
            .filter(|member| !matches!(*member, "undefined" | "null" | "void"))
            .collect();
        return match mentioning.as_slice() {
            [only] => unify(params, only, arg, out),
            _ => true,
        };
    }
    if let Some(result) = arg
        .strip_prefix(LAMBDA_ARG)
        .and_then(|rest| rest.strip_prefix(LAMBDA_RESULT))
    {
        return function_type(declared)
            .is_none_or(|(_, declared_result)| unify(params, declared_result, result, out));
    }
    if let Some(declared_elem) = array_element(declared) {
        return array_element(arg)
            .is_none_or(|arg_elem| unify(params, declared_elem, arg_elem, out));
    }
    if let (Some((declared_head, declared_args)), Some((arg_head, arg_args))) =
        (generic_parts(declared), generic_parts(arg))
        && declared_head == arg_head
        && declared_args.len() == arg_args.len()
    {
        return declared_args
            .iter()
            .zip(&arg_args)
            .all(|(declared_arg, arg_arg)| unify(params, declared_arg, arg_arg, out));
    }
    true
}

/// The type arguments a call infers for a generic workspace function's `type_params` from
/// `(declared parameter type, argument type)` pairs: `each<T>(xs: T[], f: (x: T) => void)`
/// called with a `Pet[]` binds `T` to `Pet`. A parameter two arguments bind differently, or
/// none binds, is `None`.
pub(crate) fn infer(type_params: &[&str], pairs: &[(&str, &str)]) -> Vec<Option<String>> {
    let names: Vec<&str> = type_params.iter().map(|param| param_name(param)).collect();
    let mut out = vec![None; names.len()];
    let mut conflicted = vec![false; names.len()];
    for (declared, arg) in pairs {
        let mut attempt = out.clone();
        if unify(&names, declared, arg, &mut attempt) {
            out = attempt;
        } else {
            // Mark the parameters this pair binds, which another pair binds differently.
            let mut alone = vec![None; names.len()];
            if unify(&names, declared, arg, &mut alone) {
                for (flag, found) in conflicted.iter_mut().zip(&alone) {
                    *flag |= found.is_some();
                }
            }
        }
    }
    out.into_iter()
        .zip(conflicted)
        .map(|(found, conflict)| found.filter(|_| !conflict))
        .collect()
}

/// What the platform hands parameter `param_index` of a callback passed as argument
/// `arg_index` of `method` on a value of the library type `receiver_type`
/// ([`library_callback_type`]).
pub(crate) fn library_callback_param(
    receiver_type: &str,
    method: &str,
    (arg_index, arg_count): (u32, u32),
    param_index: u32,
) -> Option<String> {
    function_type_param(
        library_callback_type(receiver_type, method, (arg_index, arg_count))?,
        param_index,
    )
}

/// The function type of the callback passed as argument `arg_index` (of `arg_count`) of
/// `method` on a value of the library type or global `receiver_type`, when the specification
/// fixes its parameters whatever the call's other arguments say:
///
/// - an event listener of an `EventTarget` gets an `Event`
///   (`addEventListener("click", e => ..)`: the `MouseEvent` a `click` delivers is an `Event`,
///   and nothing finer is claimed);
/// - a Node.js callback-style `fs` API, its last argument, gets `Error | null` and the data
///   (`fs.readFile(path, (err, data) => ..)`: a `Buffer`, or a string when an encoding is
///   passed, so the data is left untyped).
///
/// `None` for anything else, the elements a collection hands its callbacks included (those
/// come from the collection's own element type) and every third-party library (express's
/// `(req, res)` stay opaque).
pub(crate) fn library_callback_type(
    receiver_type: &str,
    method: &str,
    (arg_index, arg_count): (u32, u32),
) -> Option<&'static str> {
    let receiver = receiver_type
        .split('<')
        .next()
        .map_or(receiver_type, str::trim);
    if matches!(receiver, "fs" | "node:fs")
        && matches!(
            method,
            "readFile" | "writeFile" | "appendFile" | "readdir" | "stat" | "mkdir" | "unlink"
        )
        && arg_count >= 2
        && arg_index.saturating_add(1) == arg_count
    {
        return Some("func(err: Error) void");
    }
    let event_target = matches!(
        receiver,
        "window"
            | "Window"
            | "document"
            | "Document"
            | "Element"
            | "HTMLElement"
            | "EventTarget"
            | "AbortSignal"
            | "WebSocket"
            | "XMLHttpRequest"
            | "MediaQueryList"
            | "BroadcastChannel"
            | "MessagePort"
            | "Worker"
            | "self"
            | "globalThis"
    );
    (event_target && matches!(method, "addEventListener" | "removeEventListener") && arg_index == 1)
        .then_some("func(event: Event) void")
}

#[cfg(test)]
mod tests {
    use super::{function_type_param, infer, library_callback_param};

    #[test]
    fn infers_from_arrays_generics_unions_and_lambda_results() {
        assert_eq!(
            infer(&["T"], &[("T[]", "Pet[]"), ("(x: T) => void", "<lambda>")]),
            [Some("Pet".to_owned())]
        );
        assert_eq!(
            infer(&["T"], &[("Array<T>", "Pet[]")]),
            [Some("Pet".to_owned())]
        );
        assert_eq!(
            infer(&["T"], &[("T | undefined", "Pet")]),
            [Some("Pet".to_owned())]
        );
        assert_eq!(
            infer(&["K", "V"], &[("Map<K, V>", "Map<string, Pet>")]),
            [Some("string".to_owned()), Some("Pet".to_owned())]
        );
        assert_eq!(
            infer(&["R"], &[("() => R", "<lambda>->Pet")]),
            [Some("Pet".to_owned())]
        );
        // Two arguments disagreeing leave the parameter unknown.
        assert_eq!(infer(&["T"], &[("T", "Pet"), ("T", "Owner")]), [None]);
        assert_eq!(
            infer(&["T: Base"], &[("T", "Pet")]),
            [Some("Pet".to_owned())]
        );
        assert_eq!(infer(&["T"], &[("T", "<lambda>")]), [None]);
    }

    #[test]
    fn reads_function_type_parameters() {
        assert_eq!(
            function_type_param("(x: Pet, i: number) => void", 0).as_deref(),
            Some("Pet")
        );
        assert_eq!(
            function_type_param("(x: Pet, i: number) => void", 1).as_deref(),
            Some("number")
        );
        assert_eq!(
            function_type_param("((p: Map<string, Pet>) => void)", 0).as_deref(),
            Some("Map<string, Pet>")
        );
        assert_eq!(function_type_param("(x) => void", 0), None);
        assert_eq!(function_type_param("(x: any) => void", 0), None);
        assert_eq!(function_type_param("Pet", 0), None);
        assert_eq!(
            function_type_param("func(p: Pet, i?: number) void", 0).as_deref(),
            Some("Pet")
        );
        assert_eq!(function_type_param("func(...xs: Pet[]) void", 0), None);
        assert_eq!(
            infer(
                &["T"],
                &[("Array<T>", "Array<Pet>"), ("func(x: T) void", "<lambda>")]
            ),
            [Some("Pet".to_owned())]
        );
    }

    #[test]
    fn listener_callbacks_get_an_event() {
        assert_eq!(
            library_callback_param("window", "addEventListener", (1, 2), 0).as_deref(),
            Some("Event")
        );
        assert_eq!(
            library_callback_param("HTMLElement", "addEventListener", (1, 3), 0).as_deref(),
            Some("Event")
        );
        assert_eq!(
            library_callback_param("fs", "readFile", (2, 3), 0).as_deref(),
            Some("Error")
        );
        assert_eq!(library_callback_param("fs", "readFile", (2, 3), 1), None);
        assert_eq!(library_callback_param("fs", "readFile", (1, 3), 0), None);
        assert_eq!(library_callback_param("Array", "forEach", (0, 1), 0), None);
        assert_eq!(library_callback_param("express", "get", (1, 2), 0), None);
    }
}
