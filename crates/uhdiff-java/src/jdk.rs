//! Queries over the JDK's API table ([`crate::jdk_api`]): which members a JDK type declares
//! or inherits, how JDK types relate, and what a JDK method returns for a receiver's type
//! arguments and a call's argument types, so a chain through JDK values stays typed
//! (`map.entrySet().iterator().next().getValue()` is a `V`).
//!
//! Types are written as the extractor writes them: keys with type arguments
//! (`java/util/Map<java/lang/String, com/acme/Pet>`), `[]` for arrays, `?` for an unknown
//! argument. Two more atoms appear while a call is being typed: `'3`, an inference variable
//! (a method type parameter no argument has fixed yet), and `#(chain)`, the type of a
//! receiver chain only the core can type (`#(com/acme/Pet.getName())`).

use std::sync::OnceLock;

use uhdiff_hir::hir::LAMBDA_ARG;
use uhdiff_hir::language::{LAMBDA_RESULT, LibraryCall};

use crate::fx::{FxHashMap, FxHashSet};
use crate::jdk_api::JDK_API;
use crate::names::{fqn_to_key, key_to_dotted, strip_fqn_marker};

/// Key of `java.lang.Object`.
const OBJECT: &str = "java/lang/Object";

/// One type of the table: the raw fields of its line.
#[derive(Debug)]
struct Entry {
    /// Kind and modifier flags (`cf`, `i=apply`).
    flags: &'static str,
    /// Type parameters (`K,V`, `T:java/lang/Comparable<T>`).
    params: &'static str,
    /// Supertypes with type arguments, `;`-separated.
    supers: &'static str,
    /// Methods, space-separated.
    methods: &'static str,
    /// Fields, space-separated.
    fields: &'static str,
    /// The dotted name (`java.util.Map.Entry`).
    dotted: String,
    /// The dotted name of an array of it (`java.lang.String[]`).
    dotted_array: String,
}

/// The parsed index over [`JDK_API`].
#[derive(Debug)]
struct Table {
    /// Every type by key.
    types: FxHashMap<&'static str, Entry>,
    /// The public top-level types of every package listed in full, by package key.
    packages: FxHashMap<&'static str, Vec<&'static str>>,
}

/// The table, indexed on first use.
fn table() -> &'static Table {
    static TABLE: OnceLock<Table> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut types = FxHashMap::default();
        let mut packages: FxHashMap<&'static str, Vec<&'static str>> = FxHashMap::default();
        for line in JDK_API.lines() {
            if let Some(listed) = line.strip_prefix("#packages ") {
                for package in listed.split(' ') {
                    let _previous = packages.insert(package, Vec::new());
                }
                continue;
            }
            let mut parts = line.split('|');
            let (Some(key), Some(flags), Some(params), Some(supers), Some(methods), Some(fields)) = (
                parts.next(),
                parts.next(),
                parts.next(),
                parts.next(),
                parts.next(),
                parts.next(),
            ) else {
                continue;
            };
            let dotted = key.replace(['/', '$'], ".");
            let entry = Entry {
                flags,
                params,
                supers,
                methods,
                fields,
                dotted_array: format!("{dotted}[]"),
                dotted,
            };
            if !entry.is_hidden()
                && !key.contains('$')
                && let Some((package, simple)) = key.rsplit_once('/')
                && let Some(listed) = packages.get_mut(package)
            {
                listed.push(simple);
            }
            let _previous = types.insert(key, entry);
        }
        Table { types, packages }
    })
}

impl Entry {
    /// Whether the type is not public API (kept only as a supertype of one that is).
    fn is_hidden(&self) -> bool {
        self.kind_flags().contains('h')
    }

    /// The flags before any `=sam` suffix.
    fn kind_flags(&self) -> &'static str {
        self.flags
            .split_once('=')
            .map_or(self.flags, |(kind, _sam)| kind)
    }

    /// The single abstract method's name, for a functional interface.
    fn sam(&self) -> Option<&'static str> {
        self.flags.split_once('=').map(|(_kind, sam)| sam)
    }

    /// The names of the type parameters.
    fn param_names(&self) -> Vec<&'static str> {
        split_top(self.params, ',')
            .into_iter()
            .map(|param| param.split_once(':').map_or(param, |(name, _bound)| name))
            .collect()
    }

    /// The methods of the type's own line.
    fn methods(&self) -> impl Iterator<Item = Method> {
        self.methods
            .split(' ')
            .filter(|token| !token.is_empty())
            .filter_map(Method::parse)
    }
}

/// One method of a type's line.
#[derive(Debug, Clone, Copy)]
struct Method {
    /// Flag letters (`s`, `v`, `a`, `p`).
    flags: &'static str,
    /// The method's name.
    name: &'static str,
    /// Its own type parameters (`T:bound,U`).
    type_params: &'static str,
    /// Parameter types, `;`-separated.
    params: &'static str,
    /// The return type.
    ret: &'static str,
}

impl Method {
    /// Parses `[flags:]name[<T:bound,..>](param;..)ret`.
    fn parse(token: &'static str) -> Option<Self> {
        let (head, signature) = token.split_once('(')?;
        let (params, ret) = signature.split_once(')')?;
        let (flags, named) = match (head.find(':'), head.find('<')) {
            (Some(colon), Some(angle)) if colon > angle => ("", head),
            (Some(_), _) => head.split_once(':')?,
            (None, _) => ("", head),
        };
        let (name, type_params) = match named.split_once('<') {
            Some((name, generics)) => (name, generics.strip_suffix('>').unwrap_or(generics)),
            None => (named, ""),
        };
        Some(Self {
            flags,
            name,
            type_params,
            params,
            ret,
        })
    }

    /// The name of a method token, without parsing the rest.
    fn token_name(token: &str) -> &str {
        let head = token.split_once('(').map_or(token, |(head, _rest)| head);
        let named = match (head.find(':'), head.find('<')) {
            (Some(colon), Some(angle)) if colon > angle => head,
            (Some(_), _) => head.split_once(':').map_or(head, |(_flags, named)| named),
            (None, _) => head,
        };
        named
            .split_once('<')
            .map_or(named, |(name, _generics)| name)
    }
}

/// A method applicable to a call, as seen from the receiver's type: the class's type
/// parameters are replaced by the receiver's type arguments.
#[derive(Debug, Clone)]
pub(crate) struct Sig {
    /// Parameter types.
    pub params: Vec<String>,
    /// The return type.
    pub ret: String,
    /// The method's own type parameters, each with its bound.
    pub type_params: Vec<(String, Option<String>)>,
    /// Whether the last parameter is a variable-arity one.
    pub varargs: bool,
    /// Whether the method is abstract.
    pub is_abstract: bool,
    /// Whether the method is static.
    pub is_static: bool,
}

/// Splits `text` at each top-level `sep` (outside `<..>` and `(..)`), trimming the pieces; an
/// empty text has none.
pub(crate) fn split_top(text: &str, sep: char) -> Vec<&str> {
    let mut out = Vec::new();
    let mut depth = 0_u32;
    let mut start = 0_usize;
    for (at, ch) in text.char_indices() {
        if ch == '<' || ch == '(' {
            depth = depth.saturating_add(1);
        } else if ch == '>' || ch == ')' {
            depth = depth.saturating_sub(1);
        } else if ch == sep && depth == 0 {
            out.push(text.get(start..at).unwrap_or_default().trim());
            start = at.saturating_add(ch.len_utf8());
        } else {
            // Part of the current piece.
        }
    }
    let last = text.get(start..).unwrap_or_default().trim();
    if !last.is_empty() || !out.is_empty() {
        out.push(last);
    }
    out
}

/// A type text taken apart: its head (a key, type variable, primitive, `?`, `'n` or
/// `#(chain)`), type arguments and array depth.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Parts<'ty> {
    /// The head.
    pub head: &'ty str,
    /// The type arguments, as written.
    pub args: Vec<&'ty str>,
    /// How many `[]` follow.
    pub dims: usize,
}

/// Takes the type text `ty` apart.
pub(crate) fn parts(ty: &str) -> Parts<'_> {
    let mut rest = ty.trim();
    let mut dims = 0_usize;
    while let Some(inner) = rest.strip_suffix("[]") {
        rest = inner.trim_end();
        dims = dims.saturating_add(1);
    }
    // `#(chain)`, `<null>` and `<lambda>` are atoms.
    if rest.starts_with(['#', '<']) {
        return Parts {
            head: rest,
            args: Vec::new(),
            dims,
        };
    }
    match rest.split_once('<') {
        Some((head, generics)) => Parts {
            head: head.trim(),
            args: split_top(generics.strip_suffix('>').unwrap_or(generics), ','),
            dims,
        },
        None => Parts {
            head: rest,
            args: Vec::new(),
            dims,
        },
    }
}

/// Puts a head, type arguments and array depth back together.
fn join(head: &str, args: &[String], dims: usize) -> String {
    let mut out = head.to_owned();
    if !args.is_empty() {
        out.push('<');
        out.push_str(&args.join(", "));
        out.push('>');
    }
    out.push_str(&"[]".repeat(dims));
    out
}

/// `ty` with every variable `env` binds replaced by its binding.
pub(crate) fn substitute(ty: &str, env: &[(String, String)]) -> String {
    let taken = parts(ty);
    if taken.args.is_empty()
        && let Some((_name, bound)) = env.iter().find(|(name, _bound)| name == taken.head)
    {
        let mut out = bound.clone();
        out.push_str(&"[]".repeat(taken.dims));
        return out;
    }
    let args: Vec<String> = taken.args.iter().map(|arg| substitute(arg, env)).collect();
    join(taken.head, &args, taken.dims)
}

/// Whether `head` is an inference variable (`'3`).
fn is_free(head: &str) -> bool {
    head.starts_with('\'')
}

/// Whether `head` is the type of a chain only the core can type (`#(chain)`).
pub(crate) fn is_deferred(head: &str) -> bool {
    head.starts_with("#(")
}

/// `ty` with every inference variable left in it replaced by `?`.
pub(crate) fn erase_free(ty: &str) -> String {
    let taken = parts(ty);
    let head = if is_free(taken.head) { "?" } else { taken.head };
    let args: Vec<String> = taken.args.iter().map(|arg| erase_free(arg)).collect();
    join(head, &args, taken.dims)
}

/// Whether `name` is a primitive type or `void`.
pub(crate) fn is_primitive(name: &str) -> bool {
    matches!(
        name,
        "boolean" | "byte" | "char" | "short" | "int" | "long" | "float" | "double" | "void"
    )
}

/// The wrapper class of a primitive type.
fn boxed(primitive: &str) -> Option<&'static str> {
    Some(match primitive {
        "boolean" => "java/lang/Boolean",
        "byte" => "java/lang/Byte",
        "char" => "java/lang/Character",
        "short" => "java/lang/Short",
        "int" => "java/lang/Integer",
        "long" => "java/lang/Long",
        "float" => "java/lang/Float",
        "double" => "java/lang/Double",
        _ => return None,
    })
}

/// Whether a value of primitive type `from` widens to `to` (JLS 5.1.2), or is it.
fn widens(from: &str, to: &str) -> bool {
    const ORDER: [&str; 6] = ["byte", "short", "int", "long", "float", "double"];
    if from == to {
        return true;
    }
    if from == "char" {
        return matches!(to, "int" | "long" | "float" | "double");
    }
    match (
        ORDER.iter().position(|name| *name == from),
        ORDER.iter().position(|name| *name == to),
    ) {
        (Some(low), Some(high)) => low < high,
        _ => false,
    }
}

/// Whether the table has the type `key`.
pub(crate) fn is_known(key: &str) -> bool {
    table().types.contains_key(strip_fqn_marker(key).as_ref())
}

/// Whether the table lists the public API type `key` (not one kept only as a supertype).
pub(crate) fn is_public(key: &str) -> bool {
    table()
        .types
        .get(strip_fqn_marker(key).as_ref())
        .is_some_and(|entry| !entry.is_hidden())
}

/// Whether the package `package` (a key, `java/util`) has a public top-level type named
/// `simple`; `None` when the table does not list that package in full.
pub(crate) fn package_has_type(package: &str, simple: &str) -> Option<bool> {
    table()
        .packages
        .get(package)
        .map(|listed| listed.contains(&simple))
}

/// The dotted name of the table type `key`, and of an array of it.
fn dotted(key: &str) -> Option<(&'static str, &'static str)> {
    table()
        .types
        .get(key)
        .map(|entry| (entry.dotted.as_str(), entry.dotted_array.as_str()))
}

/// The supertypes of the type text `ty`, nearest first (the superclass chain's members before
/// the interfaces of each level), each with its type arguments as seen from `ty`, ending with
/// `java/lang/Object`. Starts with `ty` itself. Empty when the table lacks `ty`'s type.
pub(crate) fn linearized(ty: &str) -> Vec<String> {
    let types = &table().types;
    let ty_norm = strip_fqn_marker(ty);
    let start = parts(ty_norm.as_ref());
    if start.dims > 0 || !types.contains_key(start.head) {
        return Vec::new();
    }
    let mut out: Vec<String> = Vec::new();
    let mut seen: FxHashSet<String> = FxHashSet::default();
    let mut pending: Vec<String> = vec![ty_norm.trim().to_owned()];
    let mut next = 0_usize;
    while let Some(current) = pending.get(next).cloned() {
        next = next.saturating_add(1);
        let taken = parts(&current);
        if !seen.insert(taken.head.to_owned()) {
            continue;
        }
        let Some(entry) = types.get(taken.head) else {
            continue;
        };
        let names = entry.param_names();
        let env: Vec<(String, String)> = if names.len() == taken.args.len() {
            names
                .iter()
                .zip(&taken.args)
                .map(|(name, arg)| ((*name).to_owned(), (*arg).to_owned()))
                .collect()
        } else {
            names
                .iter()
                .map(|name| ((*name).to_owned(), "?".to_owned()))
                .collect()
        };
        for base in split_top(entry.supers, ';') {
            pending.push(substitute(base, &env));
        }
        out.push(current);
    }
    if !seen.contains(OBJECT) {
        out.push(OBJECT.to_owned());
    }
    out
}

/// `ty` seen as its supertype `base` (a key): `java/util/ArrayList<a/Pet>` as
/// `java/lang/Iterable` is `java/lang/Iterable<a/Pet>`. `None` when the table lacks `ty`'s
/// type or `base` is no supertype of it.
pub(crate) fn as_super(ty: &str, base: &str) -> Option<String> {
    linearized(ty)
        .into_iter()
        .find(|candidate| parts(candidate).head == base)
}

/// Whether the JDK type `sub` is `base` or a subtype of it; `None` when the table lacks `sub`.
pub(crate) fn is_subtype(sub: &str, base: &str) -> Option<bool> {
    if sub == base {
        return Some(true);
    }
    let supers = linearized(sub);
    if supers.is_empty() {
        return None;
    }
    Some(supers.iter().any(|candidate| parts(candidate).head == base))
}

/// Whether the JDK type `key` declares or inherits a method named `method`; `None` when the
/// table lacks the type, whose members are then unknown.
pub(crate) fn declares_method(key: &str, method: &str) -> Option<bool> {
    let types = &table().types;
    let supers = linearized(key);
    if supers.is_empty() {
        return None;
    }
    Some(supers.iter().any(|base| {
        types.get(parts(base).head).is_some_and(|entry| {
            entry
                .methods
                .split(' ')
                .any(|token| Method::token_name(token) == method)
        })
    }))
}

/// Whether the boundary `target` (`java.util.List.missing`: a JDK type by its dotted path,
/// then a method) names a method the type surely lacks: the table lists the type as public
/// API, so it holds its whole method set and that of every supertype, and none of them has
/// the name. A constructor (`java.util.ArrayList.ArrayList`) is never lacking, nor is any
/// member of a type the table does not list.
pub(crate) fn lacks_member(target: &str) -> bool {
    let Some((owner, method)) = target.rsplit_once('.') else {
        return false;
    };
    let simple = owner.rsplit_once('.').map_or(owner, |(_, name)| name);
    let key = type_key(owner);
    // The `values()` every enum class implicitly declares (JLS 8.9.3) is named on `Enum`.
    if method == simple || (key == "java/lang/Enum" && method == "values") {
        return false;
    }
    is_public(&key) && declares_method(&key, method) == Some(false)
}

/// Whether the boundary `target` (`java.util.Optional.get`: a JDK type by its dotted path,
/// then a method) names a method the table has, declared or inherited, with its signature.
pub(crate) fn has_member(target: &str) -> bool {
    target
        .rsplit_once('.')
        .is_some_and(|(owner, method)| declares_method(&type_key(owner), method) == Some(true))
}

/// The type of the field `name` the JDK type text `ty` declares or inherits, and whether it
/// is static. `None` when the table lacks the type, or the type has no such field.
pub(crate) fn field(ty: &str, name: &str) -> Option<(String, bool)> {
    let types = &table().types;
    let supers = linearized(ty);
    if supers.is_empty() {
        return None;
    }
    for base in &supers {
        let taken = parts(base);
        let Some(entry) = types.get(taken.head) else {
            continue;
        };
        for token in entry.fields.split(' ') {
            let (is_static, rest) = token
                .strip_prefix("s:")
                .map_or((false, token), |rest| (true, rest));
            if let Some((field_name, field_ty)) = rest.split_once(':')
                && field_name == name
            {
                let env = class_env(entry, &taken.args);
                return Some((substitute(field_ty, &env), is_static));
            }
        }
    }
    None
}

/// The bindings of `entry`'s type parameters to the type arguments `args` (`?` for each when
/// the counts differ: a raw type).
fn class_env(entry: &Entry, args: &[&str]) -> Vec<(String, String)> {
    let names = entry.param_names();
    if names.len() == args.len() {
        names
            .iter()
            .zip(args)
            .map(|(name, arg)| ((*name).to_owned(), (*arg).to_owned()))
            .collect()
    } else {
        names
            .iter()
            .map(|name| ((*name).to_owned(), "?".to_owned()))
            .collect()
    }
}

/// The methods named `name` that a call with `argc` arguments (any count when `None`) on a
/// value of the JDK type text `receiver` may run, nearest declaration first; an inherited
/// method a nearer one overrides (the same parameter types) is left out. `None` when the
/// table lacks the receiver's type.
pub(crate) fn method_sigs(receiver: &str, name: &str, argc: Option<usize>) -> Option<Vec<Sig>> {
    let types = &table().types;
    let supers = linearized(receiver);
    if supers.is_empty() {
        return None;
    }
    let mut out: Vec<Sig> = Vec::new();
    for base in &supers {
        let taken = parts(base);
        let Some(entry) = types.get(taken.head) else {
            continue;
        };
        if !entry
            .methods
            .split(' ')
            .any(|token| Method::token_name(token) == name)
        {
            continue;
        }
        let env = class_env(entry, &taken.args);
        for method in entry.methods().filter(|method| method.name == name) {
            let raw_params = split_top(method.params, ';');
            let varargs = method.flags.contains('v');
            let fits = argc.is_none_or(|count| {
                if varargs {
                    count.saturating_add(1) >= raw_params.len()
                } else {
                    count == raw_params.len()
                }
            });
            if !fits {
                continue;
            }
            let type_params: Vec<(String, Option<String>)> = split_top(method.type_params, ',')
                .into_iter()
                .map(|param| match param.split_once(':') {
                    Some((var, bound)) => (var.to_owned(), Some(bound.to_owned())),
                    None => (param.to_owned(), None),
                })
                .collect();
            // A method type parameter hides a class type parameter of its name.
            let visible: Vec<(String, String)> = env
                .iter()
                .filter(|(var, _bound)| !type_params.iter().any(|(own, _)| own == var))
                .cloned()
                .collect();
            let params: Vec<String> = raw_params
                .iter()
                .map(|param| substitute(param, &visible))
                .collect();
            if out.iter().any(|known| known.params == params) {
                continue;
            }
            out.push(Sig {
                params,
                ret: substitute(method.ret, &visible),
                type_params: type_params
                    .into_iter()
                    .map(|(var, bound)| (var, bound.map(|text| substitute(&text, &visible))))
                    .collect(),
                varargs,
                is_abstract: method.flags.contains('a'),
                is_static: method.flags.contains('s'),
            });
        }
    }
    Some(out)
}

/// Whether the method reference `Type::name` on the generic JDK type `key`, written without
/// type arguments, names an instance method whose result hangs on the receiver's type
/// arguments (`Map.Entry::getValue`, `List::stream`, `Optional::get`): the reference is
/// `x -> x.name()` for the value the functional interface hands it (JLS 15.13.1), and only
/// that value's type says what it returns. `false` for a static method (`List::of`), for one
/// whose result is the same whatever the type arguments (`List::size`, `String::trim`) and
/// for a type the table lacks.
pub(crate) fn unbound_ref_reads_receiver(key: &str, name: &str) -> bool {
    let key_norm = strip_fqn_marker(key);
    if table()
        .types
        .get(key_norm.as_ref())
        .is_none_or(|entry| entry.params.is_empty())
    {
        return false;
    }
    // A raw receiver's type parameters are each `?`.
    method_sigs(key_norm.as_ref(), name, None).is_some_and(|sigs| {
        !sigs.is_empty()
            && sigs.iter().all(|sig| !sig.is_static)
            && sigs.iter().any(|sig| sig.ret.contains('?'))
    })
}

/// Whether the JDK type `key` is a functional interface.
pub(crate) fn is_functional(key: &str) -> bool {
    table()
        .types
        .get(strip_fqn_marker(key).as_ref())
        .is_some_and(|entry| entry.sam().is_some())
}

/// Whether an argument of type `arg` may be passed for a JDK method's parameter of type
/// `param`: `false` only when the two are surely incompatible (both are known, and no
/// widening, boxing or subtyping takes one to the other).
pub(crate) fn arg_fits(param: &str, arg: &str, type_vars: &[(String, Option<String>)]) -> bool {
    let wanted = parts(param);
    let is_var = |head: &str| {
        type_vars.iter().any(|(var, _bound)| var == head)
            || (!head.contains('/') && !is_primitive(head))
    };
    // A lambda or method reference passes only for a functional interface (JLS 15.27.3); a
    // type the table lacks may be one. When the lambda encodes its arity (`<lambda>:N`), a
    // known functional interface whose SAM takes a different parameter count is rejected.
    if lambda_result(arg).is_some() {
        if wanted.dims != 0 {
            return false;
        }
        if is_var(wanted.head) || !is_known(wanted.head) {
            return true;
        }
        if !is_functional(wanted.head) {
            return false;
        }
        return match (lambda_arity(arg), functional_arity(param)) {
            (Some(actual), Some(expected)) => actual == expected,
            _ => true,
        };
    }
    let given = parts(arg);
    if given.head == "?" || is_free(given.head) || is_deferred(given.head) || given.head.is_empty()
    {
        return true;
    }
    if given.head == "<null>" {
        return wanted.dims > 0 || !is_primitive(wanted.head);
    }
    if wanted.dims == 0 && is_primitive(wanted.head) {
        if given.dims > 0 {
            return false;
        }
        if is_primitive(given.head) {
            return widens(given.head, wanted.head);
        }
        // Unboxing, then widening.
        return [
            "boolean", "byte", "char", "short", "int", "long", "float", "double",
        ]
        .iter()
        .any(|primitive| boxed(primitive) == Some(given.head) && widens(primitive, wanted.head))
            || !is_known(given.head);
    }
    if wanted.dims == 0 && (is_var(wanted.head) || wanted.head == OBJECT || wanted.head == "?") {
        return true;
    }
    if given.dims != wanted.dims {
        // An array is an `Object`, `Cloneable` and `Serializable` only.
        return given.dims > wanted.dims
            && (is_var(wanted.head)
                || matches!(
                    wanted.head,
                    OBJECT | "java/lang/Cloneable" | "java/io/Serializable"
                ))
            || (wanted.dims > given.dims && is_var(given.head));
    }
    if is_var(wanted.head) {
        // A `T[]` takes an array of any reference type, never one of primitives.
        return !is_primitive(given.head);
    }
    let given_head = if given.dims == 0 && is_primitive(given.head) {
        match boxed(given.head) {
            Some(wrapper) => wrapper,
            None => return false,
        }
    } else {
        given.head
    };
    if is_primitive(given_head) || is_primitive(wanted.head) {
        return given_head == wanted.head;
    }
    if is_var(given_head) {
        return true;
    }
    // A type the table lacks (a workspace or library class) may extend anything.
    is_subtype(given_head, wanted.head).unwrap_or(true)
}

/// Unifies the parameter type `param` with the argument type `arg`, binding the method type
/// parameters `type_vars` (to what the argument gives them) and the argument's own inference
/// variables (to what the parameter gives them) in `env`.
pub(crate) fn unify(
    param: &str,
    arg: &str,
    type_vars: &[(String, Option<String>)],
    env: &mut Vec<(String, String)>,
    depth: u8,
) {
    if depth > 8 {
        return;
    }
    let next = depth.saturating_add(1);
    if let Some(result) = lambda_result(arg) {
        // What the lambda returns is what the interface's function type returns (JLS 9.9).
        if let LambdaResult::Typed(returned) = result
            && let Some(function) = function_type(param)
            && function.ret != "void"
        {
            unify(&function.ret, returned, type_vars, env, next);
        }
        return;
    }
    let wanted = parts(param);
    let given = parts(arg);
    if given.head.is_empty() || matches!(given.head, "?" | "<null>") {
        return;
    }
    if wanted.args.is_empty() && type_vars.iter().any(|(var, _bound)| var == wanted.head) {
        if given.dims < wanted.dims {
            return;
        }
        let dims = given.dims.saturating_sub(wanted.dims);
        let value = if dims == 0 && given.args.is_empty() && is_primitive(given.head) {
            match boxed(given.head) {
                Some(wrapper) => wrapper.to_owned(),
                None => return,
            }
        } else {
            let args: Vec<String> = given.args.iter().map(|part| (*part).to_owned()).collect();
            join(given.head, &args, dims)
        };
        match env.iter().find(|(var, _bound)| var == wanted.head).cloned() {
            Some((_var, bound)) => {
                // A second argument for the variable: the two agree once the inference
                // variables in them are bound, or the variable is their least upper bound,
                // which is not computed here.
                unify(&bound, &value, type_vars, env, next);
                unify(&value, &bound, &[], env, next);
                if resolved(&bound, env) != resolved(&value, env)
                    && let Some(entry) = env.iter_mut().find(|(var, _bound)| var == wanted.head)
                {
                    "?".clone_into(&mut entry.1);
                }
            }
            None => env.push((wanted.head.to_owned(), value)),
        }
        return;
    }
    if given.args.is_empty() && is_free(given.head) {
        if given.dims <= wanted.dims && !env.iter().any(|(var, _bound)| var == given.head) {
            let args: Vec<String> = wanted.args.iter().map(|part| (*part).to_owned()).collect();
            let dims = wanted.dims.saturating_sub(given.dims);
            env.push((given.head.to_owned(), join(wanted.head, &args, dims)));
        }
        return;
    }
    if wanted.dims != given.dims || wanted.args.is_empty() {
        return;
    }
    let viewed;
    let given_args: Vec<&str> = if given.head == wanted.head {
        given.args.clone()
    } else {
        match as_super(&join(given.head, &owned(&given.args), 0), wanted.head) {
            Some(found) => {
                viewed = found;
                parts(&viewed).args
            }
            None => return,
        }
    };
    if given_args.len() != wanted.args.len() {
        return;
    }
    for (wanted_arg, given_arg) in wanted.args.iter().zip(given_args) {
        unify(wanted_arg, given_arg, type_vars, env, next);
    }
}

/// Owned copies of borrowed type texts.
fn owned(texts: &[&str]) -> Vec<String> {
    texts.iter().map(|text| (*text).to_owned()).collect()
}

/// `ty` with `env`'s bindings applied until none is left to apply.
pub(crate) fn resolved(ty: &str, env: &[(String, String)]) -> String {
    let mut current = ty.to_owned();
    for _round in 0_u8..6 {
        let next = substitute(&current, env);
        if next == current {
            break;
        }
        current = next;
    }
    current
}

/// The parameter type that argument `index` of a call with `argc` arguments meets in `sig`
/// (the element type of a variable-arity parameter for the arguments it collects, unless
/// the single argument in its place is itself an array of it).
pub(crate) fn param_for(sig: &Sig, index: usize, argc: usize, arg: Option<&str>) -> Option<String> {
    let last = sig.params.len().checked_sub(1)?;
    if !sig.varargs || index < last {
        return sig.params.get(index).cloned();
    }
    let collected = sig.params.get(last)?;
    let passes_array = argc == sig.params.len()
        && arg.is_some_and(|text| {
            let given = parts(text);
            lambda_result(text).is_none()
                && (given.dims >= parts(collected).dims || given.head == "<null>")
        });
    if passes_array {
        Some(collected.clone())
    } else {
        Some(collected.strip_suffix("[]").unwrap_or(collected).to_owned())
    }
}

/// The applicable methods among `sigs` for arguments of the types `args` (`None`: unknown),
/// by JLS 15.12.2's phases: those no argument surely misses, fixed-arity ones before
/// variable-arity ones.
pub(crate) fn applicable(sigs: Vec<Sig>, args: &[Option<&str>]) -> Vec<Sig> {
    let fits = |sig: &Sig| {
        args.iter().enumerate().all(|(index, arg)| {
            arg.is_none_or(|text| {
                param_for(sig, index, args.len(), Some(text))
                    .is_none_or(|param| arg_fits(&param, text, &sig.type_params))
            })
        })
    };
    let fitting: Vec<Sig> = sigs.into_iter().filter(fits).collect();
    let fixed: Vec<Sig> = fitting
        .iter()
        .filter(|sig| !sig.varargs || sig.params.len() == args.len())
        .cloned()
        .collect();
    if fixed.is_empty() { fitting } else { fixed }
}

/// Common return-type resolution for [`call_type`] and [`call_value_type`], before
/// deciding whether primitive return types are kept.
fn call_return(receiver: &str, name: &str, args: Option<&[Option<&str>]>) -> Option<String> {
    let sigs = method_sigs(receiver, name, args.map(<[Option<&str>]>::len))?;
    let owned_args: Option<Vec<Option<String>>> = args.map(scoped_args);
    let known_args: Option<Vec<Option<&str>>> = owned_args
        .as_ref()
        .map(|known| known.iter().map(Option::as_deref).collect());
    let mut candidates = match &known_args {
        Some(known) => applicable(sigs, known),
        None => sigs,
    };
    if candidates.len() > 1
        && known_args
            .as_ref()
            .is_some_and(|known| known.iter().all(Option::is_some))
    {
        let fits_all = |from: &[String], to: &[String], to_vars: &[(String, Option<String>)]| {
            from.len() == to.len()
                && from
                    .iter()
                    .zip(to)
                    .all(|(arg_ty, param_ty)| arg_fits(param_ty, arg_ty, to_vars))
        };
        let most_specific: Vec<Sig> = candidates
            .iter()
            .filter(|sig| {
                !candidates.iter().any(|other| {
                    !other.varargs
                        && !sig.varargs
                        && fits_all(&other.params, &sig.params, &sig.type_params)
                        && !fits_all(&sig.params, &other.params, &other.type_params)
                })
            })
            .cloned()
            .collect();
        if !most_specific.is_empty() {
            candidates = most_specific;
        }
    }
    let mut found: Option<String> = None;
    for sig in &candidates {
        let mut env = bindings(sig, known_args.as_deref().unwrap_or_default(), None);
        for (var, _bound) in &sig.type_params {
            if !env.iter().any(|(bound_var, _)| bound_var == var) {
                env.push((var.clone(), format!("'{var}")));
            }
        }
        let ret = resolved(&sig.ret, &env);
        match &found {
            Some(previous) if *previous != ret => return None,
            Some(_) => {}
            None => found = Some(ret),
        }
    }
    found.filter(|ret| {
        let taken = parts(ret);
        taken.head != "?" && taken.head != "void" && !is_free(taken.head)
    })
}

/// The type of `receiver.name(args)` for a JDK receiver type text, from the argument types
/// (`None` for one that is unknown; a lambda or method reference is `<lambda>`, with
/// `->Type` after it when what it returns is known): the one return type every applicable
/// overload agrees on. A method type parameter no argument fixes stays in it as an inference
/// variable (`java/util/stream/Collector<'T, ?, java/util/List<'T>>` for
/// `Collectors.toList()`), which the call this value is an argument of may fix
/// (`collect(..)` on a `Stream<Pet>`). `None` when the table lacks the receiver's type or the
/// method, when overloads disagree, or when the result is itself unknown.
pub(crate) fn call_type(
    receiver: &str,
    name: &str,
    args: Option<&[Option<&str>]>,
) -> Option<String> {
    call_return(receiver, name, args).filter(|ret| {
        let taken = parts(ret);
        !(taken.dims == 0 && is_primitive(taken.head))
    })
}

/// Like [`call_type`], but keeps primitive return types (e.g., `int` for `String.length()`,
/// `long` for `Duration.toMillis()`, `int` for `Math.max(int, int)`) for argument typing
/// in overload resolution (JAVA5-6).
pub(crate) fn call_value_type(
    receiver: &str,
    name: &str,
    args: Option<&[Option<&str>]>,
) -> Option<String> {
    call_return(receiver, name, args)
}

/// What the arguments `args` of a call, and the type `expected` of its result where known,
/// bind the type parameters of `sig` and the arguments' own inference variables to.
fn bindings(sig: &Sig, args: &[Option<&str>], expected: Option<&str>) -> Vec<(String, String)> {
    let mut env: Vec<(String, String)> = Vec::new();
    if let Some(target) = expected {
        // The result passes for the expected type: seen as it, where it is a subtype's.
        let viewed = as_super(&sig.ret, parts(target).head).unwrap_or_else(|| sig.ret.clone());
        unify(&viewed, target, &sig.type_params, &mut env, 0);
    }
    for (index, arg) in args.iter().enumerate() {
        if let Some(text) = arg
            && let Some(param) = param_for(sig, index, args.len(), Some(text))
        {
            unify(&param, text, &sig.type_params, &mut env, 0);
        }
    }
    env
}

/// The argument types `args` as a call's inference reads them: a JDK type named by its path
/// (as an earlier answer names it) is its key, and the inference variables of argument `n`
/// are renamed `'n'..`, apart from every other argument's and the call's own.
fn scoped_args(args: &[Option<&str>]) -> Vec<Option<String>> {
    args.iter()
        .enumerate()
        .map(|(index, arg)| arg.map(|text| scoped_arg(text, index)))
        .collect()
}

/// [`scoped_args`] for argument `index`.
fn scoped_arg(text: &str, index: usize) -> String {
    match lambda_result(text) {
        Some(LambdaResult::Typed(returned)) => {
            let scoped = scope_free(&keyed(returned), index);
            lambda_arity(text).map_or_else(
                || format!("{LAMBDA_ARG}{LAMBDA_RESULT}{scoped}"),
                |arity| format!("{LAMBDA_ARG}:{arity}{LAMBDA_RESULT}{scoped}"),
            )
        }
        Some(LambdaResult::Untyped) => lambda_arity(text).map_or_else(
            || LAMBDA_ARG.to_owned(),
            |arity| format!("{LAMBDA_ARG}:{arity}"),
        ),
        None => scope_free(&keyed(text), index),
    }
}

/// `ty` with each inference variable `'x` in it renamed `'index'x`.
fn scope_free(ty: &str, index: usize) -> String {
    let taken = parts(ty);
    let args: Vec<String> = taken
        .args
        .iter()
        .map(|arg| scope_free(arg, index))
        .collect();
    if is_free(taken.head) {
        join(&format!("'{index}{}", taken.head), &args, taken.dims)
    } else {
        join(taken.head, &args, taken.dims)
    }
}

/// The type text `ty` with a JDK type at its head that is named by its dotted path
/// (`java.util.List<a/Pet>`, as [`named_by_path`] writes an answer) named by its key, and
/// its type arguments likewise.
fn keyed(ty: &str) -> String {
    let taken = parts(ty);
    let args: Vec<String> = taken.args.iter().map(|arg| keyed(arg)).collect();
    let normalized = strip_fqn_marker(taken.head);
    if normalized.contains('/') || !normalized.contains('.') {
        return join(normalized.as_ref(), &args, taken.dims);
    }
    let key = fqn_to_key(normalized.as_ref());
    if is_known(&key) {
        join(&key, &args, taken.dims)
    } else {
        join(normalized.as_ref(), &args, taken.dims)
    }
}

/// What a lambda or method reference argument returns.
#[derive(Debug, Clone, Copy)]
enum LambdaResult<'arg> {
    /// A value of this type (`<lambda>->Type`).
    Typed(&'arg str),
    /// Nothing the core could type (`<lambda>`).
    Untyped,
}

/// Splits an optional `:N` arity suffix off the remainder of a `<lambda>` marker.
fn strip_lambda_arity(rest: &str) -> (Option<usize>, &str) {
    let Some(after_colon) = rest.strip_prefix(':') else {
        return (None, rest);
    };
    let tail = after_colon.trim_start_matches(|ch: char| ch.is_ascii_digit());
    let digits_len = after_colon.len().saturating_sub(tail.len());
    if digits_len == 0 {
        return (None, rest);
    }
    let parsed = after_colon
        .get(..digits_len)
        .and_then(|digits| digits.parse().ok());
    (parsed, tail)
}

/// For a lambda or method reference argument (`<lambda>`, `<lambda>:N`, `<lambda>->Type`,
/// `<lambda>:N->Type`), its syntactic parameter count when encoded.
fn lambda_arity(arg: &str) -> Option<usize> {
    let rest = arg.trim().strip_prefix(LAMBDA_ARG)?;
    strip_lambda_arity(rest).0
}

/// For a lambda or method reference argument (`<lambda>`, `<lambda>:N`, `<lambda>->Type`,
/// `<lambda>:N->Type`), what it returns; `None` for any other argument.
fn lambda_result(arg: &str) -> Option<LambdaResult<'_>> {
    let after_prefix = arg.trim().strip_prefix(LAMBDA_ARG)?;
    let (_, rest) = strip_lambda_arity(after_prefix);
    Some(
        rest.strip_prefix(LAMBDA_RESULT)
            .map_or(LambdaResult::Untyped, |ty| LambdaResult::Typed(ty.trim())),
    )
}

/// The function type of the JDK functional interface type text `ty` (JLS 9.9): its single
/// abstract method as seen from `ty`'s type arguments (`apply(a/Pet)K` for
/// `java/util/function/Function<a/Pet, K>`). `None` when `ty` is no functional interface of
/// the table, or its method is generic.
pub(crate) fn function_type(ty: &str) -> Option<Sig> {
    let taken = parts(ty);
    if taken.dims > 0 {
        return None;
    }
    let sam = table().types.get(taken.head)?.sam()?;
    let mut abstract_sigs = method_sigs(ty, sam, None)?
        .into_iter()
        .filter(|sig| sig.is_abstract);
    let only = abstract_sigs.next()?;
    (abstract_sigs.next().is_none() && only.type_params.is_empty()).then_some(only)
}

/// Parameter count of the JDK functional interface `ty`'s single abstract method, or `None`
/// when `ty` is not a functional interface in the JDK table (or its SAM is generic).
pub(crate) fn functional_arity(ty: &str) -> Option<usize> {
    function_type(&keyed(ty)).map(|sig| sig.params.len())
}

/// The receiver type text of a call on a value of the JDK type `owner` (a dotted path)
/// declared as `receiver_type`, whose type arguments are kept when it names the same class.
/// `None` when the table lacks the type.
fn receiver_text(owner: &str, receiver_type: &str) -> Option<String> {
    let key = type_key(owner);
    if !is_known(&key) {
        return None;
    }
    let simple = |head: &str| {
        head.rsplit(['/', '$', '.'])
            .next()
            .unwrap_or(head)
            .to_owned()
    };
    // The resolver writes a substituted container with square brackets (`List[Pet]`).
    let angled = angle_brackets(receiver_type.trim());
    let written = parts(&angled);
    Some(
        if written.dims == 0 && !written.args.is_empty() && simple(written.head) == simple(&key) {
            join(&key, &owned(&written.args), 0)
        } else {
            key
        },
    )
}

/// The declared type of the parameter that argument `arg_index` of the JDK call `call` is
/// passed for ([`uhdiff_hir::language::Adapter::library_param_type`]): the one type every
/// applicable overload gives it, a type parameter nothing fixes being `?`.
pub(crate) fn param_type(call: LibraryCall<'_>, arg_index: usize) -> Option<String> {
    let receiver = receiver_text(call.owner, call.receiver_type)?;
    let sigs = method_sigs(&receiver, call.method, Some(call.arg_types.len()))?;
    let owned_args = scoped_args(call.arg_types);
    let args: Vec<Option<&str>> = owned_args.iter().map(Option::as_deref).collect();
    let expected = call
        .expected
        .map(|target| scope_free(&keyed(target), args.len()));
    let mut found: Option<String> = None;
    for sig in &applicable(sigs, &args) {
        let mut env = bindings(sig, &args, expected.as_deref());
        for (var, _bound) in &sig.type_params {
            if !env.iter().any(|(bound_var, _)| bound_var == var) {
                env.push((var.clone(), "?".to_owned()));
            }
        }
        let arg = args.get(arg_index).copied().flatten();
        let param = param_for(sig, arg_index, args.len(), arg)?;
        let text = erase_free(&resolved(&param, &env));
        match &found {
            Some(previous) if *previous != text => return None,
            Some(_) => {}
            None => found = Some(text),
        }
    }
    found.filter(|text| parts(text).head != "?")
}

/// The type arguments a call infers for the type parameters `type_params` of a generic
/// method from `pairs` of a parameter's declared type and its argument's type
/// ([`uhdiff_hir::language::Adapter::infer_type_arguments`]).
pub(crate) fn infer(type_params: &[&str], pairs: &[(&str, &str)]) -> Vec<Option<String>> {
    let vars: Vec<(String, Option<String>)> = type_params
        .iter()
        .map(|param| {
            let name = param
                .split(|ch: char| ch.is_whitespace() || ch == ':')
                .next()
                .unwrap_or(param);
            (name.to_owned(), None)
        })
        .collect();
    let mut env: Vec<(String, String)> = Vec::new();
    for (index, (param, arg)) in pairs.iter().enumerate() {
        unify(&keyed(param), &scoped_arg(arg, index), &vars, &mut env, 0);
    }
    vars.iter()
        .map(|(var, _bound)| {
            let bound = env.iter().any(|(bound_var, _)| bound_var == var);
            let ty = erase_free(&resolved(var, &env));
            (bound && parts(&ty).head != "?").then_some(ty)
        })
        .collect()
}

/// The declared type of parameter `index` of the function type of the JDK functional
/// interface type text `ty`: `a/Pet` for parameter 0 of `java/util/function/Function<a/Pet,
/// ?>`, a JDK type named by its dotted path (`java.util.Map.Entry<..>`, which no file need
/// import). `None` when it is no class type the type arguments fix.
pub(crate) fn function_param(ty: &str, index: usize) -> Option<String> {
    let declared = function_type(&keyed(ty))?.params.get(index)?.clone();
    // A `Consumer<? super Pet>` takes a `Pet`, and so does a `Consumer<? extends Pet>`'s
    // function type (JLS 9.9).
    let param = declared
        .strip_prefix("? super ")
        .or_else(|| declared.strip_prefix("? extends "))
        .map_or(declared.as_str(), str::trim);
    let taken = parts(param);
    (taken.head.contains('/') && taken.head != "?").then(|| named_by_path(param))
}

/// The JDK type (`"Self"` for `owner` itself, else a dotted name, `[]`-suffixed for an
/// array) that calling `member` on a value of the JDK type `owner` (a dotted name) returns,
/// when every overload of `member` returns that one class whatever the type arguments are.
pub(crate) fn member_return(owner: &str, member: &str) -> Option<&'static str> {
    let key = fqn_to_key(owner);
    let sigs = method_sigs(&key, member, None)?;
    let mut found: Option<(&str, usize)> = None;
    for sig in &sigs {
        let taken = parts(&sig.ret);
        match found {
            Some(previous) if previous != (taken.head, taken.dims) => return None,
            Some(_) => {}
            None => found = Some((taken.head, taken.dims)),
        }
    }
    let first = sigs.first()?;
    let taken = parts(&first.ret);
    if taken.dims == 0 && taken.head == key {
        return Some("Self");
    }
    let (plain, array) = dotted(taken.head)?;
    match taken.dims {
        0 => Some(plain),
        1 => Some(array),
        _ => None,
    }
}

/// Whether the JDK type `key` has a public or protected field `name`, declared or
/// inherited. `None` when the table lacks the type.
pub(crate) fn declares_field(key: &str, name: &str) -> Option<bool> {
    if linearized(key).is_empty() {
        return None;
    }
    Some(field(key, name).is_some())
}

/// The table key of a type named by its dotted path (`java.util.Map.Entry`) or written as a
/// type text (`java/util/Map$Entry<K, V>`): type arguments and array suffixes dropped.
pub(crate) fn type_key(name: &str) -> String {
    let head = parts(name.trim()).head;
    let normalized = strip_fqn_marker(head);
    if normalized.contains('/') {
        normalized.into_owned()
    } else {
        fqn_to_key(normalized.as_ref())
    }
}

/// The type text of the member `step` (`get()`, a field name) of a value of the JDK type
/// `owner` (a dotted path) declared as `receiver_type`, whose type arguments are kept when it
/// names the same class; `arg_types` are the call's argument types when its call site is
/// known. `None` when the table does not fix the member's type.
pub(crate) fn member_type(
    owner: &str,
    receiver_type: &str,
    step: &str,
    arg_types: Option<&[Option<&str>]>,
) -> Option<String> {
    let receiver = receiver_text(owner, receiver_type)?;
    let name = step
        .split_once(['(', '<'])
        .map_or(step, |(name, _rest)| name)
        .trim();
    if !step.trim_end().ends_with(')') {
        let (ty, _is_static) = field(&receiver, name)?;
        return Some(named_by_path(&ty));
    }
    // An expression the core did not type says nothing of a type variable.
    let typed: Option<Vec<Option<&str>>> = arg_types.map(|args| {
        args.iter()
            .map(|arg| arg.filter(|text| !text.starts_with('#')))
            .collect()
    });
    call_type(&receiver, name, typed.as_deref()).map(|ty| named_by_path(&ty))
}

/// `text` with its type arguments in angle brackets (`List[Pet][]` to `List<Pet>[]`).
fn angle_brackets(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut previous = ' ';
    let mut chars = text.chars().peekable();
    while let Some(ch) = chars.next() {
        match ch {
            '[' if chars.peek() == Some(&']') => out.push('['),
            ']' if previous == '[' => out.push(']'),
            '[' => out.push('<'),
            ']' => out.push('>'),
            other => out.push(other),
        }
        previous = ch;
    }
    out
}

/// The type text `bounded` with a JDK type at its head named by its dotted path
/// (`java.util.Map.Entry<a/Key, a/Pet>`), the name a boundary on it carries: no file need
/// import the type a JDK method returns. An upper-bounded wildcard is its bound.
fn named_by_path(bounded: &str) -> String {
    // A value of `? extends Pet` is a `Pet`.
    let ty = bounded
        .strip_prefix("? extends ")
        .map_or(bounded, str::trim);
    let head = parts(ty).head;
    if !is_known(head) {
        return ty.to_owned();
    }
    let rest = ty.get(head.len()..).unwrap_or_default();
    format!("{}{rest}", key_to_dotted(head))
}

#[cfg(test)]
mod tests {
    use super::{
        JDK_API, LibraryCall, arg_fits, as_super, call_type, declares_method, field,
        function_param, infer, is_subtype, lacks_member, member_return, member_type,
        package_has_type, param_type, parts, substitute, type_key,
    };

    #[test]
    fn takes_type_texts_apart() {
        let taken = parts("java/util/Map<java/lang/String, java/util/List<a/Pet>>[]");
        assert_eq!(taken.head, "java/util/Map");
        assert_eq!(
            taken.args,
            vec!["java/lang/String", "java/util/List<a/Pet>"]
        );
        assert_eq!(taken.dims, 1);
        assert_eq!(
            substitute(
                "java/util/Set<java/util/Map$Entry<K,V>>",
                &[
                    ("K".to_owned(), "a/Key".to_owned()),
                    ("V".to_owned(), "a/Pet".to_owned())
                ]
            ),
            "java/util/Set<java/util/Map$Entry<a/Key, a/Pet>>"
        );
    }

    #[test]
    fn jdk_chain_steps_have_their_result_types() {
        assert_eq!(
            member_return("java.util.List", "stream"),
            Some("java.util.stream.Stream")
        );
        assert_eq!(
            member_return("java.util.HashMap", "values"),
            Some("java.util.Collection")
        );
        assert_eq!(member_return("java.lang.String", "trim"), Some("Self"));
        assert_eq!(
            member_return("java.lang.String", "split"),
            Some("java.lang.String[]")
        );
        assert_eq!(member_return("java.util.stream.Stream", "count"), None);
        assert_eq!(member_return("java.util.List", "get"), None);
        assert_eq!(
            member_return("java.lang.RuntimeException", "getMessage"),
            Some("java.lang.String")
        );
        assert_eq!(
            member_return("javax.lang.model.element.Element", "getSimpleName"),
            Some("javax.lang.model.element.Name")
        );
        assert_eq!(
            member_return("java.time.LocalDate", "plusDays"),
            Some("Self")
        );
    }

    #[test]
    fn knows_inherited_members_and_supertypes() {
        assert_eq!(
            declares_method("java/util/Properties", "getProperty"),
            Some(true)
        );
        assert_eq!(declares_method("java/util/Properties", "put"), Some(true));
        assert_eq!(declares_method("java/io/PrintWriter", "flush"), Some(true));
        assert_eq!(
            declares_method("java/io/PrintWriter", "helper"),
            Some(false)
        );
        assert_eq!(declares_method("javax/swing/JPanel", "repaint"), Some(true));
        assert_eq!(
            declares_method("java/lang/Runnable", "toString"),
            Some(true)
        );
        assert_eq!(declares_method("jdk/internal/misc/Unsafe", "park"), None);
        assert_eq!(
            is_subtype("java/util/ArrayList", "java/lang/Iterable"),
            Some(true)
        );
        assert_eq!(
            is_subtype("java/lang/String", "java/util/List"),
            Some(false)
        );
        assert_eq!(is_subtype("com/acme/Pet", "java/util/List"), None);
        assert_eq!(
            as_super("java/util/ArrayList<a/Pet>", "java/lang/Iterable").as_deref(),
            Some("java/lang/Iterable<a/Pet>")
        );
        assert_eq!(package_has_type("javax/swing", "JPanel"), Some(true));
        assert_eq!(package_has_type("java/util", "JPanel"), Some(false));
        assert_eq!(package_has_type("org/junit", "Test"), None);
        assert_eq!(
            field("java/lang/System", "out"),
            Some(("java/io/PrintStream".to_owned(), true))
        );
    }

    #[test]
    fn types_generic_calls_from_type_arguments() {
        let map = "java/util/Map<java/lang/String, a/Pet>";
        assert_eq!(call_type(map, "get", None).as_deref(), Some("a/Pet"));
        let entries = member_type("java.util.Map", map, "entrySet()", Some(&[]));
        assert_eq!(
            entries.as_deref(),
            Some("java.util.Set<java/util/Map$Entry<java/lang/String, a/Pet>>")
        );
        let found = member_type(
            "java.util.Optional",
            "java/util/Optional<a/Pet>",
            "get()",
            Some(&[]),
        );
        assert_eq!(found.as_deref(), Some("a/Pet"));
        // The owner names the class; a text of another name gives no type arguments.
        assert_eq!(
            member_type("java.util.Optional", "com/acme/Box<a/Pet>", "get()", None),
            None
        );
        assert_eq!(
            member_type(
                "java.util.stream.Stream",
                "java/util/stream/Stream<a/Pet>",
                "map()",
                Some(&[Some("<lambda>")])
            )
            .as_deref(),
            // What the lambda returns is unknown: `R` stays an inference variable.
            Some("java.util.stream.Stream<'R>")
        );
        assert_eq!(
            member_type("java.lang.System", "java/lang/System", "out", None).as_deref(),
            Some("java.io.PrintStream")
        );
        // A receiver named by its path keeps its type arguments.
        let entry = member_type(
            "java.util.Map.Entry",
            "java.util.Map.Entry<java/lang/String, a/Pet>",
            "getValue()",
            Some(&[]),
        );
        assert_eq!(entry.as_deref(), Some("a/Pet"));
        let element = member_type(
            "java.util.List",
            "java/util/List[a/Pet]",
            "get()",
            Some(&[Some("int")]),
        );
        assert_eq!(element.as_deref(), Some("a/Pet"));
        assert_eq!(
            member_type("org.lib.Thing", "org/lib/Thing", "get()", None),
            None
        );
        assert_eq!(
            type_key("java.util.Map.Entry<K, V>[]"),
            "java/util/Map$Entry"
        );
        assert_eq!(
            call_type("java/util/Optional", "of", Some(&[Some("a/Pet")])).as_deref(),
            Some("java/util/Optional<a/Pet>")
        );
        assert_eq!(
            call_type(
                "java/util/Arrays",
                "asList",
                Some(&[Some("a/Pet"), Some("a/Pet")])
            )
            .as_deref(),
            Some("java/util/List<a/Pet>")
        );
        assert_eq!(
            call_type("java/util/Arrays", "asList", Some(&[Some("a/Pet[]")])).as_deref(),
            Some("java/util/List<a/Pet>")
        );
        assert_eq!(
            call_type(
                "java/util/Objects",
                "requireNonNull",
                Some(&[Some("a/Pet")])
            )
            .as_deref(),
            Some("a/Pet")
        );
        assert_eq!(
            call_type("java/lang/String", "valueOf", Some(&[Some("int")])).as_deref(),
            Some("java/lang/String")
        );
    }

    /// A lambda's result binds the type parameter the function type returns; a parameter
    /// nothing fixes stays an inference variable, which the call the value is passed to
    /// binds; two arguments that disagree leave a parameter unknown.
    #[test]
    fn infers_method_type_arguments_from_lambdas_and_targets() {
        let pets = "java/util/stream/Stream<a/Pet>";
        assert_eq!(
            call_type(pets, "map", Some(&[Some("<lambda>->a/Owner")])).as_deref(),
            Some("java/util/stream/Stream<a/Owner>")
        );
        assert_eq!(
            call_type(pets, "map", Some(&[Some("<lambda>")])).as_deref(),
            Some("java/util/stream/Stream<'R>")
        );
        let to_list = call_type("java/util/stream/Collectors", "toList", Some(&[]));
        assert_eq!(
            to_list.as_deref(),
            Some("java/util/stream/Collector<'T, ?, java/util/List<'T>>")
        );
        assert_eq!(
            call_type(pets, "collect", Some(&[to_list.as_deref()])).as_deref(),
            Some("java/util/List<a/Pet>")
        );
        let grouped = call_type(
            "java/util/stream/Collectors",
            "groupingBy",
            Some(&[Some("<lambda>->java/lang/String")]),
        );
        assert_eq!(
            call_type(pets, "collect", Some(&[grouped.as_deref()])).as_deref(),
            Some("java/util/Map<java/lang/String, java/util/List<a/Pet>>")
        );
        assert_eq!(
            call_type(
                "java/util/concurrent/CompletableFuture",
                "supplyAsync",
                Some(&[Some("<lambda>->a/Pet")])
            )
            .as_deref(),
            Some("java/util/concurrent/CompletableFuture<a/Pet>")
        );
        // `List.of(pet, dog)` is a list of their least upper bound, not of the first.
        assert_eq!(
            call_type(
                "java/util/List",
                "of",
                Some(&[Some("a/Pet"), Some("a/Dog")])
            )
            .as_deref(),
            Some("java/util/List<?>")
        );
        assert_eq!(
            call_type(
                "java/util/List",
                "of",
                Some(&[Some("a/Pet"), Some("a/Pet")])
            )
            .as_deref(),
            Some("java/util/List<a/Pet>")
        );
        // A lambda is no `String`, so `Thread(String)` does not apply.
        assert!(!arg_fits("java/lang/String", "<lambda>", &[]));
        assert!(arg_fits("java/lang/Runnable", "<lambda>", &[]));
        assert!(arg_fits("java/lang/Runnable", "<lambda>:0", &[]));
        assert!(!arg_fits("java/lang/Runnable", "<lambda>:1", &[]));
        assert!(arg_fits(
            "java/util/function/Function<a/Pet, a/Owner>",
            "<lambda>:1->a/Owner",
            &[]
        ));
        assert!(!arg_fits(
            "java/util/function/Function<a/Pet, a/Owner>",
            "<lambda>:2->a/Owner",
            &[]
        ));
        assert_eq!(
            call_type(pets, "map", Some(&[Some("<lambda>:1->a/Owner")])).as_deref(),
            Some("java/util/stream/Stream<a/Owner>")
        );
        assert!(!arg_fits("int", "<null>", &[]));
    }

    #[test]
    fn types_the_parameter_an_argument_is_passed_for() {
        let call = |receiver_type, owner, method, arg_types, expected| LibraryCall {
            owner,
            receiver_type,
            method,
            arg_types,
            expected,
        };
        let stream = "java.util.stream.Stream";
        let pets = "java.util.stream.Stream<a/Pet>";
        assert_eq!(
            param_type(call(pets, stream, "map", &[Some("<lambda>")], None), 0).as_deref(),
            Some("java/util/function/Function<a/Pet, ?>")
        );
        assert_eq!(
            function_param("java/util/function/Function<a/Pet, ?>", 0).as_deref(),
            Some("a/Pet")
        );
        assert_eq!(
            function_param("java/util/function/Function<a/Pet, ?>", 1),
            None
        );
        assert_eq!(
            function_param("java/util/function/BinaryOperator<a/Pet>", 1).as_deref(),
            Some("a/Pet")
        );
        assert_eq!(
            function_param("java/util/function/Supplier<a/Pet>", 0),
            None
        );
        assert_eq!(function_param("java/util/List<a/Pet>", 0), None);
        // The expected type of `Collectors.toMap(..)` inside `collect(..)` types its lambdas.
        let collector = param_type(call(pets, stream, "collect", &[None], None), 0);
        assert_eq!(
            collector.as_deref(),
            Some("java/util/stream/Collector<a/Pet, ?, ?>")
        );
        let collectors = "java.util.stream.Collectors";
        assert_eq!(
            param_type(
                call(
                    collectors,
                    collectors,
                    "toMap",
                    &[Some("<lambda>"), Some("<lambda>")],
                    collector.as_deref()
                ),
                1
            )
            .as_deref(),
            Some("java/util/function/Function<a/Pet, ?>")
        );
        assert_eq!(
            param_type(
                call(
                    collectors,
                    collectors,
                    "toMap",
                    &[Some("<lambda>"), Some("<lambda>")],
                    None
                ),
                0
            ),
            Some("java/util/function/Function<?, ?>".to_owned())
        );
        assert_eq!(
            param_type(
                call("org/lib/Thing", "org.lib.Thing", "run", &[None], None),
                0
            ),
            None
        );
    }

    #[test]
    fn infers_workspace_method_type_arguments() {
        assert_eq!(
            infer(
                &["T"],
                &[("java/util/function/Supplier<T>", "<lambda>->a/Pet")]
            ),
            vec![Some("a/Pet".to_owned())]
        );
        assert_eq!(
            infer(
                &["A", "R"],
                &[
                    ("A", "a/Pet"),
                    ("java/util/function/Function<A, R>", "<lambda>")
                ]
            ),
            vec![Some("a/Pet".to_owned()), None]
        );
        assert_eq!(
            infer(&["T"], &[("java/lang/Class<T>", "java/lang/Class<a/Pet>")]),
            vec![Some("a/Pet".to_owned())]
        );
        // An `ArrayList<Pet>` passed for a `List<T>`; a path-named JDK type is its key.
        assert_eq!(
            infer(
                &["T"],
                &[("java/util/List<T>", "java.util.ArrayList<a/Pet>")]
            ),
            vec![Some("a/Pet".to_owned())]
        );
        assert_eq!(infer(&["T"], &[("T", "a/Pet"), ("T", "a/Dog")]), vec![None]);
        assert_eq!(
            infer(&["T"], &[("a/Box<T>", "a/Box<a/Pet>")]),
            vec![Some("a/Pet".to_owned())]
        );
        assert_eq!(infer(&["T"], &[("java/lang/String", "a/Pet")]), vec![None]);
        assert_eq!(
            infer(&["T"], &[("T", "int")]),
            vec![Some("java/lang/Integer".to_owned())]
        );
    }

    /// The generated table is what `tools/GenJdkApi.java` writes for JDK 21: one well-formed
    /// line per type, sorted by key with no key twice, and true to the JDK both ways (what a
    /// type has, declared or inherited, and what it surely has not).
    #[test]
    fn table_is_sorted_unique_and_true_to_the_jdk() {
        let mut lines = JDK_API.lines();
        assert_eq!(lines.next(), Some("#jdk 21"));
        assert!(
            lines
                .next()
                .is_some_and(|listed| listed.starts_with("#packages java/")
                    || listed.starts_with("#packages com/"))
        );
        let keys: Vec<&str> = lines
            .map(|line| {
                assert_eq!(line.split('|').count(), 6, "six fields: {line}");
                line.split('|').next().unwrap_or_default()
            })
            .collect();
        assert!(keys.len() > 2000, "{}", keys.len());
        for pair in keys.windows(2) {
            assert!(pair.first() < pair.get(1), "sorted and unique: {pair:?}");
        }
        for (key, method) in [
            ("java/lang/String", "trim"),
            ("java/lang/String", "length"),
            ("java/lang/Object", "hashCode"),
            ("java/lang/Runnable", "run"),
            // An interface has `Object`'s members.
            ("java/lang/Runnable", "toString"),
            ("java/lang/StringBuilder", "append"),
            ("java/lang/Thread", "start"),
            ("java/util/List", "get"),
            // Inherited from `Collection`.
            ("java/util/List", "stream"),
            // JDK 21's `SequencedCollection`.
            ("java/util/List", "reversed"),
            ("java/util/ArrayList", "add"),
            ("java/util/HashMap", "computeIfAbsent"),
            ("java/util/Map", "entrySet"),
            ("java/util/Map$Entry", "getValue"),
            ("java/util/Optional", "orElseThrow"),
            ("java/util/Iterator", "next"),
            ("java/util/stream/Stream", "findFirst"),
            ("java/util/stream/Collectors", "toList"),
            ("java/util/concurrent/CompletableFuture", "thenApply"),
            ("java/util/concurrent/TimeUnit", "values"),
            ("java/nio/file/Path", "resolve"),
            ("java/nio/file/Files", "readString"),
        ] {
            assert_eq!(declares_method(key, method), Some(true), "{key}.{method}");
        }
        for (key, method) in [
            ("java/lang/String", "len"),
            ("java/lang/Object", "run"),
            ("java/lang/Runnable", "start"),
            ("java/lang/StringBuilder", "push"),
            ("java/lang/Thread", "feed"),
            ("java/util/List", "missing"),
            ("java/util/Map", "add"),
            ("java/util/Optional", "unwrap"),
            ("java/util/Iterator", "get"),
            ("java/util/stream/Stream", "size"),
        ] {
            assert_eq!(declares_method(key, method), Some(false), "{key}.{method}");
        }
        // A type the table does not have says nothing about its members.
        assert_eq!(declares_method("com/acme/Pet", "feed"), None);
        assert_eq!(package_has_type("java/util", "Optional"), Some(true));
        assert_eq!(package_has_type("java/util", "Pet"), Some(false));
        assert_eq!(package_has_type("com/acme", "Pet"), None);
        assert_eq!(
            is_subtype("java/util/ArrayList", "java/util/List"),
            Some(true)
        );
        assert_eq!(
            is_subtype("java/lang/String", "java/util/List"),
            Some(false)
        );
        assert_eq!(
            field("java/lang/System", "out"),
            Some(("java/io/PrintStream".to_owned(), true))
        );
        assert_eq!(field("java/lang/System", "missing"), None);
    }

    /// A boundary names a method its JDK type has ([`lacks_member`]): one the table shows
    /// the type neither declares nor inherits is lacking; a constructor, the implicit
    /// `values()` of an enum and anything on a type outside the table are not.
    #[test]
    fn tells_a_member_a_jdk_type_lacks() {
        for target in [
            "java.lang.Runnable.missing",
            "java.util.List.missing",
            "java.lang.String.len",
            "java.util.Map.Entry.nope",
            "java.lang.reflect.AccessibleObject.getModifiers",
        ] {
            assert!(lacks_member(target), "{target}");
        }
        for target in [
            "java.lang.Runnable.run",
            "java.lang.Runnable.toString",
            "java.util.List.stream",
            "java.util.Map.Entry.getValue",
            "java.util.ArrayList.ArrayList",
            "java.util.AbstractMap.SimpleEntry.SimpleEntry",
            "java.lang.Enum.values",
            "java.lang.Enum.ordinal",
            "java.lang.Object.clone",
            "org.lib.Lib.anything",
            "nodots",
        ] {
            assert!(!lacks_member(target), "{target}");
        }
    }
}
