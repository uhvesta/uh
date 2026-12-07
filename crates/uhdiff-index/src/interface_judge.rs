//! Structural interface implementation judging against flattened method requirements.

use alloc::borrow::Cow;
use core::{iter, mem};
use std::collections::hash_map::Entry;

use uhdiff_hir::edge::PossibleReason;
use uhdiff_hir::fx::{FxHashMap, FxHashSet};
use uhdiff_hir::hir::{MethodSig, TypeKind};
use uhdiff_hir::ids::{FileId, TypeId};
use uhdiff_hir::language::Subtyping;

use crate::{
    ImportTarget, IndexedCallable, TypeLookup, Workspace, clean_type_path, language_family,
    normalize_type_name, split_top_level_commas, type_param_name,
};

/// Implementations per interface.
type ImplsByInterface = FxHashMap<TypeId, Vec<TypeId>>;

/// `(interface, implementation)` pairs that hold only possibly, with the reason.
type PossibleImpls = FxHashMap<(TypeId, TypeId), PossibleReason>;

/// Judges every implementation the index matched by name and parameter types
/// ([`Workspace::interface_impl_ids`]) against the interface's flattened requirements: the
/// implementations that hold, per interface, and the pairs among them that hold only
/// possibly. A nominal interface's implementers declared it, and every one holds certainly.
pub(crate) fn judge_interface_impls(index: &Workspace) -> (ImplsByInterface, PossibleImpls) {
    let mut kept: FxHashMap<TypeId, Vec<TypeId>> = FxHashMap::default();
    let mut possible: FxHashMap<(TypeId, TypeId), PossibleReason> = FxHashMap::default();
    #[expect(
        clippy::iter_over_hash_type,
        reason = "each interface is judged independently into hash maps"
    )]
    for (iface_id, impl_ids) in &index.interface_impl_ids {
        let requirements =
            (!is_nominal(index, *iface_id)).then(|| interface_requirements(index, *iface_id));
        let mut holding: Vec<TypeId> = Vec::with_capacity(impl_ids.len());
        for impl_id in impl_ids {
            let verdict = requirements
                .as_ref()
                .map_or(Verdict::Implements(None), |reqs| {
                    reqs.satisfied_by(index, *impl_id)
                });
            if let Verdict::Implements(reason) = verdict {
                holding.push(*impl_id);
                if let Some(found) = reason {
                    let _: Option<PossibleReason> = possible.insert((*iface_id, *impl_id), found);
                }
            }
        }
        if !holding.is_empty() {
            drop(kept.insert(*iface_id, holding));
        }
    }
    (kept, possible)
}

/// Whether the file declaring `type_id` implements interfaces nominally (declared supertypes).
fn is_nominal(index: &Workspace, type_id: TypeId) -> bool {
    index
        .types
        .get(type_id.idx())
        .and_then(|decl| index.files.get(decl.file_id.idx()))
        .is_some_and(|file| file.subtyping == Subtyping::Nominal)
}

/// One flattened method requirement of a structural interface.
struct Requirement {
    /// Method name.
    name: String,
    /// Normalized parameter types, or `None` when unknown (no signature, or parameters the
    /// adapter dropped because they mention a type parameter).
    params: Option<Vec<String>>,
    /// Normalized result types (`None` per position for a type parameter), or `None` when
    /// unknown.
    returns: Option<Vec<Option<String>>>,
    /// The result types as written, and the file declaring them: where types are compared by
    /// identity ([`Subtyping::StructuralIdentical`], Go), a differently spelled identical type
    /// (`rune` for `int32`, an alias `ID` for `string`) also agrees.
    written_returns: (FileId, Vec<String>),
    /// How the interface's type parameters appear in this method (empty when it has none).
    generic: GenericUse,
    /// Directory of the package declaring the method when its name is unexported there (Go
    /// `isPolicy()`): only a method declared in that package, on the candidate or promoted to
    /// it by embedding, meets it.
    package_scope: Option<String>,
}

/// How an interface's type parameters appear in one of its methods.
#[derive(Default)]
struct GenericUse {
    /// Parameter positions that mention a type parameter (`Put(key K)` -> `0: K`, `Set(p
    /// *T)` -> `0: *T`): the candidate's parameter there, unified with the pattern, binds it.
    bound_params: Vec<(usize, TypePattern)>,
    /// Result positions that mention a type parameter (`Get() (TValue, error)` -> `0:
    /// TValue`, `Keys() []K` -> `0: []K`), bound the same way.
    bound_results: Vec<(usize, TypePattern)>,
    /// The adapter dropped the parameters for mentioning a type parameter (or gave no
    /// signature): only a parameterless candidate is known to agree.
    params_dropped: bool,
}

/// One piece of a [`TypePattern`].
#[derive(Debug, PartialEq, Eq)]
enum PatternPiece {
    /// Text the candidate's type must spell the same (`[]`, `map[string]`, `func(`).
    Literal(String),
    /// An interface type parameter, standing for one whole type.
    Param(String),
}

/// A type that mentions interface type parameters (`*T`, `map[K]V`), written in
/// [`canonical_type_text`]: literal text between the parameters.
type TypePattern = Vec<PatternPiece>;

/// Whether a candidate implements an interface.
enum Verdict {
    /// It does not.
    Rejected,
    /// It does: certainly (`None`), or only possibly because the interface's requirement set
    /// is open (it meets every known requirement).
    Implements(Option<PossibleReason>),
}

/// The flattened requirements of a structural interface.
struct Requirements {
    /// Own and embedded method requirements, first declaration per name.
    methods: Vec<Requirement>,
    /// An embedded element does not resolve to a workspace interface, so the full method set
    /// is unknown and no implementation is certain.
    open: bool,
}

impl Requirements {
    /// Re-checks an implementation the index matched by name and parameter types: methods
    /// without parameters must take none, and result types must agree.
    ///
    /// A generic interface is implemented certainly only under one consistent substitution of
    /// its type parameters: results that are exactly a parameter bind it, and a conflicting
    /// binding rejects the candidate. A parameter whose uses cannot be checked (dropped
    /// parameters, nested in a result) leaves the implementation possible.
    fn satisfied_by(&self, index: &Workspace, cand: TypeId) -> Verdict {
        let mut bindings: FxHashMap<&str, String> = FxHashMap::default();
        let mut unchecked = false;
        for req in &self.methods {
            let Some((owner, callable, substitution)) =
                candidate_method(index, cand, &req.name, 0, &[])
            else {
                return Verdict::Rejected;
            };
            if !req.accepts(index, owner, callable) || !req.in_scope(index, callable) {
                return Verdict::Rejected;
            }
            // A parameterless candidate meets a parameterless requirement; parameters the
            // adapter dropped for mentioning a type parameter cannot be compared.
            unchecked |= req.generic.params_dropped && !callable.param_types.is_empty();
            let params = req
                .generic
                .bound_params
                .iter()
                .map(|(position, param)| (callable.param_types.get(*position), param));
            let results = req
                .generic
                .bound_results
                .iter()
                .map(|(position, param)| (callable.return_types.get(*position), param));
            for (found, pattern) in params.chain(results) {
                // A type that does not take the pattern's shape (`[]a.Entry[K]` for `[]Entry[K]`)
                // binds nothing and leaves the implementation unchecked.
                let Some(captures) = found.and_then(|raw_got| unify(pattern, raw_got)) else {
                    unchecked = true;
                    continue;
                };
                for (param, captured) in captures {
                    // A method promoted from an embedded generic (`BlobAccess[*Result]`) reads
                    // its type parameters as the embed's arguments.
                    let got = normalize_type_name(substituted(&substitution, &captured));
                    match bindings.entry(param) {
                        Entry::Occupied(bound) if *bound.get() != got => {
                            return Verdict::Rejected;
                        }
                        Entry::Occupied(_) => {}
                        Entry::Vacant(slot) => {
                            let _: &mut String = slot.insert(got.to_owned());
                        }
                    }
                }
            }
        }
        if self.open || unchecked {
            Verdict::Implements(Some(PossibleReason::DispatchNoEvidence))
        } else {
            Verdict::Implements(None)
        }
    }
}

impl Requirement {
    /// Whether `callable` is declared where this requirement can be met: anywhere, or in the
    /// package an unexported method name is scoped to.
    fn in_scope(&self, index: &Workspace, callable: &IndexedCallable) -> bool {
        self.package_scope.as_deref().is_none_or(|scope| {
            index
                .files
                .get(callable.file_id.idx())
                .is_some_and(|file| file.dir_path == scope)
        })
    }

    /// Whether the candidate method `callable` (declared on `owner`) meets this requirement.
    fn accepts(&self, index: &Workspace, owner: TypeId, callable: &IndexedCallable) -> bool {
        if self
            .params
            .as_ref()
            .is_some_and(|params| params.is_empty() && !callable.param_types.is_empty())
        {
            return false;
        }
        let Some(returns) = &self.returns else {
            return true;
        };
        // Outside languages that always declare results, a method without a result annotation
        // has an inferred, unknown result.
        let results_declared = index
            .files
            .get(callable.file_id.idx())
            .is_some_and(|file| RESULTS_DECLARED_LANGUAGES.contains(&file.language_id));
        if callable.return_types.is_empty() && !results_declared {
            return true;
        }
        if returns.len() != callable.return_types.len() {
            return false;
        }
        let mut generics: FxHashSet<&str> = callable
            .type_params
            .iter()
            .map(|param| type_param_name(param))
            .collect();
        if let Some(decl) = index.types.get(owner.idx()) {
            generics.extend(decl.type_params.iter().map(|param| type_param_name(param)));
        }
        let by_identity = index
            .files
            .get(callable.file_id.idx())
            .is_some_and(|file| file.subtyping == Subtyping::StructuralIdentical);
        let (written_file, written) = &self.written_returns;
        returns
            .iter()
            .zip(&callable.return_types)
            .zip(written.iter().map(Some).chain(iter::repeat(None)))
            .all(|((wanted, raw_got), written_want)| {
                let got = normalize_type_name(raw_got);
                wanted.as_ref().is_none_or(|want| {
                    *want == got
                        || generics.contains(got)
                        || (by_identity
                            && written_want.is_some_and(|raw_want| {
                                index.go_identity_text_in(*written_file, raw_want)
                                    == index.go_identity_text_in(callable.file_id, raw_got)
                            }))
                })
            })
    }
}

/// The interface declarations reachable from `iface` through embedded interfaces (and an
/// interface alias target), `iface` first, plus whether some embedded element stays unresolved
/// (an unknown name or a third-party interface the adapter cannot flatten).
fn interface_closure(index: &Workspace, iface: TypeId) -> (Vec<TypeId>, bool) {
    let mut closure: Vec<TypeId> = Vec::new();
    let mut seen: FxHashSet<TypeId> = FxHashSet::default();
    let mut queue: Vec<(TypeId, u8)> = vec![(iface, 0)];
    let mut open = false;
    while let Some((type_id, depth)) = queue.pop() {
        let Some(decl) = index.types.get(type_id.idx()) else {
            continue;
        };
        if depth > 6 || !seen.insert(type_id) {
            continue;
        }
        closure.push(type_id);
        let embedded = decl
            .fields
            .iter()
            .filter(|field| field.name.is_none())
            .map(|field| field.type_name.trim());
        for type_name in embedded.chain(decl.alias_target.as_deref().map(str::trim)) {
            // `error` is flattened by the index; an unknown standard-library interface becomes
            // an unsatisfiable `pkg.Name` requirement in the adapter.
            if type_name == "error" || decl.methods.iter().any(|method| method == type_name) {
                continue;
            }
            match lookup_scoped(index, decl.file_id, type_name) {
                TypeLookup::Found(bases) => queue.extend(
                    bases
                        .into_iter()
                        .filter(|base| {
                            index
                                .types
                                .get(base.idx())
                                .is_some_and(|base_decl| base_decl.kind == TypeKind::Interface)
                        })
                        .map(|base| (base, depth.saturating_add(1))),
                ),
                // The adapter flattens standard-library interfaces it knows (Go: an import path
                // whose first segment has no `.`); a third-party one stays unseen.
                TypeLookup::External { import_path } => {
                    let first = import_path.split('/').next().unwrap_or_default();
                    open |= first.contains('.');
                }
                TypeLookup::NotFound => open = true,
            }
        }
    }
    (closure, open)
}

/// Flattens the requirements of a structural interface across embedded interfaces (and an
/// interface alias target), noting whether an embedded element stays unresolved.
fn interface_requirements(index: &Workspace, iface: TypeId) -> Requirements {
    let (closure, open) = interface_closure(index, iface);
    let generics: FxHashSet<String> = closure
        .iter()
        .filter_map(|id| index.types.get(id.idx()))
        .flat_map(|decl| decl.type_params.iter())
        .map(|param| type_param_name(param).to_owned())
        .collect();
    let mentions_generic = |ty: &str| {
        ty.split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
            .any(|token| generics.contains(token))
    };
    let mut methods: Vec<Requirement> = Vec::new();
    for decl in closure.iter().filter_map(|id| index.types.get(id.idx())) {
        let scope_of = |name: &str| package_scope(index, decl.file_id, name);
        if decl.method_sigs.is_empty() {
            for name in &decl.methods {
                if !methods.iter().any(|req| req.name == *name) {
                    methods.push(Requirement {
                        name: name.clone(),
                        params: None,
                        returns: None,
                        written_returns: (decl.file_id, Vec::new()),
                        generic: GenericUse {
                            bound_params: Vec::new(),
                            bound_results: Vec::new(),
                            params_dropped: !generics.is_empty(),
                        },
                        package_scope: scope_of(name),
                    });
                }
            }
            continue;
        }
        for sig in &decl.method_sigs {
            if methods.iter().any(|req| req.name == sig.name) {
                continue;
            }
            let params = (generics.is_empty() || !sig.param_types.is_empty()).then(|| {
                sig.param_types
                    .iter()
                    .map(|ty| normalize_type_name(ty).to_owned())
                    .collect()
            });
            let returns = sig
                .return_types
                .iter()
                .map(|ty| (!mentions_generic(ty)).then(|| normalize_type_name(ty).to_owned()))
                .collect();
            let generic = generic_use(sig, params.is_none(), &generics);
            // Outside languages that always declare results, a requirement without a result
            // annotation (a Python Protocol `def close(self): ...`) has an unknown result.
            let results_known = !sig.return_types.is_empty()
                || index
                    .files
                    .get(decl.file_id.idx())
                    .is_some_and(|file| RESULTS_DECLARED_LANGUAGES.contains(&file.language_id));
            methods.push(Requirement {
                name: sig.name.clone(),
                params,
                returns: results_known.then_some(returns),
                written_returns: (decl.file_id, sig.return_types.clone()),
                generic,
                package_scope: scope_of(&sig.name),
            });
        }
    }
    Requirements { methods, open }
}

/// Languages whose lower-case member names are visible only inside the declaring package, so
/// an interface method of such a name is implementable only there.
const PACKAGE_PRIVATE_LOWERCASE_LANGUAGES: [&str; 1] = ["go"];

/// The directory of the package declaring `file_id` when `name` is unexported there
/// ([`PACKAGE_PRIVATE_LOWERCASE_LANGUAGES`]).
fn package_scope(index: &Workspace, file_id: FileId, name: &str) -> Option<String> {
    let file = index.files.get(file_id.idx())?;
    let unexported = name
        .chars()
        .next()
        .is_some_and(|first| first == '_' || first.is_lowercase());
    (unexported && PACKAGE_PRIVATE_LOWERCASE_LANGUAGES.contains(&file.language_id))
        .then(|| file.dir_path.clone())
}

/// How the interface type parameters `generics` appear in `sig`.
fn generic_use(sig: &MethodSig, params_dropped: bool, generics: &FxHashSet<String>) -> GenericUse {
    let bind = |types: &[String]| -> Vec<(usize, TypePattern)> {
        types
            .iter()
            .enumerate()
            .filter_map(|(position, ty)| {
                let pattern = type_pattern(ty, generics);
                pattern
                    .iter()
                    .any(|piece| matches!(piece, PatternPiece::Param(_)))
                    .then_some((position, pattern))
            })
            .collect()
    };
    GenericUse {
        bound_params: bind(&sig.param_types),
        bound_results: bind(&sig.return_types),
        params_dropped,
    }
}

/// `raw` without whitespace, save one space between two word characters (`chan T`,
/// `func(K) bool` -> `func(K)bool`), so that spellings of one type compare equal.
fn canonical_type_text(raw: &str) -> Cow<'_, str> {
    let trimmed = raw.trim();
    if !trimmed.contains(char::is_whitespace) {
        return Cow::Borrowed(trimmed);
    }
    let is_word = |ch: char| ch.is_alphanumeric() || ch == '_';
    let mut out = String::with_capacity(trimmed.len());
    let mut pending_space = false;
    for ch in trimmed.chars() {
        if ch.is_whitespace() {
            pending_space = true;
            continue;
        }
        if pending_space && is_word(ch) && out.chars().next_back().is_some_and(is_word) {
            out.push(' ');
        }
        pending_space = false;
        out.push(ch);
    }
    Cow::Owned(out)
}

/// `raw` as literal text around the type parameters `generics` it names (`map[K]V` ->
/// `map[`, `K`, `]`, `V`). A type naming none is one literal.
fn type_pattern(raw: &str, generics: &FxHashSet<String>) -> TypePattern {
    let text = canonical_type_text(raw);
    let mut pieces: TypePattern = Vec::new();
    let mut literal = String::new();
    let mut start = 0;
    let is_word = |ch: char| ch.is_alphanumeric() || ch == '_';
    // Runs of word and non-word characters, in order.
    let mut runs: Vec<&str> = Vec::new();
    for (pos, ch) in text.char_indices() {
        let next_differs = text
            .get(pos.saturating_add(ch.len_utf8())..)
            .and_then(|tail| tail.chars().next())
            .is_none_or(|next| is_word(next) != is_word(ch));
        if next_differs {
            runs.extend(text.get(start..pos.saturating_add(ch.len_utf8())));
            start = pos.saturating_add(ch.len_utf8());
        }
    }
    for run in runs {
        if generics.contains(run) {
            if !literal.is_empty() {
                pieces.push(PatternPiece::Literal(mem::take(&mut literal)));
            }
            pieces.push(PatternPiece::Param(run.to_owned()));
        } else {
            literal.push_str(run);
        }
    }
    if !literal.is_empty() {
        pieces.push(PatternPiece::Literal(literal));
    }
    pieces
}

/// Unifies the candidate type `raw` with `pattern`: what each type parameter stands for
/// (`*map[string]T` against `*T` -> `T: map[string]T`), or `None` when `raw` does not take
/// the pattern's shape. A parameter spans one bracket-balanced type, up to the next literal.
fn unify<'pat>(pattern: &'pat TypePattern, raw: &str) -> Option<Vec<(&'pat str, String)>> {
    let text = canonical_type_text(raw);
    let mut rest = text.as_ref();
    let mut captures: Vec<(&'pat str, String)> = Vec::new();
    let mut pieces = pattern.iter().peekable();
    while let Some(piece) = pieces.next() {
        match piece {
            PatternPiece::Literal(literal) => rest = rest.strip_prefix(literal.as_str())?,
            PatternPiece::Param(param) => {
                let stop = match pieces.peek() {
                    Some(PatternPiece::Literal(next)) => next.chars().next(),
                    Some(PatternPiece::Param(_)) | None => None,
                };
                let end = balanced_type_end(rest, stop)?;
                let (span, after) = rest.split_at(end);
                if span.is_empty() {
                    return None;
                }
                captures.push((param.as_str(), span.to_owned()));
                rest = after;
            }
        }
    }
    rest.is_empty().then_some(captures)
}

/// The length of the bracket-balanced prefix of `text` that ends at the first `stop`
/// character outside brackets (all of `text` when `stop` is `None`); `None` when brackets do
/// not balance or `stop` never comes.
fn balanced_type_end(text: &str, stop: Option<char>) -> Option<usize> {
    let mut depth: u32 = 0;
    for (pos, ch) in text.char_indices() {
        if depth == 0 && Some(ch) == stop {
            return Some(pos);
        }
        match ch {
            '(' | '[' | '<' | '{' => depth = depth.saturating_add(1),
            ')' | ']' | '>' | '}' => depth = depth.checked_sub(1)?,
            _ => {}
        }
    }
    (depth == 0 && stop.is_none()).then_some(text.len())
}

/// What each type parameter of a type stands for at a use (`T` -> `*Result`).
type Substitution = Vec<(String, String)>;

/// The method `name` of `type_id`, declared on it or promoted from an embedded type (up to 4
/// hops), with the type that declares it and what that type's parameters stand for at
/// `type_id` (`T` -> `*Result` through an embedded `BlobAccess[*Result]`).
fn candidate_method<'idx>(
    index: &'idx Workspace,
    type_id: TypeId,
    name: &str,
    depth: u8,
    substitution: &[(String, String)],
) -> Option<(TypeId, &'idx IndexedCallable, Substitution)> {
    if let Some(callable) = index
        .methods_of(type_id, name)
        .and_then(|cids| index.first_instance_member(cids))
    {
        return Some((type_id, callable, substitution.to_vec()));
    }
    if depth >= 4 {
        return None;
    }
    let decl = index.types.get(type_id.idx())?;
    decl.fields
        .iter()
        .filter(|field| field.name.is_none())
        .find_map(
            |field| match lookup_scoped(index, decl.file_id, &field.type_name) {
                TypeLookup::Found(bases) => bases
                    .into_iter()
                    .filter(|base| *base != type_id)
                    .find_map(|base| {
                        let inner = embed_substitution(index, base, &field.type_name, substitution);
                        candidate_method(index, base, name, depth.saturating_add(1), &inner)
                    }),
                TypeLookup::External { import_path: _ } | TypeLookup::NotFound => None,
            },
        )
}

/// What the type parameters of `base` stand for where it is embedded as `embed`
/// (`BlobAccess[*Result]` -> `T` -> `*Result`), its arguments read through `outer`. Empty
/// when the embed names no arguments or a different number of them.
fn embed_substitution(
    index: &Workspace,
    base: TypeId,
    embed: &str,
    outer: &[(String, String)],
) -> Vec<(String, String)> {
    let Some(decl) = index.types.get(base.idx()) else {
        return Vec::new();
    };
    let text = embed.trim().trim_start_matches(['*', '&']);
    let Some(args) = text
        .find(['[', '<'])
        .and_then(|open| text.get(open.saturating_add(1)..text.len().saturating_sub(1)))
        .filter(|_| text.ends_with([']', '>']))
        .map(split_top_level_commas)
    else {
        return Vec::new();
    };
    if args.len() != decl.type_params.len() {
        return Vec::new();
    }
    decl.type_params
        .iter()
        .zip(args)
        .map(|(param, arg)| {
            (
                type_param_name(param).to_owned(),
                substituted(outer, arg).to_owned(),
            )
        })
        .collect()
}

/// `raw` with a type parameter of `substitution` replaced by what it stands for.
fn substituted<'text>(substitution: &'text [(String, String)], raw: &'text str) -> &'text str {
    let trimmed = raw.trim();
    substitution
        .iter()
        .find(|(param, _)| param == trimmed)
        .map_or(raw, |(_, arg)| arg.as_str())
}

/// Languages whose methods always declare their results: an empty result list means none.
const RESULTS_DECLARED_LANGUAGES: [&str; 1] = ["go"];

/// Languages whose unqualified type names never cross a module boundary without an import
/// (Go packages, Python packages, Swift targets).
const IMPORT_SCOPED_LANGUAGES: [&str; 3] = ["go", "python", "swift"];

/// Languages whose directory is one package namespace for types even though bare calls never
/// bind across files ([`uhdiff_hir::language::Adapter::bare_call_dir_fallback`] is `false`: Java
/// has no free functions), so a sibling file's type is visible without an import.
const PACKAGE_DIR_LANGUAGES: [&str; 2] = ["java", "kotlin"];

/// What an external-looking import `import_path` binds: the workspace types `matched` in its
/// scope, else the one member type it names through its outer type's supertypes, else the
/// external import. `import ...StreamFactory.Feature` names `TokenFactory.Feature`,
/// declared in another package than `StreamFactory` (`StreamFactory extends
/// TextualFactory extends TokenFactory`).
fn matched_or_inherited(
    index: &Workspace,
    file_id: FileId,
    matched: Vec<TypeId>,
    import_path: String,
) -> TypeLookup {
    if !matched.is_empty() {
        return TypeLookup::Found(matched);
    }
    match index
        .workspace_type_member(file_id, &import_path)
        .map(|(outer, member)| index.inherited_member_type(outer, member, 0))
    {
        Some(inherited) if inherited.len() == 1 => TypeLookup::Found(inherited),
        _ => TypeLookup::External { import_path },
    }
}

/// [`Workspace::lookup_type`] without its name-only guesses across scopes.
///
/// An unqualified name the file imports from outside the workspace keeps only same-file,
/// same-directory and imported-package matches, so a third-party `Response` never binds a
/// workspace `Response` elsewhere. In [`IMPORT_SCOPED_LANGUAGES`], a match in another module
/// must also be reachable through one of the file's imports.
#[must_use]
pub fn lookup_scoped(index: &Workspace, file_id: FileId, raw: &str) -> TypeLookup {
    let lookup = index.lookup_type(file_id, raw);
    let declared_here = matches!(&lookup, TypeLookup::Found(ids) if ids.iter().any(|id| {
        index.types.get(id.idx()).is_some_and(|decl| decl.file_id == file_id)
    }));
    if !declared_here {
        let reexported = imported_module_binding(index, file_id, raw);
        if !reexported.is_empty() {
            return TypeLookup::Found(reexported);
        }
    }
    let TypeLookup::Found(ids) = lookup else {
        return lookup;
    };
    let path = clean_type_path(raw);
    let Some(file) = index.files.get(file_id.idx()) else {
        return TypeLookup::Found(ids);
    };
    if path.is_empty() || path.contains('.') {
        return TypeLookup::Found(ids);
    }
    let decl_file = |id: &TypeId| {
        let decl = index.types.get(id.idx())?;
        index.files.get(decl.file_id.idx())
    };
    let dir_visible = file.dir_visible || PACKAGE_DIR_LANGUAGES.contains(&file.language_id);
    // Same file, same directory where siblings see each other (not Python or Rust, whose
    // files are modules), or a generated message of another language (`lookup_generated`).
    let local = |id: &TypeId| {
        decl_file(id).is_some_and(|other| {
            other.id == file_id
                || dir_visible && other.dir_path == file.dir_path
                || language_family(other.language_id) != language_family(file.language_id)
        })
    };
    if let Some(import_idx) = index.find_import(file_id, &path)
        && index.import_target(file_id, import_idx) == ImportTarget::External
    {
        let import_path = file
            .imports
            .get(import_idx)
            .map_or_default(|import| import.path.clone());
        let package_dir = index.workspace_package_dir(file_id, &import_path);
        let matched: Vec<TypeId> = ids
            .into_iter()
            .filter(|id| {
                local(id)
                    || glob_imported(index, file_id, &path, *id)
                    || decl_file(id).is_some_and(|other| {
                        Some(&other.dir_path) == package_dir.as_ref()
                            || names_declaring_file(&import_path, &other.rel_path)
                    })
            })
            .collect();
        return matched_or_inherited(index, file_id, matched, import_path);
    }
    if !IMPORT_SCOPED_LANGUAGES.contains(&file.language_id) {
        return es_module_scoped(index, file_id, &path, ids, local);
    }
    let targets: Vec<(ImportTarget, &str)> = file
        .imports
        .iter()
        .enumerate()
        .map(|(import_idx, import)| {
            (
                index.import_target(file_id, import_idx),
                import.path.as_str(),
            )
        })
        .collect();
    let reachable = |id: &TypeId| {
        decl_file(id).is_some_and(|other| {
            dir_visible && other.module == file.module
                || targets.iter().any(|(target, spec)| match target {
                    ImportTarget::Dir(dir) => dir_contains(dir, &other.dir_path),
                    // A package's `__init__` re-exports the modules beside it (not those of
                    // its subpackages).
                    ImportTarget::File(init_id) => {
                        other.id == *init_id
                            || index
                                .files
                                .get(init_id.idx())
                                .is_some_and(|init| init.dir_path == other.dir_path)
                    }
                    // A module import names its target (`import _RopeModule` for
                    // `Sources/RopeModule`).
                    ImportTarget::External => other
                        .module
                        .rsplit('/')
                        .next()
                        .is_some_and(|name| name == spec.trim_start_matches('_')),
                })
        })
    };
    let kept: Vec<TypeId> = ids
        .into_iter()
        .filter(|id| local(id) || reachable(id))
        .collect();
    if kept.is_empty() {
        TypeLookup::NotFound
    } else {
        TypeLookup::Found(kept)
    }
}

/// The `ids` an unqualified `path` of `file_id` (outside [`IMPORT_SCOPED_LANGUAGES`]) can
/// name: all of them, except that a TypeScript or JavaScript ES module names only a type
/// declared in it (or `local`), in a script file whose top-level names are global (a
/// `.d.ts` without `import`/`export`), or in the file its import of `path` binds. A
/// same-named type of another module it never imports is out of scope; an import from a
/// module that only re-exports `path` keeps every candidate.
fn es_module_scoped(
    index: &Workspace,
    file_id: FileId,
    path: &str,
    ids: Vec<TypeId>,
    local: impl Fn(&TypeId) -> bool,
) -> TypeLookup {
    let es_module = index
        .files
        .get(file_id.idx())
        .is_some_and(|file| file.is_module && language_family(file.language_id) == "ts");
    if !es_module {
        return TypeLookup::Found(ids);
    }
    let imported = index
        .find_import(file_id, path)
        .map(|import_idx| index.import_target(file_id, import_idx));
    let kept: Vec<TypeId> = ids
        .iter()
        .copied()
        .filter(|id| {
            local(id)
                || index
                    .types
                    .get(id.idx())
                    .and_then(|decl| index.files.get(decl.file_id.idx()))
                    .is_some_and(|other| {
                        !other.is_module
                            || match &imported {
                                Some(ImportTarget::File(target)) => *target == other.id,
                                Some(ImportTarget::Dir(dir)) => dir_contains(dir, &other.dir_path),
                                Some(ImportTarget::External) | None => false,
                            }
                    })
        })
        .collect();
    if !kept.is_empty() {
        return TypeLookup::Found(kept);
    }
    // An import of `path` from a workspace module that does not declare it (a barrel
    // `index.ts` re-exporting it) is not followed: the candidates stay as unscoped.
    match imported {
        Some(ImportTarget::File(_) | ImportTarget::Dir(_)) => TypeLookup::Found(ids),
        Some(ImportTarget::External) | None => TypeLookup::NotFound,
    }
}

/// How many re-exporting modules an imported name is followed through.
const MAX_REEXPORT_HOPS: u8 = 4;

/// The types `raw` names through an import of `file_id` that binds a workspace module which
/// only re-exports them: `abc.SocketStream` after `from .. import abc` whose `__init__` has
/// `from ._sockets import SocketStream`, or `SocketStream` imported from that `__init__`.
/// Only the module's own chain of bindings counts, so nothing is guessed workspace-wide.
fn imported_module_binding(index: &Workspace, file_id: FileId, raw: &str) -> Vec<TypeId> {
    let path = clean_type_path(raw);
    let Some(file) = index.files.get(file_id.idx()) else {
        return Vec::new();
    };
    if !REEXPORT_LANGUAGES.contains(&file.language_id) {
        return Vec::new();
    }
    let (head, member) = match path.split_once('.') {
        Some((head, member)) => (head, Some(member)),
        None => (&*path, None),
    };
    let Some(import_idx) = index.find_import(file_id, head) else {
        return Vec::new();
    };
    let ImportTarget::File(target) = index.import_target(file_id, import_idx) else {
        return Vec::new();
    };
    if target == file_id {
        return Vec::new();
    }
    // `from m import A as B`: `B` is `m`'s `A`.
    let name = member.unwrap_or_else(|| {
        file.imports
            .get(import_idx)
            .and_then(|import| import.symbol.as_deref())
            .unwrap_or(head)
    });
    module_binding(index, target, name, MAX_REEXPORT_HOPS)
}

/// Languages whose modules re-export imported names (`from ._m import A` in a package
/// `__init__`).
const REEXPORT_LANGUAGES: [&str; 1] = ["python"];

/// The types module `target` binds to `name`: its own declaration, or what its import of
/// `name` (or, failing one, a single glob import offering it) binds, `hops` modules deep.
fn module_binding(index: &Workspace, target: FileId, name: &str, hops: u8) -> Vec<TypeId> {
    let Some(next) = hops.checked_sub(1) else {
        return Vec::new();
    };
    let TypeLookup::Found(found) = index.lookup_type(target, name) else {
        return Vec::new();
    };
    let declared: Vec<TypeId> = found
        .iter()
        .copied()
        .filter(|id| {
            index
                .types
                .get(id.idx())
                .is_some_and(|decl| decl.file_id == target)
        })
        .collect();
    if !declared.is_empty() || name.contains('.') {
        return declared;
    }
    let Some(module) = index.files.get(target.idx()) else {
        return Vec::new();
    };
    if let Some(import_idx) = index.find_import(target, name) {
        let symbol = module
            .imports
            .get(import_idx)
            .and_then(|import| import.symbol.as_deref())
            .unwrap_or(name);
        return match index.import_target(target, import_idx) {
            ImportTarget::File(source) if source != target => {
                module_binding(index, source, symbol, next)
            }
            ImportTarget::File(_) | ImportTarget::Dir(_) | ImportTarget::External => Vec::new(),
        };
    }
    let mut offered = module
        .imports
        .iter()
        .enumerate()
        .filter(|(_, import)| import.is_glob)
        .filter_map(
            |(import_idx, _)| match index.import_target(target, import_idx) {
                ImportTarget::File(source) if source != target => {
                    Some(module_binding(index, source, name, next))
                }
                ImportTarget::File(_) | ImportTarget::Dir(_) | ImportTarget::External => None,
            },
        )
        .filter(|ids| !ids.is_empty());
    match (offered.next(), offered.next()) {
        (Some(ids), None) => ids,
        (Some(_), Some(_)) | (None, _) => Vec::new(),
    }
}

/// Whether the type `id` is what an on-demand import of `file_id` (`import a.*`, `import a.B.*`)
/// brings in for `path`, a key the adapter guessed in the file's own package (`b/A` for an `A`
/// no file of `b` declares): its key read with dots is `<import>.<name>` (`a/A`, `a/B$A`).
/// Such a key travels with a synthetic import of `b.A`, which names no workspace type.
fn glob_imported(index: &Workspace, file_id: FileId, path: &str, id: TypeId) -> bool {
    let Some(name) = path
        .rsplit_once('/')
        .map(|(_, name)| name)
        .filter(|name| !name.is_empty())
    else {
        return false;
    };
    let (Some(file), Some(decl)) = (index.files.get(file_id.idx()), index.types.get(id.idx()))
    else {
        return false;
    };
    let dotted = decl.name.replace(['/', '$'], ".");
    let wanted = name.replace('$', ".");
    file.imports
        .iter()
        .filter(|import| import.is_glob)
        .any(|import| {
            dotted
                .strip_prefix(import.path.as_str())
                .and_then(|rest| rest.strip_prefix('.'))
                .is_some_and(|rest| rest == wanted)
        })
}

/// Whether the directory `path` is `dir` or lies below it (every path lies below the root).
fn dir_contains(dir: &str, path: &str) -> bool {
    dir.is_empty()
        || path
            .strip_prefix(dir)
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
}

/// Whether the import path `spec` names the file `rel_path` by its directory and stem (Java's
/// `a.b.Outer.Inner` for `.../a/b/Outer.java`).
fn names_declaring_file(spec: &str, rel_path: &str) -> bool {
    let stem = rel_path.rsplit_once('.').map_or(rel_path, |(stem, _)| stem);
    let mut tail = stem.rsplit('/');
    let (Some(name), Some(dir)) = (tail.next(), tail.next()) else {
        return false;
    };
    let wanted = format!("/{dir}/{name}/");
    format!("/{}/", spec.replace("::", "/").replace('.', "/")).contains(&wanted)
}
