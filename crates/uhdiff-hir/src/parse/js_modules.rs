//! TypeScript / JavaScript module specifier mapping declared by workspace manifests.
//!
//! A bare specifier (`@app/core`, `zustand/vanilla`, `#utils`) names a workspace file when a
//! manifest maps it there. [`JsModules`] holds what the walk read of those manifests
//! (`package.json`, `pnpm-workspace.yaml`, `tsconfig*.json`, `jsconfig*.json`) and
//! [`JsModules::resolve`] answers, in this order of authority (the order TypeScript's
//! resolver and Node.js apply them):
//!
//! 1. Node.js subpath imports (`#x`): the `imports` field of the nearest `package.json`.
//! 2. `compilerOptions.paths` of the nearest `tsconfig.json` / `jsconfig.json` (with its
//!    `extends` chain; `references` are not followed), resolved against `baseUrl` when one is
//!    set, else against the directory of the config declaring `paths`; then `baseUrl` itself
//!    for a specifier no pattern maps.
//! 3. The package the importing file belongs to (self-reference, when its `package.json`
//!    has `exports`) and the workspace's own packages (`workspaces` of a `package.json`,
//!    `packages` of a `pnpm-workspace.yaml`), by `name`: the subpath through `exports`
//!    (conditions in [`CONDITION_ORDER`]), else `source` / `module` / `main` / `types`.
//!
//! A target that is a build output not in the tree (`dist/index.js`) stands for its source
//! twin: the first path segment below the package that is a build directory ([`BUILD_DIRS`])
//! becomes `src`, and an emitted extension (`.js`, `.mjs`, `.d.ts`, ..) the source extensions
//! it is compiled from (`.ts`, `.tsx`, ..). The caller tries the candidates in order and takes
//! the first workspace file. Manifests are read with a tolerant JSONC reader (comments,
//! trailing commas); a manifest that does not parse maps nothing.

use alloc::collections::{BTreeMap, BTreeSet};
use core::iter;
use core::str;

/// `compilerOptions.paths` in force with the path of the config declaring them.
type DeclaredPaths<'config> = (String, &'config [(String, Vec<String>)]);

/// Whether a file called `name` is a manifest [`JsModules`] reads.
#[must_use]
pub fn is_js_manifest_name(name: &str) -> bool {
    name == "package.json"
        || name == "pnpm-workspace.yaml"
        || ((name.starts_with("tsconfig") || name.starts_with("jsconfig"))
            && name.rsplit_once('.').is_some_and(|(_, ext)| ext == "json"))
}

/// `exports` / `imports` conditions, most preferred first.
///
/// `source` names the source file itself; `types` names the declaration file whose source
/// twin declares the API; `import`, `module` and `default` name the ES module build, whose
/// twin is the same source; the runtime-specific ones come last. Conditions not listed
/// follow in document order.
pub const CONDITION_ORDER: &[&str] = &[
    "source",
    "types",
    "typings",
    "import",
    "module",
    "default",
    "require",
    "node",
    "browser",
    "development",
    "production",
];

/// Directory names a package's build output is written to, replaced by `src` to find the
/// source twin of a target that is not in the tree.
pub const BUILD_DIRS: &[&str] = &["dist", "build", "lib", "out", "esm", "cjs", "es", "types"];

/// Top-level `package.json` fields naming the package's entry file, most preferred first
/// (`source` is the source entry several bundlers read).
const ENTRY_FIELDS: &[&str] = &["source", "module", "main", "types", "typings"];

/// Extensions tried, in order, for an extensionless module path.
const MODULE_EXTS: &[&str] = &["ts", "tsx", "mts", "cts", "js", "jsx", "mjs", "cjs"];

/// Deepest JSON nesting the reader follows.
const MAX_JSON_DEPTH: u32 = 64;

/// Longest `extends` chain followed.
const MAX_EXTENDS: usize = 8;

/// A JSON value as the tolerant reader keeps it.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Json {
    /// A string.
    Str(String),
    /// An array.
    Arr(Vec<Self>),
    /// An object, its members in document order.
    Obj(Vec<(String, Self)>),
    /// A number, `true`, `false` or `null`: nothing a mapping uses.
    Other,
}

impl Json {
    /// The member `key` of an object.
    fn get(&self, key: &str) -> Option<&Self> {
        match self {
            Self::Obj(members) => members
                .iter()
                .find(|(name, _)| name == key)
                .map(|(_, value)| value),
            Self::Str(_) | Self::Arr(_) | Self::Other => None,
        }
    }

    /// The string this value is.
    fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(text) => Some(text),
            Self::Arr(_) | Self::Obj(_) | Self::Other => None,
        }
    }

    /// The strings of an array (or the one string).
    fn strings(&self) -> Vec<String> {
        match self {
            Self::Str(text) => vec![text.clone()],
            Self::Arr(items) => items
                .iter()
                .filter_map(|item| item.as_str().map(str::to_owned))
                .collect(),
            Self::Obj(_) | Self::Other => Vec::new(),
        }
    }
}

/// What a `tsconfig.json` / `jsconfig.json` says about module resolution.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct TsConfig {
    /// `extends`, as written (one or several).
    extends: Vec<String>,
    /// `compilerOptions.baseUrl`, as written.
    base_url: Option<String>,
    /// `compilerOptions.paths`, in document order, when declared.
    paths: Option<Vec<(String, Vec<String>)>>,
    /// `compilerOptions.outDir`, as written.
    out_dir: Option<String>,
    /// `compilerOptions.rootDir`, as written; else a lone glob-free `include` entry.
    root_dir: Option<String>,
}

/// What a `package.json` says about the module names it answers to.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
struct Package {
    /// `name`.
    name: Option<String>,
    /// `exports`.
    exports: Option<Json>,
    /// `imports` (Node.js `#` subpath imports).
    imports: Option<Json>,
    /// The entry fields ([`ENTRY_FIELDS`]) that are set, in that order.
    entries: Vec<String>,
}

/// How [`JsModules::resolve`] maps a specifier.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub enum JsResolution {
    /// No manifest maps it: a relative specifier, or a package that is not the workspace's.
    Unmapped,
    /// A manifest maps it: the repo-relative files it may be, most preferred first, and,
    /// when a mapping claims the specifier for the workspace, that mapping described for a
    /// reader (`tsconfig.json "paths" "@app/*"`).
    Mapped {
        /// Candidate files, most preferred first.
        candidates: Vec<String>,
        /// The mapping that claims the specifier, or `None` when only `baseUrl` reached it.
        mapping: Option<String>,
    },
}

/// The workspace's module-mapping manifests ([`is_js_manifest_name`]), as read.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct JsModules {
    /// Every recorded manifest's text by repo-relative path (what a cache stores).
    sources: BTreeMap<String, String>,
    /// Parsed `tsconfig*.json` / `jsconfig*.json` by repo-relative path.
    configs: BTreeMap<String, TsConfig>,
    /// Parsed `package.json` by repo-relative directory (`""` for the root).
    packages: BTreeMap<String, Package>,
    /// Workspace member globs by the directory of the manifest declaring them.
    workspaces: BTreeMap<String, Vec<String>>,
}

impl JsModules {
    /// Records the manifest at `rel_path` with text `content`; a file [`is_js_manifest_name`]
    /// does not name, or one that does not parse, is kept for its text only.
    pub fn record(&mut self, rel_path: &str, content: &str) {
        drop(self.sources.insert(rel_path.to_owned(), content.to_owned()));
        let (dir, name) = split_dir(rel_path);
        if name == "pnpm-workspace.yaml" {
            let globs = parse_pnpm_packages(content);
            if !globs.is_empty() {
                self.workspaces
                    .entry(dir.to_owned())
                    .or_default()
                    .extend(globs);
            }
            return;
        }
        let Some(json) = parse_jsonc(content) else {
            return;
        };
        if name == "package.json" {
            let workspaces = json.get("workspaces").map_or_else(Vec::new, |value| {
                value
                    .get("packages")
                    .map_or_else(|| value.strings(), Json::strings)
            });
            if !workspaces.is_empty() {
                self.workspaces
                    .entry(dir.to_owned())
                    .or_default()
                    .extend(workspaces);
            }
            let package = Package {
                name: json.get("name").and_then(Json::as_str).map(str::to_owned),
                exports: json.get("exports").cloned(),
                imports: json.get("imports").cloned(),
                entries: ENTRY_FIELDS
                    .iter()
                    .filter_map(|field| json.get(field).and_then(Json::as_str))
                    .map(str::to_owned)
                    .collect(),
            };
            drop(self.packages.insert(dir.to_owned(), package));
        } else if is_js_manifest_name(name) {
            let options = json.get("compilerOptions");
            let config = TsConfig {
                extends: json.get("extends").map_or_else(Vec::new, Json::strings),
                base_url: options
                    .and_then(|opts| opts.get("baseUrl"))
                    .and_then(Json::as_str)
                    .map(str::to_owned),
                paths: options
                    .and_then(|opts| opts.get("paths"))
                    .map(|paths| match paths {
                        Json::Obj(members) => members
                            .iter()
                            .map(|(key, value)| (key.clone(), value.strings()))
                            .collect(),
                        Json::Str(_) | Json::Arr(_) | Json::Other => Vec::new(),
                    }),
                out_dir: options
                    .and_then(|opts| opts.get("outDir"))
                    .and_then(Json::as_str)
                    .map(str::to_owned),
                root_dir: options
                    .and_then(|opts| opts.get("rootDir"))
                    .and_then(Json::as_str)
                    .map(str::to_owned)
                    .or_else(|| {
                        let include = json.get("include").map_or_else(Vec::new, Json::strings);
                        match include.as_slice() {
                            [only] if !only.contains('*') => Some(only.clone()),
                            _ => None,
                        }
                    }),
            };
            drop(self.configs.insert(rel_path.to_owned(), config));
        } else {
            // Not a manifest this reads.
        }
    }

    /// Whether no manifest was recorded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.sources.is_empty()
    }

    /// Every recorded manifest, `(repo-relative path, text)`, sorted by path.
    pub fn sources(&self) -> impl Iterator<Item = (&str, &str)> {
        self.sources
            .iter()
            .map(|(path, text)| (path.as_str(), text.as_str()))
    }

    /// How the bare specifier `spec`, written in the file `importer` (repo-relative), maps
    /// to workspace files (see the module documentation).
    #[must_use]
    pub fn resolve(&self, importer: &str, spec: &str) -> JsResolution {
        if self.packages.is_empty() && self.configs.is_empty() {
            return JsResolution::Unmapped;
        }
        if spec.is_empty() || spec.starts_with('.') || spec.starts_with('/') {
            return JsResolution::Unmapped;
        }
        let (importer_dir, _) = split_dir(importer);
        let mut candidates = Vec::new();
        let mut mapping = None;
        if spec.starts_with('#') {
            if let Some((dir, package)) = self.nearest_package(importer_dir)
                && let Some(imports) = &package.imports
            {
                for target in subpath_targets(imports, spec) {
                    if target.starts_with("./") {
                        push_file_candidates(&mut candidates, dir, &target);
                    }
                }
                mapping = Some(format!(
                    "package.json \"imports\" of {}",
                    manifest_path(dir, "package.json")
                ));
            }
        } else {
            self.config_candidates(importer_dir, spec, &mut candidates, &mut mapping);
            self.package_candidates(importer_dir, spec, &mut candidates, &mut mapping);
        }
        if candidates.is_empty() && mapping.is_none() {
            return JsResolution::Unmapped;
        }
        let mut seen = BTreeSet::new();
        candidates.retain(|path| seen.insert(path.clone()));
        JsResolution::Mapped {
            candidates,
            mapping,
        }
    }

    /// Adds the candidates the nearest `tsconfig.json` / `jsconfig.json` of `importer_dir`
    /// gives `spec`: its `paths` (a match other than the catch-all `*` claims the specifier
    /// in `mapping`), then its `baseUrl`.
    fn config_candidates(
        &self,
        importer_dir: &str,
        spec: &str,
        candidates: &mut Vec<String>,
        mapping: &mut Option<String>,
    ) {
        let Some(config_path) = self.nearest_config(importer_dir) else {
            return;
        };
        let (paths, base_url) = self.effective_options(config_path);
        if let Some((declaring, declared)) = paths {
            let (paths_dir, _) = split_dir(&declaring);
            let root = base_url.clone().unwrap_or_else(|| paths_dir.to_owned());
            if let Some((key, star)) =
                match_pattern(declared.iter().map(|(key, _)| key.as_str()), spec)
            {
                for (pattern, targets) in declared {
                    if pattern != key {
                        continue;
                    }
                    for target in targets {
                        let substituted = target.replacen('*', star, 1);
                        if substituted.contains("node_modules/") {
                            continue;
                        }
                        push_file_candidates(candidates, &root, &substituted);
                    }
                }
                if key != "*" && mapping.is_none() {
                    *mapping = Some(format!("{declaring} \"paths\" \"{key}\""));
                }
            }
        }
        if let Some(base) = base_url {
            push_file_candidates(candidates, &base, spec);
        }
    }

    /// Adds the candidates of the workspace package `spec` names (the importing file's own
    /// package, then a workspace member), claiming it in `mapping`.
    fn package_candidates(
        &self,
        importer_dir: &str,
        spec: &str,
        candidates: &mut Vec<String>,
        mapping: &mut Option<String>,
    ) {
        let (name, subpath) = split_package_spec(spec);
        let own = self.nearest_package(importer_dir).filter(|(_, package)| {
            package.exports.is_some() && package.name.as_deref() == Some(name)
        });
        let Some((dir, package)) = own.or_else(|| self.workspace_package(importer_dir, name))
        else {
            return;
        };
        let key = subpath.map_or_else(|| ".".to_owned(), |sub| format!("./{sub}"));
        let targets = match &package.exports {
            Some(exports) if is_subpath_map(exports) => subpath_targets(exports, &key),
            Some(exports) if key == "." => condition_targets(exports),
            Some(_) => Vec::new(),
            None if key == "." => package.entries.clone(),
            None => vec![key.clone()],
        };
        let twins = self.build_twins(dir);
        let push = |found: &mut Vec<String>, target: &str| {
            // A build file of a package config's `outDir` is its `rootDir` source twin.
            if let Some(joined) = join_path(dir, target) {
                for (out, root) in &twins {
                    if let Some(rest) = joined
                        .strip_prefix(out.as_str())
                        .and_then(|rest| rest.strip_prefix('/'))
                    {
                        push_module_files(found, &manifest_path(root, rest));
                    }
                }
            }
            push_file_candidates(found, dir, target);
        };
        for target in &targets {
            if target.starts_with("./") || !target.starts_with('.') {
                push(candidates, target);
            }
        }
        // `source` names the source entry even where `exports` only names build files.
        if key == "." && package.exports.is_some() {
            for entry in &package.entries {
                push(candidates, entry);
            }
        }
        if key == "." {
            push_file_candidates(candidates, dir, "./index");
            push_file_candidates(candidates, dir, "./src/index");
        }
        if mapping.is_none() {
            *mapping = Some(format!(
                "workspace package \"{name}\" ({})",
                manifest_path(dir, "package.json")
            ));
        }
    }

    /// `(outDir, rootDir)`, repo-relative, of every `tsconfig*.json` / `jsconfig*.json` in
    /// the package directory `dir` that sets both (`rootDir` through its `extends` chain
    /// too), sorted: what the package's build emits from where.
    fn build_twins(&self, dir: &str) -> Vec<(String, String)> {
        let mut twins = Vec::new();
        for (path, config) in &self.configs {
            let (config_dir, _) = split_dir(path);
            if config_dir != dir {
                continue;
            }
            let Some(out) = config
                .out_dir
                .as_deref()
                .and_then(|out| join_path(dir, out))
            else {
                continue;
            };
            let root = config
                .root_dir
                .as_deref()
                .and_then(|root| join_path(dir, root))
                .or_else(|| {
                    config
                        .extends
                        .iter()
                        .filter_map(|parent| self.extended_config(dir, parent))
                        .find_map(|parent| {
                            let (parent_dir, _) = split_dir(&parent);
                            let inherited = self.configs.get(&parent)?.root_dir.as_deref()?;
                            join_path(parent_dir, inherited)
                        })
                });
            if let Some(source_root) = root
                && source_root != out
            {
                twins.push((out, source_root));
            }
        }
        twins.sort();
        twins.dedup();
        twins
    }

    /// The nearest `package.json` at or above `dir`, with its directory.
    fn nearest_package<'this>(
        &'this self,
        dir: &'this str,
    ) -> Option<(&'this str, &'this Package)> {
        ancestors(dir).find_map(|candidate| {
            self.packages
                .get_key_value(candidate)
                .map(|(key, package)| (key.as_str(), package))
        })
    }

    /// The nearest `tsconfig.json` (then `jsconfig.json`) at or above `dir`.
    fn nearest_config<'this>(&'this self, dir: &'this str) -> Option<&'this str> {
        ancestors(dir).find_map(|candidate| {
            ["tsconfig.json", "jsconfig.json"].iter().find_map(|name| {
                self.configs
                    .get_key_value(&manifest_path(candidate, name))
                    .map(|(key, _)| key.as_str())
            })
        })
    }

    /// `(paths with the path of the config declaring them, baseUrl as a repo-relative
    /// directory)` in force for the config at `config_path`, through its `extends` chain:
    /// each option from the nearest config in the chain that sets it.
    fn effective_options(&self, config_path: &str) -> (Option<DeclaredPaths<'_>>, Option<String>) {
        let mut paths = None;
        let mut base_url = None;
        let mut current = Some(config_path.to_owned());
        let mut visited = Vec::new();
        while let Some(path) = current.take() {
            if visited.contains(&path) || visited.len() >= MAX_EXTENDS {
                break;
            }
            let Some(config) = self.configs.get(&path) else {
                break;
            };
            let (dir, _) = split_dir(&path);
            if paths.is_none()
                && let Some(declared) = &config.paths
            {
                paths = Some((path.clone(), declared.as_slice()));
            }
            if base_url.is_none()
                && let Some(base) = &config.base_url
            {
                base_url = join_path(dir, base);
            }
            current = config
                .extends
                .iter()
                .find_map(|parent| self.extended_config(dir, parent));
            visited.push(path);
        }
        (paths, base_url)
    }

    /// The recorded config an `extends` entry written in a config of `dir` names: a relative
    /// path (with or without `.json`); a package's config is not in the tree.
    fn extended_config(&self, dir: &str, parent: &str) -> Option<String> {
        if !parent.starts_with('.') {
            return None;
        }
        let joined = join_path(dir, parent)?;
        [
            joined.clone(),
            format!("{joined}.json"),
            manifest_path(&joined, "tsconfig.json"),
        ]
        .into_iter()
        .find(|path| self.configs.contains_key(path))
    }

    /// The workspace member package called `name` of a workspace enclosing `importer_dir`.
    fn workspace_package<'this>(
        &'this self,
        importer_dir: &str,
        name: &str,
    ) -> Option<(&'this str, &'this Package)> {
        self.workspaces
            .iter()
            .filter(|(root, _)| is_within(importer_dir, root))
            .find_map(|(root, globs)| {
                self.packages.iter().find_map(|(dir, package)| {
                    (package.name.as_deref() == Some(name)
                        && is_within(dir, root)
                        && (dir == root || is_member(relative_to(dir, root), globs)))
                    .then_some((dir.as_str(), package))
                })
            })
    }
}

/// `(directory, file name)` of a repo-relative path (`""` for a root file's directory).
fn split_dir(rel_path: &str) -> (&str, &str) {
    rel_path.rsplit_once('/').unwrap_or(("", rel_path))
}

/// `dir/name`, or `name` for the root.
fn manifest_path(dir: &str, name: &str) -> String {
    if dir.is_empty() {
        name.to_owned()
    } else {
        format!("{dir}/{name}")
    }
}

/// `dir` and each directory above it, up to the root (`""`).
fn ancestors(dir: &str) -> impl Iterator<Item = &str> {
    let mut next = Some(dir);
    iter::from_fn(move || {
        let current = next?;
        next = if current.is_empty() {
            None
        } else {
            Some(current.rsplit_once('/').map_or("", |(parent, _)| parent))
        };
        Some(current)
    })
}

/// Whether `path` is `root` or below it.
fn is_within(path: &str, root: &str) -> bool {
    root.is_empty()
        || path == root
        || path
            .strip_prefix(root)
            .is_some_and(|rest| rest.starts_with('/'))
}

/// `path` relative to its ancestor `root`.
fn relative_to<'path>(path: &'path str, root: &str) -> &'path str {
    if root.is_empty() {
        return path;
    }
    if path == root {
        return "";
    }
    path.strip_prefix(root)
        .and_then(|rest| rest.strip_prefix('/'))
        .unwrap_or(path)
}

/// Joins `rel` (`./a`, `../b`, `c`) to the repo-relative directory `dir`; `None` when it
/// leaves the repository.
fn join_path(dir: &str, rel: &str) -> Option<String> {
    let mut parts: Vec<&str> = dir.split('/').filter(|part| !part.is_empty()).collect();
    for segment in rel.split('/') {
        match segment {
            "" | "." => {}
            ".." => {
                let _: &str = parts.pop()?;
            }
            other => parts.push(other),
        }
    }
    Some(parts.join("/"))
}

/// `(package name, subpath)` of a bare specifier (`@a/b/c` is `("@a/b", Some("c"))`).
fn split_package_spec(spec: &str) -> (&str, Option<&str>) {
    let name_end = if spec.starts_with('@') {
        spec.match_indices('/').nth(1).map(|(at, _)| at)
    } else {
        spec.find('/')
    };
    name_end.map_or((spec, None), |at| {
        (
            spec.get(..at).unwrap_or(spec),
            spec.get(at.saturating_add(1)..)
                .filter(|sub| !sub.is_empty()),
        )
    })
}

/// The key of `keys` that `spec` matches, with what its `*` stands for: an exact key, else
/// the pattern (one `*`) with the longest prefix, as TypeScript and Node.js choose.
fn match_pattern<'key, 'spec>(
    keys: impl Iterator<Item = &'key str>,
    spec: &'spec str,
) -> Option<(&'key str, &'spec str)> {
    let mut best: Option<(&str, &str)> = None;
    for key in keys {
        if key == spec {
            return Some((key, ""));
        }
        let Some((prefix, suffix)) = key.split_once('*') else {
            continue;
        };
        if spec.len() < prefix.len().saturating_add(suffix.len())
            || !spec.starts_with(prefix)
            || !spec.ends_with(suffix)
        {
            continue;
        }
        let Some(star) = spec.get(prefix.len()..spec.len().saturating_sub(suffix.len())) else {
            continue;
        };
        if best.is_none_or(|(prior, _)| prior.find('*').is_some_and(|at| at < prefix.len())) {
            best = Some((key, star));
        }
    }
    best
}

/// Whether an `exports` / `imports` value is a map of subpaths (keys `.`, `./x`, `#x`)
/// rather than conditions or a single target.
fn is_subpath_map(value: &Json) -> bool {
    match value {
        Json::Obj(members) => members
            .iter()
            .any(|(key, _)| key.starts_with('.') || key.starts_with('#')),
        Json::Str(_) | Json::Arr(_) | Json::Other => false,
    }
}

/// The targets of `key` in a subpath map, `*` substituted, conditions in preference order.
fn subpath_targets(map: &Json, key: &str) -> Vec<String> {
    let Json::Obj(members) = map else {
        return Vec::new();
    };
    let Some((pattern, star)) = match_pattern(members.iter().map(|(name, _)| name.as_str()), key)
    else {
        return Vec::new();
    };
    members
        .iter()
        .filter(|(name, _)| name == pattern)
        .flat_map(|(_, value)| condition_targets(value))
        .map(|target| target.replace('*', star))
        .collect()
}

/// The targets of an `exports` value: a string, the first usable of an array, or a
/// conditions object's values in [`CONDITION_ORDER`] then document order.
fn condition_targets(value: &Json) -> Vec<String> {
    let mut out = Vec::new();
    collect_condition_targets(value, 0, &mut out);
    out
}

/// [`condition_targets`] into `out`, at nesting `depth`.
fn collect_condition_targets(value: &Json, depth: u32, out: &mut Vec<String>) {
    if depth > MAX_JSON_DEPTH {
        return;
    }
    let next = depth.saturating_add(1);
    match value {
        Json::Str(target) => out.push(target.clone()),
        Json::Arr(items) => {
            for item in items {
                collect_condition_targets(item, next, out);
            }
        }
        Json::Obj(members) => {
            for condition in CONDITION_ORDER {
                for (name, inner) in members {
                    if name == condition {
                        collect_condition_targets(inner, next, out);
                    }
                }
            }
            for (name, inner) in members {
                if !CONDITION_ORDER.contains(&name.as_str()) {
                    collect_condition_targets(inner, next, out);
                }
            }
        }
        Json::Other => {}
    }
}

/// Replaces the first [`BUILD_DIRS`] directory segment of `joined` (below the shared
/// ancestor with `dir`) with `"src"`, unless a `"src"` or `"source"` directory already
/// precedes it there.
fn build_twin_path(dir: &str, joined: &str) -> Option<String> {
    let dir_segs: Vec<&str> = dir.split('/').filter(|seg| !seg.is_empty()).collect();
    let mut joined_segs: Vec<&str> = joined.split('/').filter(|seg| !seg.is_empty()).collect();
    let common = dir_segs
        .iter()
        .zip(joined_segs.iter())
        .take_while(|(left, right)| left == right)
        .count();
    let below = joined_segs.get(common..)?;
    let offset = below
        .iter()
        .position(|segment| BUILD_DIRS.contains(segment))?;
    let build_idx = common.saturating_add(offset);
    if joined_segs.len() <= build_idx.saturating_add(1) {
        return None;
    }
    if below
        .get(..offset)
        .is_some_and(|prefix| prefix.iter().any(|seg| matches!(*seg, "src" | "source")))
    {
        return None;
    }
    let slot = joined_segs.get_mut(build_idx)?;
    *slot = "src";
    Some(joined_segs.join("/"))
}

/// Adds the files the module path `target` (relative to the repo-relative directory `dir`)
/// may be: its build-output source twin ([`BUILD_DIRS`]) first, then itself or its source
/// extensions.
fn push_file_candidates(out: &mut Vec<String>, dir: &str, target: &str) {
    let Some(joined) = join_path(dir, target) else {
        return;
    };
    if let Some(twin) = build_twin_path(dir, &joined) {
        push_module_files(out, &twin);
    }
    push_module_files(out, &joined);
}

/// Adds the files the module path `path` may be: for an emitted extension (`.js`,
/// `.d.ts`, ..) its source extensions first, then the path itself; for an extensionless
/// path each module extension, then `index` files below it.
fn push_module_files(out: &mut Vec<String>, path: &str) {
    for (emitted, sources) in [
        (".d.ts", &["ts", "tsx", "js"][..]),
        (".d.mts", &["mts", "ts"][..]),
        (".d.cts", &["cts", "ts"][..]),
        (".js", &["ts", "tsx", "js", "jsx"][..]),
        (".jsx", &["tsx", "jsx"][..]),
        (".mjs", &["mts", "ts", "mjs"][..]),
        (".cjs", &["cts", "ts", "cjs"][..]),
    ] {
        if let Some(stem) = path.strip_suffix(emitted) {
            out.extend(sources.iter().map(|ext| format!("{stem}.{ext}")));
            out.push(path.to_owned());
            return;
        }
    }
    if [".ts", ".tsx", ".mts", ".cts"]
        .iter()
        .any(|ext| path.ends_with(ext))
    {
        out.push(path.to_owned());
        return;
    }
    out.extend(MODULE_EXTS.iter().map(|ext| format!("{path}.{ext}")));
    let prefix = if path.is_empty() {
        String::new()
    } else {
        format!("{path}/")
    };
    out.extend(MODULE_EXTS.iter().map(|ext| format!("{prefix}index.{ext}")));
}

/// Whether the package directory `rel` (relative to its workspace root) is a member by the
/// workspace `globs`: some glob matches it and no `!` glob does.
fn is_member(rel: &str, globs: &[String]) -> bool {
    let mut included = false;
    for glob in globs {
        if let Some(negated) = glob.strip_prefix('!') {
            if glob_matches(trim_glob(negated), rel) {
                return false;
            }
        } else if glob_matches(trim_glob(glob), rel) {
            included = true;
        } else {
            // Another glob.
        }
    }
    included
}

/// A workspace glob without a leading `./` or trailing `/`.
fn trim_glob(glob: &str) -> &str {
    glob.trim().trim_start_matches("./").trim_end_matches('/')
}

/// Whether the directory glob `glob` (`packages/*`, `apps/**`, `!**/test/**`) matches the
/// relative directory `path`.
fn glob_matches(glob: &str, path: &str) -> bool {
    let pattern: Vec<&str> = glob.split('/').filter(|part| !part.is_empty()).collect();
    let segments: Vec<&str> = path.split('/').filter(|part| !part.is_empty()).collect();
    segments_match(&pattern, &segments)
}

/// [`glob_matches`] over split segments: `**` matches any number of segments.
fn segments_match(pattern: &[&str], segments: &[&str]) -> bool {
    match pattern.split_first() {
        None => segments.is_empty(),
        Some((&"**", rest)) => (0..=segments.len()).any(|skip| {
            segments
                .get(skip..)
                .is_some_and(|tail| segments_match(rest, tail))
        }),
        Some((head, rest)) => segments.split_first().is_some_and(|(first, tail)| {
            wildcard_matches(head, first) && segments_match(rest, tail)
        }),
    }
}

/// Whether one path segment matches a glob segment with `*` wildcards.
fn wildcard_matches(pattern: &str, text: &str) -> bool {
    let Some((head, rest)) = pattern.split_once('*') else {
        return pattern == text;
    };
    let Some(after) = text.strip_prefix(head) else {
        return false;
    };
    if rest.is_empty() {
        return true;
    }
    after
        .char_indices()
        .map(|(at, _)| at)
        .chain(iter::once(after.len()))
        .any(|at| {
            after
                .get(at..)
                .is_some_and(|tail| wildcard_matches(rest, tail))
        })
}

/// The `packages:` globs of a `pnpm-workspace.yaml` (a block list or a flow list).
fn parse_pnpm_packages(content: &str) -> Vec<String> {
    let mut globs = Vec::new();
    let mut in_packages = false;
    for raw in content.lines() {
        let line = raw.split(" #").next().unwrap_or(raw).trim_end();
        if line.trim_start().starts_with('#') || line.trim().is_empty() {
            continue;
        }
        let indented = line.starts_with([' ', '\t']);
        if !indented && !line.starts_with('-') {
            in_packages = false;
            if let Some(rest) = line.strip_prefix("packages:") {
                let flow = rest.trim();
                if let Some(inner) = flow
                    .strip_prefix('[')
                    .and_then(|list| list.strip_suffix(']'))
                {
                    globs.extend(
                        inner
                            .split(',')
                            .map(unquote)
                            .filter(|glob| !glob.is_empty()),
                    );
                } else {
                    in_packages = flow.is_empty();
                }
            }
            continue;
        }
        if in_packages && let Some(item) = line.trim_start().strip_prefix('-') {
            let glob = unquote(item);
            if !glob.is_empty() {
                globs.push(glob);
            }
        }
    }
    globs
}

/// A YAML scalar without surrounding whitespace and quotes.
fn unquote(raw: &str) -> String {
    raw.trim().trim_matches(['"', '\'']).to_owned()
}

/// Parses JSON with comments and trailing commas (`tsconfig.json`); `None` when it is not.
fn parse_jsonc(text: &str) -> Option<Json> {
    let mut reader = JsonReader {
        bytes: text.as_bytes(),
        pos: 0,
    };
    let value = reader.value(0)?;
    reader.skip_blank();
    (reader.pos >= reader.bytes.len()).then_some(value)
}

/// Cursor of [`parse_jsonc`].
struct JsonReader<'text> {
    /// The text.
    bytes: &'text [u8],
    /// Next byte to read.
    pos: usize,
}

impl JsonReader<'_> {
    /// The byte at the cursor.
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    /// Moves past `count` bytes.
    const fn advance(&mut self, count: usize) {
        self.pos = self.pos.saturating_add(count);
    }

    /// Skips whitespace and `//` / `/* */` comments.
    fn skip_blank(&mut self) {
        loop {
            match (
                self.peek(),
                self.bytes.get(self.pos.saturating_add(1)).copied(),
            ) {
                (Some(b' ' | b'\t' | b'\n' | b'\r'), _) => self.advance(1),
                (Some(b'/'), Some(b'/')) => {
                    while self.peek().is_some_and(|byte| byte != b'\n') {
                        self.advance(1);
                    }
                }
                (Some(b'/'), Some(b'*')) => {
                    self.advance(2);
                    while self.peek().is_some()
                        && !(self.peek() == Some(b'*')
                            && self.bytes.get(self.pos.saturating_add(1)) == Some(&b'/'))
                    {
                        self.advance(1);
                    }
                    self.advance(2);
                }
                _ => return,
            }
        }
    }

    /// Reads one value at nesting `depth`.
    fn value(&mut self, depth: u32) -> Option<Json> {
        if depth > MAX_JSON_DEPTH {
            return None;
        }
        self.skip_blank();
        match self.peek()? {
            b'{' => self.object(depth),
            b'[' => self.array(depth),
            b'"' => self.string().map(Json::Str),
            _ => {
                let start = self.pos;
                while self.peek().is_some_and(|byte| {
                    byte.is_ascii_alphanumeric() || matches!(byte, b'-' | b'+' | b'.')
                }) {
                    self.advance(1);
                }
                (self.pos > start).then_some(Json::Other)
            }
        }
    }

    /// Reads an object (the cursor is on `{`).
    fn object(&mut self, depth: u32) -> Option<Json> {
        self.advance(1);
        let mut members = Vec::new();
        loop {
            self.skip_blank();
            match self.peek()? {
                b'}' => {
                    self.advance(1);
                    return Some(Json::Obj(members));
                }
                b',' => self.advance(1),
                b'"' => {
                    let key = self.string()?;
                    self.skip_blank();
                    if self.peek()? != b':' {
                        return None;
                    }
                    self.advance(1);
                    let value = self.value(depth.saturating_add(1))?;
                    members.push((key, value));
                }
                _ => return None,
            }
        }
    }

    /// Reads an array (the cursor is on `[`).
    fn array(&mut self, depth: u32) -> Option<Json> {
        self.advance(1);
        let mut items = Vec::new();
        loop {
            self.skip_blank();
            match self.peek()? {
                b']' => {
                    self.advance(1);
                    return Some(Json::Arr(items));
                }
                b',' => self.advance(1),
                _ => items.push(self.value(depth.saturating_add(1))?),
            }
        }
    }

    /// Reads a string (the cursor is on `"`), decoding escapes.
    fn string(&mut self) -> Option<String> {
        self.advance(1);
        let mut out = Vec::new();
        loop {
            let byte = self.peek()?;
            self.advance(1);
            match byte {
                b'"' => return String::from_utf8(out).ok(),
                b'\\' => {
                    let escaped = self.peek()?;
                    self.advance(1);
                    match escaped {
                        b'n' => out.push(b'\n'),
                        b't' => out.push(b'\t'),
                        b'r' => out.push(b'\r'),
                        b'b' => out.push(0x08),
                        b'f' => out.push(0x0c),
                        b'u' => {
                            let hex = self.bytes.get(self.pos..self.pos.saturating_add(4))?;
                            let code = u32::from_str_radix(str::from_utf8(hex).ok()?, 16).ok()?;
                            self.advance(4);
                            let ch = char::from_u32(code).unwrap_or('\u{fffd}');
                            let mut buf = [0_u8; 4];
                            out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                        }
                        other => out.push(other),
                    }
                }
                other => out.push(other),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{JsModules, JsResolution, glob_matches, parse_jsonc, parse_pnpm_packages};

    /// The candidates `resolve` gives, or `None` when unmapped.
    fn mapped(
        modules: &JsModules,
        importer: &str,
        spec: &str,
    ) -> Option<(Vec<String>, Option<String>)> {
        match modules.resolve(importer, spec) {
            JsResolution::Unmapped => None,
            JsResolution::Mapped {
                candidates,
                mapping,
            } => Some((candidates, mapping)),
        }
    }

    #[test]
    fn reads_jsonc_with_comments_and_trailing_commas() {
        let json = parse_jsonc("{ // c\n \"a\": [\"x\", /* y */ \"z\",], \"b\": {\"c\": 1,}, }")
            .expect("tolerant JSONC parses");
        assert_eq!(
            json.get("a").map(super::Json::strings),
            Some(vec!["x".to_owned(), "z".to_owned()])
        );
        assert!(parse_jsonc("{\"a\": }").is_none());
    }

    #[test]
    fn pnpm_globs_and_workspace_membership() {
        let globs = parse_pnpm_packages(
            "packages:\n  # all\n  - \"packages/*\"\n  - 'docs/**'\n  - \"!**/test/**\"\nallowBuilds:\n  x: true\n",
        );
        assert_eq!(globs, ["packages/*", "docs/**", "!**/test/**"]);
        assert!(super::is_member("packages/core", &globs));
        assert!(super::is_member("docs/a/b", &globs));
        assert!(!super::is_member("docs/test/x", &globs));
        assert!(!super::is_member("tools/x", &globs));
        assert!(glob_matches("packages/pkg-*", "packages/pkg-a"));
        assert!(!glob_matches("packages/pkg-*", "packages/other"));
    }

    #[test]
    fn tsconfig_paths_win_and_follow_extends() {
        let mut modules = JsModules::default();
        modules.record(
            "tsconfig.base.json",
            "{ \"compilerOptions\": { \"baseUrl\": \".\", \"paths\": { \"@app/*\": [\"src/*\"], \"*\": [\"types/*\"] } } }",
        );
        modules.record(
            "web/tsconfig.json",
            "{ \"extends\": \"../tsconfig.base\", }",
        );
        let (candidates, mapping) = mapped(&modules, "web/a.ts", "@app/util").expect("mapped");
        assert_eq!(candidates.first().map(String::as_str), Some("src/util.ts"));
        assert_eq!(
            mapping.as_deref(),
            Some("tsconfig.base.json \"paths\" \"@app/*\"")
        );
        // The catch-all `*` maps without claiming the specifier.
        let (_, catch_all) = mapped(&modules, "web/a.ts", "lodash").expect("baseUrl maps");
        assert_eq!(catch_all, None);
    }

    #[test]
    fn workspace_packages_resolve_through_exports_to_source_twins() {
        let mut modules = JsModules::default();
        modules.record(
            "package.json",
            "{ \"name\": \"root\", \"workspaces\": [\"packages/*\"] }",
        );
        modules.record(
            "packages/core/package.json",
            "{ \"name\": \"@x/core\", \"exports\": { \".\": { \"types\": \"./dist/index.d.ts\", \"import\": \"./dist/index.mjs\" }, \"./sub/*\": \"./dist/sub/*.js\" } }",
        );
        modules.record(
            "tools/pkg/package.json",
            "{ \"name\": \"@x/tools\", \"main\": \"index.js\" }",
        );
        let (core, mapping) = mapped(&modules, "packages/app/src/a.ts", "@x/core").expect("member");
        assert!(core.contains(&"packages/core/src/index.ts".to_owned()));
        assert_eq!(
            mapping.as_deref(),
            Some("workspace package \"@x/core\" (packages/core/package.json)")
        );
        let (sub, _) =
            mapped(&modules, "packages/app/src/a.ts", "@x/core/sub/deep").expect("pattern");
        assert!(sub.contains(&"packages/core/src/sub/deep.ts".to_owned()));
        // Not a workspace member: an npm dependency of that name.
        assert_eq!(mapped(&modules, "packages/app/src/a.ts", "@x/tools"), None);
        assert_eq!(mapped(&modules, "packages/app/src/a.ts", "./rel"), None);
    }

    #[test]
    fn a_self_reference_reaches_the_root_dir_twin_of_the_out_dir() {
        let mut modules = JsModules::default();
        modules.record(
            "package.json",
            "{ \"name\": \"ky\", \"exports\": { \"types\": \"./distribution/index.d.ts\", \"default\": \"./distribution/index.js\" } }",
        );
        modules.record("tsconfig.json", "{ \"include\": [\"source\"] }");
        modules.record(
            "tsconfig.dist.json",
            "{ \"extends\": \"./tsconfig\", \"compilerOptions\": { \"outDir\": \"./distribution\" } }",
        );
        let (candidates, _) = mapped(&modules, "test/a.ts", "ky").expect("self reference");
        assert!(
            candidates.contains(&"source/index.ts".to_owned()),
            "{candidates:?}"
        );
    }

    #[test]
    fn subpath_imports_map_hash_specifiers() {
        let mut modules = JsModules::default();
        modules.record(
            "package.json",
            "{ \"name\": \"p\", \"imports\": { \"#utils/*\": { \"types\": \"./src/utils/*.ts\", \"default\": \"./dist/utils/*.js\" } } }",
        );
        let (candidates, _) = mapped(&modules, "src/a.ts", "#utils/fmt").expect("imports");
        assert_eq!(
            candidates.first().map(String::as_str),
            Some("src/utils/fmt.ts")
        );
    }

    #[test]
    fn workspace_packages_order_source_twins_before_build_outputs() {
        let mut ws = JsModules::default();
        ws.record(
            "package.json",
            "{ \"name\": \"root\", \"workspaces\": [\"packages/*\"] }",
        );
        ws.record(
            "packages/core/package.json",
            "{ \"name\": \"@x/core\", \"exports\": { \".\": { \"types\": \"./dist/index.d.ts\", \"import\": \"./dist/index.mjs\" } } }",
        );
        let (core, _) = mapped(&ws, "packages/app/src/a.ts", "@x/core").expect("@x/core");
        let pos = |target: &str| {
            core.iter()
                .position(|candidate| candidate == target)
                .unwrap_or_else(|| panic!("missing {target} in {core:?}"))
        };
        let src_ts = pos("packages/core/src/index.ts");
        assert!(src_ts < pos("packages/core/dist/index.ts"), "{core:?}");
        assert!(src_ts < pos("packages/core/dist/index.mjs"), "{core:?}");
        assert!(src_ts < pos("packages/core/dist/index.d.ts"), "{core:?}");

        let mut ky = JsModules::default();
        ky.record(
            "package.json",
            "{ \"name\": \"ky\", \"exports\": { \"types\": \"./distribution/index.d.ts\", \"default\": \"./distribution/index.js\" } }",
        );
        ky.record("tsconfig.json", "{ \"include\": [\"source\"] }");
        ky.record(
            "tsconfig.dist.json",
            "{ \"extends\": \"./tsconfig\", \"compilerOptions\": { \"outDir\": \"./distribution\" } }",
        );
        let (ky_candidates, _) = mapped(&ky, "test/a.ts", "ky").expect("ky");
        let ky_pos = |target: &str| {
            ky_candidates
                .iter()
                .position(|candidate| candidate == target)
                .unwrap_or_else(|| panic!("missing {target} in {ky_candidates:?}"))
        };
        let source_ts = ky_pos("source/index.ts");
        assert!(
            source_ts < ky_pos("distribution/index.ts"),
            "{ky_candidates:?}"
        );
        assert!(
            source_ts < ky_pos("distribution/index.js"),
            "{ky_candidates:?}"
        );
    }

    #[test]
    fn cross_package_tsconfig_paths_map_dist_to_source_twin_without_double_prefix() {
        let mut modules = JsModules::default();
        modules.record(
            "packages/app/tsconfig.json",
            "{ \"compilerOptions\": { \"paths\": { \"@core/*\": [\"../core/dist/*\"] } } }",
        );
        modules.record(
            "lib/app/tsconfig.json",
            "{ \"compilerOptions\": { \"paths\": { \"@core/*\": [\"../core/dist/*\"] } } }",
        );
        modules.record(
            "tsconfig.json",
            "{ \"compilerOptions\": { \"paths\": { \"@app/*\": [\"src/*\"] } } }",
        );

        let (pkg_candidates, _) =
            mapped(&modules, "packages/app/src/main.ts", "@core/util.js").expect("@core");
        assert_eq!(
            pkg_candidates.first().map(String::as_str),
            Some("packages/core/src/util.ts")
        );
        assert!(
            pkg_candidates
                .iter()
                .all(|candidate| !candidate.starts_with("packages/app/packages/")),
            "{pkg_candidates:?}"
        );

        let (lib_candidates, _) =
            mapped(&modules, "lib/app/src/main.ts", "@core/util.js").expect("lib @core");
        assert_eq!(
            lib_candidates.first().map(String::as_str),
            Some("lib/core/src/util.ts")
        );

        let (src_types, _) =
            mapped(&modules, "src/main.ts", "@app/types/user.ts").expect("@app/types/user.ts");
        assert_eq!(
            src_types.first().map(String::as_str),
            Some("src/types/user.ts")
        );
        assert!(
            src_types
                .iter()
                .all(|candidate| !candidate.contains("src/src/")),
            "{src_types:?}"
        );

        assert_eq!(super::relative_to("pkg-other/a", "pkg"), "pkg-other/a");
        assert_eq!(super::relative_to("pkg/a", "pkg"), "a");
        assert_eq!(super::relative_to("pkg", "pkg"), "");
    }
}
