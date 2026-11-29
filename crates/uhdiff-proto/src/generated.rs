//! Names that protoc's code generators emit for a `.proto` file's messages, enums and
//! services in other languages ([`hir::GeneratedName`]).
//!
//! Only names that follow from the file's own contents are emitted: the package and the
//! `java_package` / `java_outer_classname` / `java_multiple_files` / `go_package` /
//! `swift_prefix` options. Names that depend on the file's path (Python `foo_pb2`, C++
//! `foo.pb.h`, the default Java outer class `FooProto`) are not, since the adapter never
//! sees the path.

use alloc::collections::BTreeMap;
use core::mem;

use uhdiff_hir::hir::{self, GeneratedName, TypeKind};

/// File-level `option name = value;` statements, by option name.
pub type Options = BTreeMap<String, String>;

/// Swift type names that swift-protobuf renames (`Type` -> `TypeMessage`), so the plain
/// name is never generated.
const SWIFT_RESERVED: &[&str] = &[
    "Any",
    "Protocol",
    "Self",
    "Type",
    "class",
    "enum",
    "extension",
    "func",
    "protocol",
    "struct",
];

/// One declaration of the file, as the generators see it.
struct Decl<'hir> {
    /// Dotted path inside the file (`Outer.Inner`), the [`hir::TypeDecl::name`].
    path: &'hir str,
    /// What the declaration is.
    kind: DeclKind<'hir>,
}

/// Declaration kinds with generated code.
enum DeclKind<'hir> {
    /// A message (gets builders / `OrBuilder` interfaces in Java).
    Message,
    /// An enum.
    Enum,
    /// A service and its rpc names.
    Service(&'hir [String]),
}

/// Returns every generated name for `file`'s declarations.
#[must_use]
pub fn names(file: &hir::File, options: &Options) -> Vec<GeneratedName> {
    let Some(package) = file.package.as_deref().filter(|pkg| !pkg.is_empty()) else {
        // Without a package, fully qualified names would be bare short names.
        return Vec::new();
    };
    let decls: Vec<Decl<'_>> = file
        .types
        .iter()
        .filter_map(|decl| {
            // The extractor emits messages as structs, services as interfaces.
            let kind = if decl.kind == TypeKind::Struct {
                DeclKind::Message
            } else if decl.kind == TypeKind::Enum {
                DeclKind::Enum
            } else if decl.kind == TypeKind::Interface {
                DeclKind::Service(&decl.methods)
            } else {
                return None;
            };
            Some(Decl {
                path: &decl.name,
                kind,
            })
        })
        .collect();
    let mut out = Vec::new();
    java(&decls, package, options, &mut out);
    go(&decls, options, &mut out);
    cpp(&decls, package, &mut out);
    rust(&decls, package, &mut out);
    swift(&decls, package, options, &mut out);
    out
}

/// Builds a fully qualified ([`GeneratedName::module`] `None`) entry.
fn qualified(language: &str, name: String, declared: &str) -> GeneratedName {
    GeneratedName::new(language.to_owned(), None, name, declared.to_owned())
}

/// `(generated method, rpc)` pairs for `rpcs`, with `convert` naming the method.
fn rpc_pairs(rpcs: &[String], convert: impl Fn(&str) -> Option<String>) -> Vec<(String, String)> {
    rpcs.iter()
        .filter_map(|rpc| convert(rpc).map(|method| (method, rpc.clone())))
        .collect()
}

/// Java (protoc `java_out` and grpc-java): slash-keyed classes, `$` for nested classes.
fn java(decls: &[Decl<'_>], package: &str, options: &Options, out: &mut Vec<GeneratedName>) {
    let java_package = options
        .get("java_package")
        .map_or(package, String::as_str)
        .replace('.', "/");
    let multiple_files = options
        .get("java_multiple_files")
        .is_some_and(|value| value == "true");
    // Messages and enums live in the outer class unless `java_multiple_files`; its default
    // name derives from the file name, which is unknown here.
    let container = if multiple_files {
        Some(String::new())
    } else {
        options
            .get("java_outer_classname")
            .map(|outer| format!("{outer}$"))
    };
    for decl in decls {
        let nested = decl.path.replace('.', "$");
        match decl.kind {
            DeclKind::Message | DeclKind::Enum => {
                let Some(outer) = container.as_deref() else {
                    continue;
                };
                let class = format!("{java_package}/{outer}{nested}");
                if matches!(decl.kind, DeclKind::Message) {
                    out.push(qualified("java", format!("{class}$Builder"), decl.path));
                    out.push(qualified("java", format!("{class}OrBuilder"), decl.path));
                }
                out.push(qualified("java", class, decl.path));
            }
            DeclKind::Service(rpcs) => {
                let grpc = format!("{java_package}/{nested}Grpc");
                let methods = rpc_pairs(rpcs, |rpc| Some(mixed_lower(rpc)));
                for stub in [
                    format!("{nested}Stub"),
                    format!("{nested}BlockingStub"),
                    format!("{nested}BlockingV2Stub"),
                    format!("{nested}FutureStub"),
                    format!("{nested}ImplBase"),
                    "AsyncService".to_owned(),
                ] {
                    out.push(
                        qualified("java", format!("{grpc}${stub}"), decl.path)
                            .with_rpcs(methods.clone()),
                    );
                }
                out.push(qualified("java", grpc, decl.path));
            }
        }
    }
}

/// grpc-java's `MixedLower`: lowercase the first letter, drop `_` and uppercase what follows.
fn mixed_lower(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    let mut after_underscore = false;
    for (pos, ch) in name.chars().enumerate() {
        if pos == 0 {
            out.push(ch.to_ascii_lowercase());
        } else if ch == '_' {
            after_underscore = true;
        } else {
            out.push(if after_underscore {
                ch.to_ascii_uppercase()
            } else {
                ch
            });
            after_underscore = false;
        }
    }
    out
}

/// Go (protoc-gen-go and protoc-gen-go-grpc): names relative to the `go_package` import path.
fn go(decls: &[Decl<'_>], options: &Options, out: &mut Vec<GeneratedName>) {
    let Some(module) = options
        .get("go_package")
        .and_then(|value| value.split(';').next())
        .map(str::trim)
        .filter(|path| !path.is_empty())
    else {
        return;
    };
    let entry = |name: String, declared: &str| {
        GeneratedName::new(
            "go".to_owned(),
            Some(module.to_owned()),
            name,
            declared.to_owned(),
        )
    };
    for decl in decls {
        let name = go_camel_case(decl.path);
        match decl.kind {
            DeclKind::Message | DeclKind::Enum => out.push(entry(name, decl.path)),
            DeclKind::Service(rpcs) => {
                let methods = rpc_pairs(rpcs, |rpc| Some(go_camel_case(rpc)));
                for iface in [
                    format!("{name}Client"),
                    format!("{name}Server"),
                    format!("Unimplemented{name}Server"),
                ] {
                    out.push(entry(iface, decl.path).with_rpcs(methods.clone()));
                }
                out.push(entry(format!("Unsafe{name}Server"), decl.path));
            }
        }
    }
}

/// protoc-gen-go's `GoCamelCase` (`Outer.inner_msg` -> `Outer_InnerMsg`).
fn go_camel_case(name: &str) -> String {
    let bytes = name.as_bytes();
    let mut out = String::with_capacity(name.len());
    let mut pos = 0_usize;
    while let Some(&byte) = bytes.get(pos) {
        let next = bytes.get(pos.saturating_add(1)).copied();
        let prev = pos.checked_sub(1).and_then(|idx| bytes.get(idx)).copied();
        let next_lower = next.is_some_and(|ch| ch.is_ascii_lowercase());
        if byte == b'.' && next_lower {
            // `.` before a lowercase letter is dropped.
        } else if byte == b'.' {
            out.push('_');
        } else if byte == b'_' && (pos == 0 || prev == Some(b'.')) {
            out.push('X');
        } else if byte == b'_' && next_lower {
            // `_` before a lowercase letter is dropped.
        } else if byte.is_ascii_digit() {
            out.push(char::from(byte));
        } else {
            out.push(char::from(byte.to_ascii_uppercase()));
            while let Some(&lower) = bytes.get(pos.saturating_add(1))
                && lower.is_ascii_lowercase()
            {
                out.push(char::from(lower));
                pos = pos.saturating_add(1);
            }
        }
        pos = pos.saturating_add(1);
    }
    out
}

/// C++ (protoc `cpp_out` and grpc C++ plugin): `pkg::Msg`, nested as `pkg::Outer_Inner`
/// (and its alias `pkg::Outer::Inner`), services as `pkg::Svc::Stub` / `::Service`.
fn cpp(decls: &[Decl<'_>], package: &str, out: &mut Vec<GeneratedName>) {
    let namespace = package.replace('.', "::");
    for decl in decls {
        match decl.kind {
            DeclKind::Message | DeclKind::Enum => {
                let flat = decl.path.replace('.', "_");
                if flat != decl.path {
                    out.push(qualified(
                        "cpp",
                        format!("{namespace}::{}", decl.path.replace('.', "::")),
                        decl.path,
                    ));
                }
                out.push(qualified("cpp", format!("{namespace}::{flat}"), decl.path));
            }
            DeclKind::Service(rpcs) => {
                let service = format!("{namespace}::{}", decl.path);
                let stub_methods: Vec<(String, String)> = rpcs
                    .iter()
                    .flat_map(|rpc| {
                        [
                            (rpc.clone(), rpc.clone()),
                            (format!("Async{rpc}"), rpc.clone()),
                            (format!("PrepareAsync{rpc}"), rpc.clone()),
                        ]
                    })
                    .collect();
                let server_methods = rpc_pairs(rpcs, |rpc| Some(rpc.to_owned()));
                for (class, methods) in [
                    ("Stub", &stub_methods),
                    ("StubInterface", &stub_methods),
                    ("Service", &server_methods),
                    ("CallbackService", &server_methods),
                ] {
                    out.push(
                        qualified("cpp", format!("{service}::{class}"), decl.path)
                            .with_rpcs(methods.clone()),
                    );
                }
            }
        }
    }
}

/// Rust (prost and tonic): `pkg::Msg`, nested as `pkg::outer::Inner`; services as
/// `pkg::svc_client::SvcClient` and `pkg::svc_server::{Svc, SvcServer}`. Names whose case
/// conversion involves digits are skipped rather than guessed.
fn rust(decls: &[Decl<'_>], package: &str, out: &mut Vec<GeneratedName>) {
    let Some(module) = package
        .split('.')
        .map(snake_case)
        .collect::<Option<Vec<String>>>()
        .map(|segments| segments.join("::"))
    else {
        return;
    };
    for decl in decls {
        let segments: Vec<&str> = decl.path.split('.').collect();
        let Some((last, parents)) = segments.split_last() else {
            continue;
        };
        let Some(mut path) = parents
            .iter()
            .map(|parent| snake_case(parent))
            .collect::<Option<Vec<String>>>()
        else {
            continue;
        };
        let Some(ident) = upper_camel_case(last) else {
            continue;
        };
        match decl.kind {
            DeclKind::Message | DeclKind::Enum => {
                path.push(ident);
                out.push(qualified(
                    "rust",
                    format!("{module}::{}", path.join("::")),
                    decl.path,
                ));
            }
            DeclKind::Service(rpcs) => {
                let Some(snake) = snake_case(&ident) else {
                    continue;
                };
                let methods = rpc_pairs(rpcs, snake_case);
                for name in [
                    format!("{snake}_client::{ident}Client"),
                    format!("{snake}_server::{ident}"),
                    format!("{snake}_server::{ident}Server"),
                ] {
                    out.push(
                        qualified("rust", format!("{module}::{name}"), decl.path)
                            .with_rpcs(methods.clone()),
                    );
                }
            }
        }
    }
}

/// Splits an identifier into words the way `heck` does (underscores, lower-to-upper
/// transitions, the end of an acronym). `None` when it contains digits next to letters of
/// mixed case, whose word boundaries are not guessed.
fn words(ident: &str) -> Option<Vec<String>> {
    if !ident
        .chars()
        .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
    {
        return None;
    }
    let has_upper = ident.chars().any(|ch| ch.is_ascii_uppercase());
    if has_upper && ident.chars().any(|ch| ch.is_ascii_digit()) {
        return None;
    }
    let chars: Vec<char> = ident.chars().collect();
    let mut out = Vec::new();
    let mut current = String::new();
    for (pos, &ch) in chars.iter().enumerate() {
        if ch == '_' {
            if !current.is_empty() {
                out.push(mem::take(&mut current));
            }
            continue;
        }
        let prev = pos.checked_sub(1).and_then(|idx| chars.get(idx)).copied();
        let next = chars.get(pos.saturating_add(1)).copied();
        let boundary = ch.is_ascii_uppercase()
            && !current.is_empty()
            && (prev.is_some_and(|before| before.is_ascii_lowercase())
                || (prev.is_some_and(|before| before.is_ascii_uppercase())
                    && next.is_some_and(|after| after.is_ascii_lowercase())));
        if boundary {
            out.push(mem::take(&mut current));
        }
        current.push(ch);
    }
    if !current.is_empty() {
        out.push(current);
    }
    (!out.is_empty()).then_some(out)
}

/// `heck`'s `to_snake_case`.
fn snake_case(ident: &str) -> Option<String> {
    words(ident).map(|parts| parts.join("_").to_ascii_lowercase())
}

/// `heck`'s `to_upper_camel_case`.
fn upper_camel_case(ident: &str) -> Option<String> {
    words(ident).map(|parts| parts.iter().map(|word| capitalize(word)).collect())
}

/// Uppercases the first letter of `word` and lowercases the rest.
fn capitalize(word: &str) -> String {
    let mut chars = word.chars();
    chars.next().map_or_else(String::new, |first| {
        let mut out = first.to_ascii_uppercase().to_string();
        out.push_str(&chars.as_str().to_ascii_lowercase());
        out
    })
}

/// Swift (swift-protobuf and grpc-swift 1.x): `Pkg_Sub_Msg`, nested as `Pkg_Sub_Outer.Inner`,
/// with `swift_prefix` replacing the package prefix.
fn swift(decls: &[Decl<'_>], package: &str, options: &Options, out: &mut Vec<GeneratedName>) {
    let prefix = options.get("swift_prefix").cloned().unwrap_or_else(|| {
        let parts: Vec<String> = package.split('.').map(swift_upper_camel).collect();
        format!("{}_", parts.join("_"))
    });
    for decl in decls {
        if decl
            .path
            .split('.')
            .any(|segment| SWIFT_RESERVED.contains(&segment))
        {
            continue;
        }
        let name = format!("{prefix}{}", decl.path);
        match decl.kind {
            DeclKind::Message | DeclKind::Enum => out.push(qualified("swift", name, decl.path)),
            DeclKind::Service(rpcs) => {
                let methods = rpc_pairs(rpcs, |rpc| Some(lower_first(rpc)));
                for suffix in [
                    "ClientProtocol",
                    "NIOClient",
                    "AsyncClient",
                    "Provider",
                    "AsyncProvider",
                ] {
                    out.push(
                        qualified("swift", format!("{name}{suffix}"), decl.path)
                            .with_rpcs(methods.clone()),
                    );
                }
            }
        }
    }
}

/// swift-protobuf's package-component casing: `remote_execution` -> `RemoteExecution`.
fn swift_upper_camel(component: &str) -> String {
    let mut out = String::with_capacity(component.len());
    let mut upper_next = true;
    for ch in component.chars() {
        if ch == '_' {
            upper_next = true;
        } else if upper_next {
            out.push(ch.to_ascii_uppercase());
            upper_next = false;
        } else {
            out.push(ch);
        }
    }
    out
}

/// Lowercases the first letter (`FindMissing` -> `findMissing`).
fn lower_first(name: &str) -> String {
    let mut chars = name.chars();
    chars.next().map_or_else(String::new, |first| {
        let mut out = first.to_ascii_lowercase().to_string();
        out.push_str(chars.as_str());
        out
    })
}

#[cfg(test)]
mod tests {
    use super::{go_camel_case, mixed_lower, snake_case, upper_camel_case};
    use crate::extract::file;

    /// `(language, module, name, declared)` of every generated name, plus rpcs by name.
    fn generated(source: &str) -> Vec<(String, Option<String>, String, String, usize)> {
        file(source)
            .generated
            .into_iter()
            .map(|name| {
                let rpcs = name.rpcs.len();
                (name.language, name.module, name.name, name.declared, rpcs)
            })
            .collect()
    }

    /// Whether `names` holds `(language, module, name)`.
    fn has(
        names: &[(String, Option<String>, String, String, usize)],
        language: &str,
        module: Option<&str>,
        name: &str,
    ) -> bool {
        names.iter().any(|(lang, md, generated, _, _)| {
            lang == language && md.as_deref() == module && generated == name
        })
    }

    #[test]
    fn emits_protoc_names_for_messages_enums_and_services() {
        let source = concat!(
            "syntax = \"proto3\";\n",
            "package build.v1;\n",
            "option java_package = \"build.v1\";\n",
            "option java_multiple_files = true;\n",
            "option go_package = \"example.com/build/v1;buildpb\";\n",
            "message Digest { string hash = 1; }\n",
            "message Outer { message Inner {} }\n",
            "enum Kind { KIND_UNSPECIFIED = 0; }\n",
            "service Cas { rpc FindMissing(Digest) returns (Digest); }\n",
        );
        let names = generated(source);
        for java in [
            "build/v1/Digest",
            "build/v1/Digest$Builder",
            "build/v1/DigestOrBuilder",
            "build/v1/Outer$Inner",
            "build/v1/Kind",
            "build/v1/CasGrpc",
            "build/v1/CasGrpc$CasBlockingStub",
            "build/v1/CasGrpc$CasImplBase",
        ] {
            assert!(has(&names, "java", None, java), "{java}");
        }
        assert!(!has(&names, "java", None, "build/v1/Kind$Builder"));
        let go = Some("example.com/build/v1");
        for name in [
            "Digest",
            "Outer_Inner",
            "Kind",
            "CasClient",
            "UnimplementedCasServer",
        ] {
            assert!(has(&names, "go", go, name), "{name}");
        }
        assert!(has(&names, "cpp", None, "build::v1::Outer_Inner"));
        assert!(has(&names, "cpp", None, "build::v1::Cas::Stub"));
        assert!(has(&names, "rust", None, "build::v1::outer::Inner"));
        assert!(has(
            &names,
            "rust",
            None,
            "build::v1::cas_client::CasClient"
        ));
        assert!(has(&names, "swift", None, "Build_V1_Digest"));
        assert!(has(&names, "swift", None, "Build_V1_Outer.Inner"));

        let hir = file(source);
        let stub = hir
            .generated
            .iter()
            .find(|name| name.name == "build/v1/CasGrpc$CasBlockingStub")
            .map(|name| name.rpcs.clone());
        assert_eq!(
            stub,
            Some(vec![("findMissing".to_owned(), "FindMissing".to_owned())])
        );
        let inner = names
            .iter()
            .find(|(_, _, name, _, _)| name == "build/v1/Outer$Inner")
            .map(|(_, _, _, declared, _)| declared.as_str());
        assert_eq!(inner, Some("Outer.Inner"));
    }

    #[test]
    fn java_outer_class_wraps_messages_unless_multiple_files() {
        let names = generated(concat!(
            "package a.b;\n",
            "option java_outer_classname = \"Protos\";\n",
            "message M {}\n",
        ));
        assert!(has(&names, "java", None, "a/b/Protos$M"));
        assert!(!has(&names, "java", None, "a/b/M"));
        // No go_package: no Go names. No outer class name: no Java message names.
        let bare = generated("package a.b;\nmessage M {}\n");
        assert!(!bare.iter().any(|(lang, ..)| lang == "go" || lang == "java"));
        assert_eq!(generated("message M {}\n").len(), 0);
    }

    #[test]
    fn case_conversions_follow_the_generators() {
        assert_eq!(mixed_lower("FindMissingBlobs"), "findMissingBlobs");
        assert_eq!(mixed_lower("get_foo_bar"), "getFooBar");
        assert_eq!(go_camel_case("Outer.Inner"), "Outer_Inner");
        assert_eq!(go_camel_case("foo_bar.baz"), "FooBarBaz");
        assert_eq!(go_camel_case("V2Digest"), "V2Digest");
        assert_eq!(
            snake_case("FindMissingBlobs").as_deref(),
            Some("find_missing_blobs")
        );
        assert_eq!(snake_case("HTTPRequest").as_deref(), Some("http_request"));
        assert_eq!(snake_case("v1test").as_deref(), Some("v1test"));
        assert_eq!(
            upper_camel_case("HTTPRequest").as_deref(),
            Some("HttpRequest")
        );
        assert_eq!(upper_camel_case("Digest").as_deref(), Some("Digest"));
        assert_eq!(upper_camel_case("V2Digest"), None);
    }
}
