//! Names that protoc's code generators emit for a `.proto` file's messages, enums and
//! services in other languages ([`hir::GeneratedName`]).
//!
//! Names follow from the file's own contents: the package and the `java_package` /
//! `java_outer_classname` / `java_multiple_files` / `go_package` / `swift_prefix` options.
//! The adapter never sees the file's path, so a module that derives from it is written with
//! the placeholder [`hir::GENERATED_STEM`] for the file stem, which the index fills in
//! (Python `{stem}_pb2`, a Go package without `go_package`). The default Java outer class
//! (`FooProto`) and C++ headers are not named.
//!
//! Besides the names, each gRPC name carries what its members return
//! ([`GeneratedName::returns`], in the [`hir::GENERATED_SHAPE_GRAMMAR`]): the generated API
//! differs by language and by rpc kind (a Go server-streaming call returns a
//! `grpc.ServerStreamingClient[Resp]`, a Java future stub a `ListenableFuture<Resp>`), and a
//! chain on the result is typed by it.

use alloc::collections::BTreeMap;
use core::mem;

use uhdiff_hir::hir::{
    self, GENERATED_CALL_MEMBER, GENERATED_SELF_MEMBER, GENERATED_STEM, GENERATED_VALUE_SUFFIX,
    GeneratedName, GeneratedRole, TypeKind,
};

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
    /// A service and its rpcs.
    Service(Vec<&'hir Rpc>),
}

impl<'hir> DeclKind<'hir> {
    /// The rpcs of a service; `None` for a message or an enum.
    const fn rpcs(&self) -> Option<&[&'hir Rpc]> {
        if let Self::Service(rpcs) = self {
            Some(rpcs.as_slice())
        } else {
            None
        }
    }
}

/// One `rpc` of a service, as parsed.
#[derive(Debug, Clone, PartialEq, Eq)]
#[non_exhaustive]
pub struct Rpc {
    /// The declaring service's name.
    pub service: String,
    /// The rpc's name.
    pub name: String,
    /// Request type text, without a leading `.`.
    pub request: String,
    /// Response type text, without a leading `.`.
    pub response: String,
    /// Whether the request is a `stream`.
    pub client_streaming: bool,
    /// Whether the response is a `stream`.
    pub server_streaming: bool,
}

/// The four gRPC call kinds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// One request, one response.
    Unary,
    /// One request, a stream of responses.
    ServerStream,
    /// A stream of requests, one response.
    ClientStream,
    /// Both streamed.
    Bidi,
}

impl Rpc {
    /// The call kind.
    const fn kind(&self) -> Kind {
        match (self.client_streaming, self.server_streaming) {
            (false, false) => Kind::Unary,
            (false, true) => Kind::ServerStream,
            (true, false) => Kind::ClientStream,
            (true, true) => Kind::Bidi,
        }
    }
}

/// Returns every generated name for `file`'s declarations.
#[must_use]
pub fn names(file: &hir::File, options: &Options, rpcs: &[Rpc]) -> Vec<GeneratedName> {
    names_with_members(file, options, rpcs, &[], &[])
}

/// Returns every generated name for `file`'s declarations, including Go `oneof` wrapper
/// structs and enum value constants extracted alongside the file's types.
#[must_use]
pub(crate) fn names_with_members(
    file: &hir::File,
    options: &Options,
    rpcs: &[Rpc],
    enum_values: &[(String, Vec<String>)],
    oneofs: &[(String, String)],
) -> Vec<GeneratedName> {
    let package = file.package.as_deref().unwrap_or("");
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
                DeclKind::Service(rpcs.iter().filter(|rpc| rpc.service == decl.name).collect())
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
    go(&decls, package, options, enum_values, oneofs, &mut out);
    cpp(&decls, package, &mut out);
    rust(&decls, package, &mut out);
    swift(&decls, package, options, &mut out);
    python(&decls, &mut out);
    out
}

/// Builds a fully qualified ([`GeneratedName::module`] `None`) entry.
fn qualified(language: &str, name: String, declared: &str) -> GeneratedName {
    GeneratedName::new(language.to_owned(), None, name, declared.to_owned())
}

/// `(generated method, rpc)` pairs for `rpcs`, with `convert` naming the method.
fn rpc_pairs(rpcs: &[&Rpc], convert: impl Fn(&str) -> Option<String>) -> Vec<(String, String)> {
    rpcs.iter()
        .filter_map(|rpc| convert(&rpc.name).map(|method| (method, rpc.name.clone())))
        .collect()
}

/// `(generated method, shape)` pairs for `rpcs`: `convert` names the method, `shape` gives
/// what it returns (`None`: the default).
fn rpc_returns(
    rpcs: &[&Rpc],
    convert: impl Fn(&str) -> Option<String>,
    shape: impl Fn(&Rpc) -> Option<String>,
) -> Vec<(String, String)> {
    rpcs.iter()
        .filter_map(|rpc| Some((convert(&rpc.name)?, shape(rpc)?)))
        .collect()
}

/// Java (protoc `java_out` and grpc-java): slash-keyed classes, `$` for nested classes.
fn java(decls: &[Decl<'_>], package: &str, options: &Options, out: &mut Vec<GeneratedName>) {
    let raw_pkg = options
        .get("java_package")
        .map(String::as_str)
        .filter(|pkg| !pkg.is_empty())
        .unwrap_or(package);
    if raw_pkg.is_empty() {
        return;
    }
    let java_package = raw_pkg.replace('.', "/");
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
        match decl.kind.rpcs() {
            None => {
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
            Some(rpcs) => {
                let grpc = format!("{java_package}/{nested}Grpc");
                let methods = rpc_pairs(rpcs, |rpc| Some(mixed_lower(rpc)));
                let lower = |rpc: &str| Some(mixed_lower(rpc));
                for (stub, role, flavor) in [
                    (
                        format!("{nested}Stub"),
                        GeneratedRole::Client,
                        JavaStub::Async,
                    ),
                    (
                        format!("{nested}BlockingStub"),
                        GeneratedRole::Client,
                        JavaStub::Blocking,
                    ),
                    (
                        format!("{nested}BlockingV2Stub"),
                        GeneratedRole::Client,
                        JavaStub::BlockingV2,
                    ),
                    (
                        format!("{nested}FutureStub"),
                        GeneratedRole::Client,
                        JavaStub::Future,
                    ),
                    (
                        format!("{nested}ImplBase"),
                        GeneratedRole::Server,
                        JavaStub::Async,
                    ),
                    (
                        "AsyncService".to_owned(),
                        GeneratedRole::Server,
                        JavaStub::Async,
                    ),
                ] {
                    out.push(
                        qualified("java", format!("{grpc}${stub}"), decl.path)
                            .with_rpcs(methods.clone())
                            .with_role(role)
                            .with_returns(rpc_returns(rpcs, lower, |rpc| {
                                Some(java_shape(rpc, flavor))
                            })),
                    );
                }
                // The holder class: its stub factories return the stub flavours above.
                let factories = [
                    ("newStub", format!("@{nested}Stub")),
                    ("newBlockingStub", format!("@{nested}BlockingStub")),
                    ("newBlockingV2Stub", format!("@{nested}BlockingV2Stub")),
                    ("newFutureStub", format!("@{nested}FutureStub")),
                ]
                .map(|(member, shape)| (member.to_owned(), shape));
                out.push(qualified("java", grpc, decl.path).with_returns(factories.to_vec()));
            }
        }
    }
}

/// The grpc-java stub flavours, which differ in what an rpc method returns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum JavaStub {
    /// `FooStub` (and the service base): responses arrive on a `StreamObserver`.
    Async,
    /// `FooBlockingStub`: the response, or an `Iterator` of them.
    Blocking,
    /// `FooBlockingV2Stub`: the response, or a `BlockingClientCall`.
    BlockingV2,
    /// `FooFutureStub`: a `ListenableFuture` of the response (unary rpcs only).
    Future,
}

/// What a grpc-java stub method for `rpc` returns.
fn java_shape(rpc: &Rpc, flavor: JavaStub) -> String {
    let observer = "[io.grpc.stub|StreamObserver|]";
    match (flavor, rpc.kind()) {
        // `StreamObserver<Req> m(StreamObserver<Resp>)`.
        (JavaStub::Async, Kind::ClientStream | Kind::Bidi) => observer.to_owned(),
        (JavaStub::Blocking | JavaStub::BlockingV2, Kind::Unary) => format!("={}", rpc.response),
        (JavaStub::Blocking, Kind::ServerStream) => {
            format!("[!java.util|Iterator|next]={}", rpc.response)
        }
        (JavaStub::BlockingV2, Kind::ServerStream | Kind::ClientStream | Kind::Bidi) => {
            format!("[io.grpc.stub|BlockingClientCall|read]={}", rpc.response)
        }
        (JavaStub::Future, Kind::Unary) => format!(
            "[com.google.common.util.concurrent|ListenableFuture|get]={}",
            rpc.response
        ),
        // `void m(Req, StreamObserver<Resp>)` for the async stub; the other two are not
        // generated for these kinds.
        (JavaStub::Async, Kind::Unary | Kind::ServerStream)
        | (JavaStub::Blocking, Kind::ClientStream | Kind::Bidi)
        | (JavaStub::Future, Kind::ServerStream | Kind::ClientStream | Kind::Bidi) => String::new(),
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

/// The grpc-go runtime module.
const GO_GRPC: &str = "google.golang.org/grpc";

/// Go (protoc-gen-go and protoc-gen-go-grpc): names relative to the `go_package` import
/// path. Without a `go_package` (Bazel repos set the `importpath` in the BUILD file) the
/// package is named after the file ([`GENERATED_STEM`]) and after the last segment of the
/// proto package, each relative to the file's directory as a relative `go_package` is.
fn go(
    decls: &[Decl<'_>],
    package: &str,
    options: &Options,
    enum_values: &[(String, Vec<String>)],
    oneofs: &[(String, String)],
    out: &mut Vec<GeneratedName>,
) {
    let stated = options
        .get("go_package")
        .and_then(|value| value.split(';').next())
        .map(str::trim)
        .filter(|path| !path.is_empty());
    let modules: Vec<String> = stated.map_or_else(
        || {
            let mut out_mods = vec![GENERATED_STEM.to_owned()];
            if let Some(last) = package.rsplit('.').next().filter(|seg| !seg.is_empty()) {
                out_mods.push(last.to_owned());
            }
            out_mods
        },
        |module| vec![module.to_owned()],
    );
    for module in &modules {
        go_module(decls, module, enum_values, oneofs, out);
    }
}

/// Standard protobuf and vtprotobuf return shapes attached to every Go message type `name`.
fn go_message_returns(name: &str) -> Vec<(String, String)> {
    [
        ("Reset", String::new()),
        ("String", "~".to_owned()),
        ("Descriptor", "~".to_owned()),
        ("ProtoMessage", String::new()),
        (
            "ProtoReflect",
            "[google.golang.org/protobuf/reflect/protoreflect|Message|]".to_owned(),
        ),
        ("ReturnToVTPool", String::new()),
        ("MarshalVT", "~".to_owned()),
        ("UnmarshalVT", "~".to_owned()),
        ("MarshalToVT", "~".to_owned()),
        ("MarshalToSizedBufferVT", "~".to_owned()),
        ("SizeVT", "~".to_owned()),
        ("CloneVT", format!("@{name}")),
        ("EqualVT", "~".to_owned()),
    ]
    .into_iter()
    .map(|(member, shape)| (member.to_owned(), shape))
    .collect()
}

/// Standard protobuf return shapes attached to a Go enum type `name` and its value constants.
fn go_enum_returns(name: &str) -> Vec<(String, String)> {
    [
        ("Enum", format!("@{name}")),
        ("String", "~".to_owned()),
        ("Number", "~".to_owned()),
        ("Descriptor", "~".to_owned()),
        ("Type", "~".to_owned()),
    ]
    .into_iter()
    .map(|(member, shape)| (member.to_owned(), shape))
    .collect()
}

/// `protoc-gen-go` constant name for `value` of enum `enum_path`: top-level `Status` gives
/// `Status_VALUE`, while nested `Outer.Inner` uses the enclosing message (`Outer_VALUE`).
fn go_enum_const_name(enum_path: &str, value: &str) -> String {
    let prefix = enum_path
        .rsplit_once('.')
        .map_or(enum_path, |(parent, _)| parent);
    format!("{}_{value}", go_camel_case(prefix))
}

/// The Go names of `decls` in the package imported as `module`.
fn go_module(
    decls: &[Decl<'_>],
    module: &str,
    enum_values: &[(String, Vec<String>)],
    oneofs: &[(String, String)],
    out: &mut Vec<GeneratedName>,
) {
    let entry = |name: String, declared: &str| {
        GeneratedName::new(
            "go".to_owned(),
            Some(module.to_owned()),
            name,
            declared.to_owned(),
        )
    };
    let camel = |rpc: &str| Some(go_camel_case(rpc));
    for decl in decls {
        let name = go_camel_case(decl.path);
        match &decl.kind {
            DeclKind::Message => {
                out.push(entry(name.clone(), decl.path).with_returns(go_message_returns(&name)));
                out.push(
                    entry(format!("{name}FromVTPool"), decl.path)
                        .with_role(GeneratedRole::Function)
                        .with_returns(vec![(GENERATED_CALL_MEMBER.to_owned(), format!("@{name}"))]),
                );
                for (msg, field_name) in oneofs {
                    if msg == decl.path {
                        out.push(entry(
                            format!("{name}_{}", go_camel_case(field_name)),
                            decl.path,
                        ));
                    }
                }
            }
            DeclKind::Enum => {
                let enum_returns = go_enum_returns(&name);
                out.push(entry(name.clone(), decl.path).with_returns(enum_returns.clone()));
                out.push(entry(format!("{name}_name"), decl.path));
                out.push(entry(format!("{name}_value"), decl.path));
                for (enum_path, values) in enum_values {
                    if enum_path == decl.path {
                        for value in values {
                            out.push(
                                entry(go_enum_const_name(decl.path, value), decl.path)
                                    .with_returns(enum_returns.clone()),
                            );
                        }
                    }
                }
            }
            DeclKind::Service(rpcs) => {
                go_service_entries(rpcs, &name, decl.path, &entry, &camel, out);
            }
        }
    }
}

/// Emits Go client/server/factory/registrar/stream generated names for one gRPC service.
fn go_service_entries(
    rpcs: &[&Rpc],
    name: &str,
    declared: &str,
    entry: &impl Fn(String, &str) -> GeneratedName,
    camel: &impl Fn(&str) -> Option<String>,
    out: &mut Vec<GeneratedName>,
) {
    let methods = rpc_pairs(rpcs, camel);
    let client = rpc_returns(rpcs, camel, |rpc| Some(go_client_shape(rpc)));
    // A handler: `(*Resp, error)` for a unary rpc, else `error`.
    let server = rpc_returns(rpcs, camel, |rpc| {
        Some(if rpc.kind() == Kind::Unary {
            format!("={};~", rpc.response)
        } else {
            "~".to_owned()
        })
    });
    for (iface, role, returns) in [
        (format!("{name}Client"), GeneratedRole::Client, &client),
        (
            format!("{name}Server"),
            GeneratedRole::ServerInterface,
            &server,
        ),
        (
            format!("Unimplemented{name}Server"),
            GeneratedRole::Server,
            &server,
        ),
        (
            format!("Unsafe{name}Server"),
            GeneratedRole::Server,
            &server,
        ),
    ] {
        out.push(
            entry(iface, declared)
                .with_rpcs(methods.clone())
                .with_role(role)
                .with_returns(returns.clone()),
        );
    }
    // `NewFooClient(conn)` returns a `FooClient`.
    out.push(
        entry(format!("New{name}Client"), declared)
            .with_role(GeneratedRole::Function)
            .with_returns(vec![(
                GENERATED_CALL_MEMBER.to_owned(),
                format!("@{name}Client"),
            )]),
    );
    // `RegisterFooServer(s, impl)`, `s.RegisterService(&Foo_ServiceDesc, impl)`.
    out.push(entry(format!("Register{name}Server"), declared).with_registrar(1));
    out.push(entry(format!("{name}_ServiceDesc"), declared).with_role(GeneratedRole::Descriptor));
    // The stream handles of each streaming rpc.
    for rpc in rpcs.iter().filter(|rpc| rpc.kind() != Kind::Unary) {
        let method = go_camel_case(&rpc.name);
        let handle = go_client_shape(rpc);
        let client_handle = handle.split(';').next().unwrap_or(&handle);
        for (suffix, shape) in [
            ("Client", client_handle.to_owned()),
            ("Server", go_server_stream_shape(rpc)),
        ] {
            out.push(
                entry(format!("{name}_{method}{suffix}"), declared)
                    .with_returns(vec![(GENERATED_SELF_MEMBER.to_owned(), shape)]),
            );
        }
    }
}

/// What a grpc-go client method for `rpc` returns: `(*Resp, error)`, or the stream handle
/// (`grpc.ServerStreamingClient[Resp]`, also named `Foo_BarClient`) and an `error`.
fn go_client_shape(rpc: &Rpc) -> String {
    let resp = &rpc.response;
    match rpc.kind() {
        Kind::Unary => format!("={resp};~"),
        Kind::ServerStream => format!("[{GO_GRPC}|ServerStreamingClient|Recv+]={resp};~"),
        Kind::ClientStream => {
            format!("[{GO_GRPC}|ClientStreamingClient|CloseAndRecv+]={resp};~")
        }
        Kind::Bidi => format!("[{GO_GRPC}|BidiStreamingClient|Recv+]={resp};~"),
    }
}

/// The stream handle a grpc-go handler of the streaming `rpc` is passed (`Foo_BarServer`).
fn go_server_stream_shape(rpc: &Rpc) -> String {
    let req = &rpc.request;
    match rpc.kind() {
        Kind::Unary => String::new(),
        Kind::ServerStream => format!("[{GO_GRPC}|ServerStreamingServer|]"),
        Kind::ClientStream => format!("[{GO_GRPC}|ClientStreamingServer|Recv+]={req}"),
        Kind::Bidi => format!("[{GO_GRPC}|BidiStreamingServer|Recv+]={req}"),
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
    let qualify = |item: &str| {
        if namespace.is_empty() {
            item.to_owned()
        } else {
            format!("{namespace}::{item}")
        }
    };
    for decl in decls {
        match decl.kind.rpcs() {
            None => {
                let flat = decl.path.replace('.', "_");
                if flat != decl.path {
                    out.push(qualified(
                        "cpp",
                        qualify(&decl.path.replace('.', "::")),
                        decl.path,
                    ));
                }
                out.push(qualified("cpp", qualify(&flat), decl.path));
            }
            Some(rpcs) => {
                let service = qualify(decl.path);
                let stub_methods: Vec<(String, String)> = rpcs
                    .iter()
                    .flat_map(|rpc| {
                        let name = &rpc.name;
                        [
                            (name.clone(), name.clone()),
                            (format!("Async{name}"), name.clone()),
                            (format!("PrepareAsync{name}"), name.clone()),
                        ]
                    })
                    .collect();
                let stub_returns: Vec<(String, String)> = rpcs
                    .iter()
                    .flat_map(|rpc| {
                        let name = &rpc.name;
                        let reader = cpp_async_shape(rpc);
                        [
                            (name.clone(), cpp_sync_shape(rpc)),
                            (format!("Async{name}"), reader.clone()),
                            (format!("PrepareAsync{name}"), reader),
                        ]
                    })
                    .collect();
                let server_methods = rpc_pairs(rpcs, |rpc| Some(rpc.to_owned()));
                // Every handler returns a `grpc::Status`.
                let server_returns = rpc_returns(
                    rpcs,
                    |rpc| Some(rpc.to_owned()),
                    |_| Some(CPP_STATUS.to_owned()),
                );
                for (class, methods, role, returns) in [
                    ("Stub", &stub_methods, GeneratedRole::Client, &stub_returns),
                    (
                        "StubInterface",
                        &stub_methods,
                        GeneratedRole::Client,
                        &stub_returns,
                    ),
                    (
                        "Service",
                        &server_methods,
                        GeneratedRole::Server,
                        &server_returns,
                    ),
                    (
                        "AsyncService",
                        &server_methods,
                        GeneratedRole::Server,
                        &server_returns,
                    ),
                    (
                        "CallbackService",
                        &server_methods,
                        GeneratedRole::Server,
                        &server_returns,
                    ),
                ] {
                    out.push(
                        qualified("cpp", format!("{service}::{class}"), decl.path)
                            .with_rpcs(methods.clone())
                            .with_role(role)
                            .with_returns(returns.clone()),
                    );
                }
                // The service class itself holds `NewStub` and the classes above.
                out.push(
                    qualified("cpp", service, decl.path)
                        .with_returns(vec![("NewStub".to_owned(), "@Stub".to_owned())]),
                );
            }
        }
    }
}

/// `grpc::Status`, what a synchronous unary call and every handler return.
const CPP_STATUS: &str = "[grpc|Status|]";

/// What the synchronous grpc C++ stub method for `rpc` returns: a `grpc::Status` (the
/// response is an out-parameter), or the reader / writer of a streaming call.
fn cpp_sync_shape(rpc: &Rpc) -> String {
    match rpc.kind() {
        Kind::Unary => CPP_STATUS,
        Kind::ServerStream => "[grpc|ClientReader|]",
        Kind::ClientStream => "[grpc|ClientWriter|]",
        Kind::Bidi => "[grpc|ClientReaderWriter|]",
    }
    .to_owned()
}

/// What the `Async` / `PrepareAsync` grpc C++ stub methods for `rpc` return.
fn cpp_async_shape(rpc: &Rpc) -> String {
    match rpc.kind() {
        Kind::Unary => "[grpc|ClientAsyncResponseReader|]",
        Kind::ServerStream => "[grpc|ClientAsyncReader|]",
        Kind::ClientStream => "[grpc|ClientAsyncWriter|]",
        Kind::Bidi => "[grpc|ClientAsyncReaderWriter|]",
    }
    .to_owned()
}

/// Rust (prost and tonic): `pkg::Msg`, nested as `pkg::outer::Inner`; services as
/// `pkg::svc_client::SvcClient` and `pkg::svc_server::{Svc, SvcServer}`. Names whose case
/// conversion involves digits are skipped rather than guessed.
fn rust(decls: &[Decl<'_>], package: &str, out: &mut Vec<GeneratedName>) {
    if package.is_empty() {
        return;
    }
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
        match decl.kind.rpcs() {
            None => {
                path.push(ident);
                out.push(qualified(
                    "rust",
                    format!("{module}::{}", path.join("::")),
                    decl.path,
                ));
            }
            Some(rpcs) => {
                let Some(snake) = snake_case(&ident) else {
                    continue;
                };
                let methods = rpc_pairs(rpcs, snake_case);
                // `async fn(..) -> Result<tonic::Response<Resp>, Status>`, a streamed
                // response as `tonic::Streaming<Resp>` inside it.
                let call = |rpc: &Rpc| {
                    let response = "[tonic|Response|into_inner,get_ref,get_mut]";
                    Some(if rpc.server_streaming {
                        format!("{RUST_RESULT}{response}[tonic|Streaming|]")
                    } else {
                        format!("{RUST_RESULT}{response}={}", rpc.response)
                    })
                };
                let client_name = format!("{ident}Client");
                let mut client = rpc_returns(rpcs, snake_case, call);
                // `FooClient::connect(dst).await?`; `new` and the builder steps return `Self`.
                client.push(("connect".to_owned(), format!("{RUST_RESULT}@{client_name}")));
                // A handler returns the same `Result<Response<..>, Status>`; a streamed
                // response is the implementation's own associated stream type.
                let server = rpc_returns(rpcs, snake_case, |rpc| {
                    Some(if rpc.server_streaming {
                        format!("{RUST_RESULT}[tonic|Response|]")
                    } else {
                        call(rpc)?
                    })
                });
                for (name, role, returns) in [
                    (
                        format!("{snake}_client::{client_name}"),
                        GeneratedRole::Client,
                        client,
                    ),
                    (
                        format!("{snake}_server::{ident}"),
                        GeneratedRole::Server,
                        server,
                    ),
                ] {
                    out.push(
                        qualified("rust", format!("{module}::{name}"), decl.path)
                            .with_rpcs(methods.clone())
                            .with_role(role)
                            .with_returns(returns),
                    );
                }
                // The server wrapper: `FooServer::new(impl)` registers `impl`.
                out.push(
                    qualified(
                        "rust",
                        format!("{module}::{snake}_server::{ident}Server"),
                        decl.path,
                    )
                    .with_returns(vec![("new".to_owned(), format!("@{ident}Server"))]),
                );
            }
        }
    }
}

/// A `Result<_, _>` around the rest of a shape: see-through (`?` and `.await` peel it), with
/// `unwrap` / `expect` handing the rest back.
const RUST_RESULT: &str = "[?!core::result|Result|unwrap,expect]";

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
    let prefix = if let Some(custom) = options.get("swift_prefix") {
        if package.is_empty() && custom.is_empty() {
            return;
        }
        custom.clone()
    } else if !package.is_empty() {
        let parts: Vec<String> = package.split('.').map(swift_upper_camel).collect();
        format!("{}_", parts.join("_"))
    } else {
        return;
    };
    for decl in decls {
        if decl
            .path
            .split('.')
            .any(|segment| SWIFT_RESERVED.contains(&segment))
        {
            continue;
        }
        let name = format!("{prefix}{}", decl.path);
        match decl.kind.rpcs() {
            None => out.push(qualified("swift", name, decl.path)),
            Some(rpcs) => {
                let methods = rpc_pairs(rpcs, |rpc| Some(lower_first(rpc)));
                for (suffix, role) in [
                    ("ClientProtocol", GeneratedRole::Client),
                    ("NIOClient", GeneratedRole::Client),
                    ("AsyncClient", GeneratedRole::Client),
                    ("AsyncClientProtocol", GeneratedRole::Client),
                    ("Provider", GeneratedRole::Server),
                    ("AsyncProvider", GeneratedRole::Server),
                ] {
                    out.push(
                        qualified("swift", format!("{name}{suffix}"), decl.path)
                            .with_rpcs(methods.clone())
                            .with_role(role),
                    );
                }
            }
        }
    }
}

/// Python (protoc `python_out` and `grpcio-tools`): messages and enums in the module
/// `<stem>_pb2`, with nested ones as attributes (`Outer.Inner`); the gRPC module
/// `<stem>_pb2_grpc` holds `FooStub`, `FooServicer`, `add_FooServicer_to_server` and the
/// experimental static `Foo` class. The index matches the module by its last path segments.
fn python(decls: &[Decl<'_>], out: &mut Vec<GeneratedName>) {
    let messages = format!("{GENERATED_STEM}_pb2");
    let grpc = format!("{GENERATED_STEM}_pb2_grpc");
    let entry = |module: &str, name: String, declared: &str| {
        GeneratedName::new(
            "python".to_owned(),
            Some(module.to_owned()),
            name,
            declared.to_owned(),
        )
    };
    let same = |rpc: &str| Some(rpc.to_owned());
    for decl in decls {
        match decl.kind.rpcs() {
            None => {
                out.push(entry(&messages, decl.path.to_owned(), decl.path));
            }
            Some(rpcs) => {
                let methods = rpc_pairs(rpcs, same);
                // A unary response is the message; a streamed one an iterator that is also
                // the `grpc.Call` (sync) or the `grpc.aio` call object.
                let mut client = rpc_returns(rpcs, same, |rpc| {
                    Some(if rpc.server_streaming {
                        format!("[grpc|Call|__next__,__anext__,read]={}", rpc.response)
                    } else {
                        format!("={}", rpc.response)
                    })
                });
                // The stub attribute itself (`stub.Get.future(req)`, `stub.Get.with_call(req)`)
                // is the channel's multi-callable for the rpc's kind.
                client.extend(rpcs.iter().map(|rpc| {
                    let arity = |streams: bool| if streams { "Stream" } else { "Unary" };
                    let (request, response) =
                        (arity(rpc.client_streaming), arity(rpc.server_streaming));
                    (
                        format!("{}{GENERATED_VALUE_SUFFIX}", rpc.name),
                        format!("[grpc|{request}{response}MultiCallable|]"),
                    )
                }));
                // A servicer method returns (or yields) the response.
                let server = rpc_returns(rpcs, same, |rpc| {
                    (!rpc.server_streaming).then(|| format!("={}", rpc.response))
                });
                let name = decl.path;
                for (class, role, returns) in [
                    (format!("{name}Stub"), GeneratedRole::Client, &client),
                    // The experimental API: `Foo.Bar(request, target, ..)`.
                    (name.to_owned(), GeneratedRole::Client, &client),
                    (format!("{name}Servicer"), GeneratedRole::Server, &server),
                ] {
                    out.push(
                        entry(&grpc, class, decl.path)
                            .with_rpcs(methods.clone())
                            .with_role(role)
                            .with_returns(returns.clone()),
                    );
                }
                out.push(
                    entry(&grpc, format!("add_{name}Servicer_to_server"), decl.path)
                        .with_registrar(0),
                );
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
        // No outer class name: no Java message names. No go_package: the Go import path is
        // the build's choice, so the names are keyed by the file (its stem, which the index
        // fills in) and by the proto package's last segment. Python names its modules
        // after the file.
        let bare = generated("package a.b;\nmessage M {}\n");
        assert!(!bare.iter().any(|(lang, ..)| lang == "java"));
        assert!(has(&bare, "go", Some("{stem}"), "M"));
        assert!(has(&bare, "go", Some("b"), "M"));
        assert!(has(&bare, "python", Some("{stem}_pb2"), "M"));
        // Without a proto package, Go (keyed by `{stem}`), Python (`{stem}_pb2`), and C++
        // (unqualified global names) still generate, while package-dependent Java, Rust, and
        // Swift skip when their own package/prefix option is absent.
        let no_pkg = generated("message M {}\n");
        assert!(has(&no_pkg, "go", Some("{stem}"), "M"));
        assert!(has(&no_pkg, "go", Some("{stem}"), "MFromVTPool"));
        assert!(has(&no_pkg, "python", Some("{stem}_pb2"), "M"));
        assert!(has(&no_pkg, "cpp", None, "M"));
        assert!(
            !no_pkg
                .iter()
                .any(|(lang, ..)| matches!(lang.as_str(), "java" | "rust" | "swift"))
        );
    }

    /// The shape `member` of the generated name `name` of `language` returns.
    fn shape(source: &str, language: &str, name: &str, member: &str) -> Option<String> {
        file(source)
            .generated
            .into_iter()
            .find(|entry| entry.language == language && entry.name == name)?
            .returns
            .into_iter()
            .find(|(of, _)| of == member)
            .map(|(_, shape)| shape)
    }

    #[test]
    fn stub_methods_return_the_generators_shapes_by_rpc_kind() {
        let source = concat!(
            "syntax = \"proto3\";\n",
            "package chat.v1;\n",
            "option java_package = \"chat.v1\";\n",
            "option java_multiple_files = true;\n",
            "option go_package = \"example.com/chat/v1;chatpb\";\n",
            "message Msg { string text = 1; }\n",
            "service Chat {\n",
            "  rpc Unary(Msg) returns (Msg);\n",
            "  rpc List(Msg) returns (stream Msg);\n",
            "  rpc Upload(stream Msg) returns (Msg);\n",
            "  rpc Talk(stream Msg) returns (stream Msg);\n",
            "}\n",
        );
        let go = |member: &str| shape(source, "go", "ChatClient", member);
        assert_eq!(go("Unary").as_deref(), Some("=Msg;~"));
        assert_eq!(
            go("List").as_deref(),
            Some("[google.golang.org/grpc|ServerStreamingClient|Recv+]=Msg;~")
        );
        assert_eq!(
            go("Upload").as_deref(),
            Some("[google.golang.org/grpc|ClientStreamingClient|CloseAndRecv+]=Msg;~")
        );
        assert_eq!(
            go("Talk").as_deref(),
            Some("[google.golang.org/grpc|BidiStreamingClient|Recv+]=Msg;~")
        );
        // The legacy per-rpc stream names are the runtime's generic stream types.
        assert_eq!(
            shape(source, "go", "Chat_ListServer", "#self").as_deref(),
            Some("[google.golang.org/grpc|ServerStreamingServer|]")
        );
        assert_eq!(
            shape(source, "go", "NewChatClient", "#call").as_deref(),
            Some("@ChatClient")
        );
        // Java: a blocking stub returns the message or an iterator of it; an async stub
        // returns nothing, or the request observer of a client-streaming rpc; a future
        // stub a future.
        let blocking =
            |member: &str| shape(source, "java", "chat/v1/ChatGrpc$ChatBlockingStub", member);
        assert_eq!(blocking("unary").as_deref(), Some("=Msg"));
        assert_eq!(
            blocking("list").as_deref(),
            Some("[!java.util|Iterator|next]=Msg")
        );
        let stub = |member: &str| shape(source, "java", "chat/v1/ChatGrpc$ChatStub", member);
        assert_eq!(stub("unary").as_deref(), Some(""));
        assert_eq!(
            stub("talk").as_deref(),
            Some("[io.grpc.stub|StreamObserver|]")
        );
        assert_eq!(
            shape(source, "java", "chat/v1/ChatGrpc$ChatFutureStub", "unary").as_deref(),
            Some("[com.google.common.util.concurrent|ListenableFuture|get]=Msg")
        );
        // C++: every call returns a status or a reader/writer, never the message.
        assert_eq!(
            shape(source, "cpp", "chat::v1::Chat::Stub", "Unary").as_deref(),
            Some("[grpc|Status|]")
        );
        // Rust: a `Result` (which `?` and `.await` see through) around a `tonic::Response`.
        let rust =
            |member: &str| shape(source, "rust", "chat::v1::chat_client::ChatClient", member);
        assert_eq!(
            rust("unary").as_deref(),
            Some(
                "[?!core::result|Result|unwrap,expect][tonic|Response|into_inner,get_ref,get_mut]=Msg"
            )
        );
        assert_eq!(
            rust("connect").as_deref(),
            Some("[?!core::result|Result|unwrap,expect]@ChatClient")
        );
        // Python: the stub and servicer of `<stem>_pb2_grpc`, and the registration function
        // taking the servicer first.
        let python: Vec<_> = file(source)
            .generated
            .into_iter()
            .filter(|entry| entry.language == "python")
            .collect();
        let registrar = python
            .iter()
            .find(|entry| entry.name == "add_ChatServicer_to_server")
            .map(|entry| (entry.module.as_deref(), entry.impl_arg));
        assert_eq!(registrar, Some((Some("{stem}_pb2_grpc"), Some(0))));
        assert_eq!(
            shape(source, "python", "ChatStub", "List").as_deref(),
            Some("[grpc|Call|__next__,__anext__,read]=Msg")
        );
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

    const GO_EXTENDED_PROTO: &str = concat!(
        "syntax = \"proto3\";\n",
        "package kv.v1;\n",
        "option go_package = \"example.com/kv/v1;kvpb\";\n",
        "enum Mode {\n",
        "  option allow_alias = true;\n",
        "  reserved 9;\n",
        "  MODE_UNSPECIFIED = 0;\n",
        "  MODE_FAST = 1;\n",
        "}\n",
        "message Event {\n",
        "  oneof payload {\n",
        "    string log_line = 1;\n",
        "    Inner detail_item = 2;\n",
        "  }\n",
        "  message Inner { int32 code = 1; }\n",
        "  enum ExitCode { NON_ZERO_EXIT = 1; }\n",
        "}\n",
        "service Store { rpc Get(Event) returns (Event); }\n",
    );

    fn go_role_of(source: &str, module: &str, name: &str) -> Option<super::GeneratedRole> {
        file(source)
            .generated
            .into_iter()
            .find(|entry| {
                entry.language == "go"
                    && entry.module.as_deref() == Some(module)
                    && entry.name == name
            })
            .map(|entry| entry.role)
    }

    #[test]
    fn go_server_interface_role_and_rpcs() {
        let hir = file(GO_EXTENDED_PROTO);
        let module = "example.com/kv/v1";
        // XL4-6: `<Name>Server` is `ServerInterface`; embeddable bases remain `Server`.
        assert_eq!(
            go_role_of(GO_EXTENDED_PROTO, module, "StoreServer"),
            Some(super::GeneratedRole::ServerInterface)
        );
        assert_eq!(
            go_role_of(GO_EXTENDED_PROTO, module, "UnimplementedStoreServer"),
            Some(super::GeneratedRole::Server)
        );
        assert_eq!(
            go_role_of(GO_EXTENDED_PROTO, module, "UnsafeStoreServer"),
            Some(super::GeneratedRole::Server)
        );
        let server_iface = hir
            .generated
            .iter()
            .find(|entry| entry.language == "go" && entry.name == "StoreServer")
            .expect("StoreServer entry");
        assert_eq!(
            server_iface.rpcs,
            vec![("Get".to_owned(), "Get".to_owned())]
        );
        assert_eq!(
            shape(GO_EXTENDED_PROTO, "go", "StoreServer", "Get").as_deref(),
            Some("=Event;~")
        );
    }

    #[test]
    fn go_oneof_enum_and_vtproto_generated_names() {
        let module = "example.com/kv/v1";
        // XL4-2: oneof wrappers, enums + nested enum constants, std protobuf & vtproto.
        let names = generated(GO_EXTENDED_PROTO);
        for expected in [
            "Event_LogLine",
            "Event_DetailItem",
            "EventFromVTPool",
            "Event_InnerFromVTPool",
            "Mode_MODE_UNSPECIFIED",
            "Mode_MODE_FAST",
            "Mode_name",
            "Mode_value",
            "Event_ExitCode",
            "Event_NON_ZERO_EXIT",
            "Event_ExitCode_name",
            "Event_ExitCode_value",
        ] {
            assert!(has(&names, "go", Some(module), expected), "{expected}");
        }
        assert_eq!(
            go_role_of(GO_EXTENDED_PROTO, module, "EventFromVTPool"),
            Some(super::GeneratedRole::Function)
        );
        assert_eq!(
            shape(GO_EXTENDED_PROTO, "go", "EventFromVTPool", "#call").as_deref(),
            Some("@Event")
        );
        assert_eq!(
            shape(GO_EXTENDED_PROTO, "go", "Event", "Reset").as_deref(),
            Some("")
        );
        assert_eq!(
            shape(GO_EXTENDED_PROTO, "go", "Event", "String").as_deref(),
            Some("~")
        );
        assert_eq!(
            shape(GO_EXTENDED_PROTO, "go", "Event", "Descriptor").as_deref(),
            Some("~")
        );
        assert_eq!(
            shape(GO_EXTENDED_PROTO, "go", "Event", "ProtoReflect").as_deref(),
            Some("[google.golang.org/protobuf/reflect/protoreflect|Message|]")
        );
        assert_eq!(
            shape(GO_EXTENDED_PROTO, "go", "Event", "ReturnToVTPool").as_deref(),
            Some("")
        );
        assert_eq!(
            shape(GO_EXTENDED_PROTO, "go", "Event", "MarshalVT").as_deref(),
            Some("~")
        );
        assert_eq!(
            shape(GO_EXTENDED_PROTO, "go", "Event", "CloneVT").as_deref(),
            Some("@Event")
        );
        assert_eq!(
            shape(GO_EXTENDED_PROTO, "go", "Event_NON_ZERO_EXIT", "Enum").as_deref(),
            Some("@Event_ExitCode")
        );
        assert_eq!(
            shape(GO_EXTENDED_PROTO, "go", "Mode", "String").as_deref(),
            Some("~")
        );
    }

    #[test]
    fn proto_without_package_generates_go_python_cpp_and_option_gated_java_swift() {
        let go_only = concat!(
            "syntax = \"proto3\";\n",
            "option go_package = \"kvtest\";\n",
            "message Req { string key = 1; }\n",
            "message Outer { message Inner {} }\n",
            "service Store { rpc Get(Req) returns (Req); }\n",
        );
        let names = generated(go_only);
        assert!(has(&names, "go", Some("kvtest"), "Req"));
        assert!(has(&names, "go", Some("kvtest"), "StoreClient"));
        assert!(has(&names, "go", Some("kvtest"), "StoreServer"));
        assert!(has(&names, "python", Some("{stem}_pb2"), "Req"));
        assert!(has(&names, "python", Some("{stem}_pb2_grpc"), "StoreStub"));
        assert!(has(&names, "cpp", None, "Req"));
        assert!(has(&names, "cpp", None, "Outer_Inner"));
        assert!(has(&names, "cpp", None, "Outer::Inner"));
        assert!(has(&names, "cpp", None, "Store::Stub"));
        assert!(has(&names, "cpp", None, "Store::Service"));
        assert!(
            !names
                .iter()
                .any(|(lang, ..)| matches!(lang.as_str(), "java" | "rust" | "swift"))
        );

        let with_opts = concat!(
            "syntax = \"proto3\";\n",
            "option java_package = \"com.acme.kv\";\n",
            "option java_multiple_files = true;\n",
            "option swift_prefix = \"KV_\";\n",
            "message Req {}\n",
            "service Store { rpc Get(Req) returns (Req); }\n",
        );
        let opt_names = generated(with_opts);
        assert!(has(&opt_names, "java", None, "com/acme/kv/Req"));
        assert!(has(
            &opt_names,
            "java",
            None,
            "com/acme/kv/StoreGrpc$StoreBlockingStub"
        ));
        assert!(has(&opt_names, "swift", None, "KV_Req"));
        assert!(has(&opt_names, "swift", None, "KV_StoreClientProtocol"));
        assert!(!opt_names.iter().any(|(lang, ..)| lang == "rust"));
    }
}
