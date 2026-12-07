//! Synthetic proto end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]

use uhdiff_hir::edge::{Confidence, DispatchKind, ExternalKind, PossibleReason};
use uhdiff_hir::language::Registry;
use uhdiff_proto::ProtoAdapter;
use uhdiff_report::Dag;
use uhdiff_test_harness::{assert_edge, assert_no_certain_edge};

fn registry() -> Registry {
    let mut reg = Registry::new();
    reg.register(ProtoAdapter::default());
    reg
}

fn build_types_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_types_dag(test_name, &registry(), files)
}

/// Two declarations in the qualified proto package are possible alternatives rather than giving no type or certain edges.
#[test]
fn other_proto_package_alternative_definitions() {
    let dag = build_types_dag(
        "other_proto_package_alternative_definitions",
        &[
            (
                "d/one.proto",
                "syntax = \"proto3\";\npackage d;\nmessage Twice {}\n",
            ),
            (
                "d/two.proto",
                "syntax = \"proto3\";\npackage d;\nmessage Twice {}\n",
            ),
            (
                "e/e.proto",
                "syntax = \"proto3\";\npackage e;\nmessage Uses {\n  d.Twice t = 1;\n}\n",
            ),
        ],
    );
    assert_no_certain_edge(&dag, "e/e.proto::e.Uses", "d/one.proto::d.Twice");
    assert_no_certain_edge(&dag, "e/e.proto::e.Uses", "d/two.proto::d.Twice");
}

/// Verifies that a package-qualified proto reference (e.g. beta.Config from package alpha) correctly resolves to the target package's declaration.
#[test]
fn other_proto_package_qualified_reference() {
    let dag = build_types_dag(
        "other_proto_package_qualified_reference",
        &[
            (
                "alpha/alpha.proto",
                "syntax = \"proto3\";\npackage alpha;\n\nmessage Config {}\nmessage Holder {\n  beta.Config field = 1;\n}\n",
            ),
            (
                "beta/beta.proto",
                "syntax = \"proto3\";\npackage beta;\n\nmessage Config {}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "alpha/alpha.proto::alpha.Holder",
        "beta/beta.proto::beta.Config",
    );
}

/// Verifies that two declarations of the same type name within the winning package result in no certain type edge (ambiguity protection).
#[test]
fn other_proto_duplicate_package_ambiguity() {
    let dag = build_types_dag(
        "other_proto_duplicate_package_ambiguity",
        &[
            (
                "gamma/one.proto",
                "syntax = \"proto3\";\npackage gamma;\n\nmessage Twice {}\n",
            ),
            (
                "gamma/two.proto",
                "syntax = \"proto3\";\npackage gamma;\n\nmessage Twice {}\n",
            ),
            (
                "delta/delta.proto",
                "syntax = \"proto3\";\npackage delta;\n\nmessage Uses {\n  gamma.Twice t = 1;\n}\n",
            ),
        ],
    );
    assert_no_certain_edge(
        &dag,
        "delta/delta.proto::delta.Uses",
        "gamma/one.proto::gamma.Twice",
    );
}

/// A registry with the proto adapter and the languages the cross-language tests mix.
fn polyglot_registry() -> Registry {
    let mut reg = registry();
    reg.register(uhdiff_go::GoAdapter::default());
    reg.register(uhdiff_java::JavaAdapter::default());
    reg.register(uhdiff_python::PythonAdapter::default());
    reg.register(uhdiff_rust::RustAdapter::default());
    reg.register(uhdiff_starlark::StarlarkAdapter::default());
    reg.register(uhdiff_ts::TsAdapter::default());
    reg
}

/// XL-1: an import is resolved by its own language's loader. Python `import yaml` never
/// loads a `yaml/` directory of TypeScript, `import logging` stays the standard library
/// next to a Go `logging/` package, and a Rust `yaml::load()` is not the TS function either.
#[test]
fn imports_never_resolve_to_other_language_directories() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "imports_never_resolve_to_other_language_directories",
        &polyglot_registry(),
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            (
                "app/main.py",
                "import yaml\nimport logging\n\ndef run():\n    yaml.load(\"a\")\n    logging.info(\"x\")\n",
            ),
            ("app/lib.rs", "pub fn run() { yaml::load(); }\n"),
            ("yaml/index.ts", "export function load(s: string) {}\n"),
            ("logging/log.go", "package logging\n\nfunc Info() {}\n"),
            (
                "pyapp/main.py",
                "import helpers\n\ndef go():\n    helpers.tidy()\n",
            ),
            ("pyapp/helpers/__init__.py", "def tidy():\n    pass\n"),
        ],
    );
    for from in ["app/main.py::run", "app/lib.rs::run"] {
        uhdiff_test_harness::assert_no_edge_any_confidence(&dag, from, "yaml/index.ts::load");
    }
    uhdiff_test_harness::assert_external_edge(&dag, "app/main.py::run", "yaml.load");
    uhdiff_test_harness::assert_external_edge(&dag, "app/main.py::run", "logging.info");
    // A same-language package directory still resolves.
    assert_edge(&dag, "pyapp/main.py::go", "pyapp/helpers/__init__.py::tidy");
}

/// XL-3 (Rust): prost/tonic names spelled through a module path (`user::v1::...`, and the
/// package mounted under `crate::`) reach the generated proto declarations: the client call
/// is a generated edge to the rpc, and the rpc reaches the `UserService` implementation.
#[test]
fn rust_tonic_paths_bridge_to_proto() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "rust_tonic_paths_bridge_to_proto",
        &polyglot_registry(),
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            ),
            (
                "proto/user.proto",
                "syntax = \"proto3\";\npackage user.v1;\n\nmessage GetUserRequest { string id = 1; }\nmessage User { string name = 1; }\n\nservice UserService {\n  rpc GetUser(GetUserRequest) returns (User);\n}\n",
            ),
            (
                "src/lib.rs",
                "pub fn f(c: user::v1::user_service_client::UserServiceClient, x: u8) {\n    c.get_user(x);\n}\npub fn h(c: crate::user::v1::user_service_client::UserServiceClient, x: u8) {\n    c.get_user(x);\n}\npub struct S;\nimpl user::v1::user_service_server::UserService for S {\n    fn get_user(&self, x: u8) {}\n}\n",
            ),
        ],
    );
    let rpc = "proto/user.proto::UserService.GetUser";
    assert_edge(&dag, "src/lib.rs::f", rpc);
    assert_edge(&dag, "src/lib.rs::h", rpc);
    assert_edge(&dag, rpc, "src/lib.rs::S.get_user");
}

/// XL-3 (Java): grpc-java classes reached through an on-demand import (`import pkg.*;`)
/// bridge to the proto like a single-type import does, instead of being taken for the
/// file's own package.
#[test]
fn java_on_demand_import_bridges_to_proto() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "java_on_demand_import_bridges_to_proto",
        &polyglot_registry(),
        &[
            (
                "src/main/proto/user.proto",
                "syntax = \"proto3\";\npackage user.v1;\noption java_package = \"com.acme.user.v1\";\noption java_multiple_files = true;\n\nmessage GetUserRequest { string id = 1; }\nmessage User { string name = 1; }\n\nservice UserService {\n  rpc GetUser(GetUserRequest) returns (User);\n}\n",
            ),
            (
                "src/main/java/app/S.java",
                "package app;\n\nimport com.acme.user.v1.*;\n\npublic class S extends UserServiceGrpc.UserServiceImplBase {\n  @Override\n  public void getUser(GetUserRequest req, io.grpc.stub.StreamObserver<User> obs) {}\n\n  String call(UserServiceGrpc.UserServiceBlockingStub stub, GetUserRequest req) {\n    User u = stub.getUser(req);\n    return req.getId();\n  }\n}\n",
            ),
        ],
    );
    let rpc = "src/main/proto/user.proto::UserService.GetUser";
    assert_edge(&dag, "src/main/java/app/S.java::app/S.call", rpc);
    assert_edge(&dag, rpc, "src/main/java/app/S.java::app/S.getUser");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "src/main/java/app/S.java::app/S.call",
        "ext::app.UserServiceGrpc.UserServiceBlockingStub.getUser",
    );
}

/// XL-2: a generated client stub call carries the generator's signature
/// (`c.GetUser(ctx, req)` for `rpc GetUser(GetUserRequest)`), so the arity filter that
/// compares call sites with workspace signatures never drops its `generated` edge; the
/// call is not reported as an arity mismatch either.
#[test]
fn generated_stub_calls_bypass_the_arity_filter() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "generated_stub_calls_bypass_the_arity_filter",
        &polyglot_registry(),
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            (
                "proto/user.proto",
                concat!(
                    "syntax = \"proto3\";\n",
                    "package user.v1;\n",
                    "option go_package = \"example.com/app/gen/userpb;userpb\";\n",
                    "message GetUserRequest { string id = 1; }\n",
                    "message User { string name = 1; }\n",
                    "service UserService {\n",
                    "  rpc GetUser(GetUserRequest) returns (User);\n",
                    "}\n",
                ),
            ),
            (
                "client/client.go",
                concat!(
                    "package client\n",
                    "\n",
                    "import (\n",
                    "\t\"context\"\n",
                    "\n",
                    "\t\"example.com/app/gen/userpb\"\n",
                    ")\n",
                    "\n",
                    "func Fetch(ctx context.Context, c userpb.UserServiceClient) {\n",
                    "\tc.GetUser(ctx, &userpb.GetUserRequest{Id: \"1\"})\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "client/client.go::client.Fetch",
        "proto/user.proto::UserService.GetUser",
    );
    assert!(
        !dag.unresolved_internal
            .iter()
            .any(|call| call.reason.contains("argument count")),
        "{:?}",
        dag.unresolved_internal
    );
}

/// The shared proto of the end-to-end bridge tests: two services with a same-named rpc
/// (`OrderService.Get`, `AdminService.Get`) and messages in two packages.
const SHOP_PROTO: &str = concat!(
    "syntax = \"proto3\";\n",
    "package shop.v1;\n",
    "option go_package = \"example.com/app/gen/shoppb;shoppb\";\n",
    "option java_package = \"com.acme.shop.v1\";\n",
    "option java_multiple_files = true;\n",
    "\n",
    "import \"proto/common/v1/money.proto\";\n",
    "\n",
    "message GetOrderRequest { string id = 1; }\n",
    "message Order {\n",
    "  string id = 1;\n",
    "  common.v1.Money total = 2;\n",
    "}\n",
    "\n",
    "service OrderService {\n",
    "  rpc Get(GetOrderRequest) returns (Order);\n",
    "  rpc List(GetOrderRequest) returns (stream Order);\n",
    "}\n",
    "\n",
    "service AdminService {\n",
    "  rpc Get(GetOrderRequest) returns (Order);\n",
    "}\n",
);

/// The second package of the end-to-end bridge tests.
const MONEY_PROTO: &str = concat!(
    "syntax = \"proto3\";\n",
    "package common.v1;\n",
    "option go_package = \"example.com/app/gen/commonpb;commonpb\";\n",
    "option java_package = \"com.acme.common.v1\";\n",
    "option java_multiple_files = true;\n",
    "\n",
    "message Money { int64 units = 1; }\n",
);

/// The two rpcs named `Get`.
const ORDER_GET: &str = "proto/shop/v1/shop.proto::OrderService.Get";
/// See [`ORDER_GET`].
const ADMIN_GET: &str = "proto/shop/v1/shop.proto::AdminService.Get";

/// The targets of `from`'s edges (workspace and external), sorted.
fn targets<'dag>(dag: &'dag Dag, from: &str) -> Vec<&'dag str> {
    let mut out: Vec<&str> = dag
        .edges
        .iter()
        .chain(&dag.intra_scc_edges)
        .filter(|edge| edge.from == from)
        .map(|edge| edge.to.as_str())
        .collect();
    out.sort_unstable();
    out
}

/// The workspace (not `ext::`) targets of `from`'s edges, sorted.
fn workspace_targets<'dag>(dag: &'dag Dag, from: &str) -> Vec<&'dag str> {
    targets(dag, from)
        .into_iter()
        .filter(|to| !to.starts_with("ext::"))
        .collect()
}

/// Go files of the end-to-end bridge tests: a client obtaining its stub from the generated
/// factory, a client decorator embedding the stub, two servers split across files, and a
/// workspace `model.Order` that only shares a message's name.
const GO_APP: &[(&str, &str)] = &[
    ("go.mod", "module example.com/app\n\ngo 1.22\n"),
    ("proto/shop/v1/shop.proto", SHOP_PROTO),
    ("proto/common/v1/money.proto", MONEY_PROTO),
    (
        "client/client.go",
        concat!(
            "package client\n\n",
            "import (\n",
            "\t\"context\"\n\n",
            "\t\"example.com/app/gen/shoppb\"\n",
            "\t\"example.com/app/model\"\n",
            "\t\"google.golang.org/grpc\"\n",
            ")\n\n",
            "func Fetch(ctx context.Context, conn *grpc.ClientConn) (int64, error) {\n",
            "\tc := shoppb.NewOrderServiceClient(conn)\n",
            "\to, err := c.Get(ctx, &shoppb.GetOrderRequest{Id: \"1\"})\n",
            "\tif err != nil {\n",
            "\t\treturn 0, err\n",
            "\t}\n",
            "\treturn o.GetTotal().GetUnits(), nil\n",
            "}\n\n",
            "func Local(o *model.Order) string {\n",
            "\treturn o.Get()\n",
            "}\n",
        ),
    ),
    (
        "client/logging.go",
        concat!(
            "package client\n\n",
            "import (\n",
            "\t\"context\"\n\n",
            "\t\"example.com/app/gen/shoppb\"\n",
            "\t\"google.golang.org/grpc\"\n",
            ")\n\n",
            "type loggingClient struct {\n",
            "\tshoppb.OrderServiceClient\n",
            "}\n\n",
            "func (l *loggingClient) Get(ctx context.Context, in *shoppb.GetOrderRequest, opts ...grpc.CallOption) (*shoppb.Order, error) {\n",
            "\treturn l.OrderServiceClient.Get(ctx, in, opts...)\n",
            "}\n",
        ),
    ),
    (
        "server/server.go",
        concat!(
            "package server\n\n",
            "import (\n",
            "\t\"example.com/app/gen/shoppb\"\n",
            "\t\"google.golang.org/grpc\"\n",
            ")\n\n",
            "type orderServer struct {\n",
            "\tshoppb.UnimplementedOrderServiceServer\n",
            "}\n\n",
            "type adminServer struct {\n",
            "\tshoppb.UnimplementedAdminServiceServer\n",
            "}\n\n",
            "func Register(s *grpc.Server) {\n",
            "\tshoppb.RegisterOrderServiceServer(s, &orderServer{})\n",
            "\tshoppb.RegisterAdminServiceServer(s, &adminServer{})\n",
            "}\n",
        ),
    ),
    (
        "server/handlers.go",
        concat!(
            "package server\n\n",
            "import (\n",
            "\t\"context\"\n\n",
            "\t\"example.com/app/gen/shoppb\"\n",
            ")\n\n",
            "func (s *orderServer) Get(ctx context.Context, req *shoppb.GetOrderRequest) (*shoppb.Order, error) {\n",
            "\treturn &shoppb.Order{Id: req.GetId()}, nil\n",
            "}\n\n",
            "func (a *adminServer) Get(ctx context.Context, req *shoppb.GetOrderRequest) (*shoppb.Order, error) {\n",
            "\treturn nil, nil\n",
            "}\n",
        ),
    ),
    (
        "model/order.go",
        "package model\n\ntype Order struct{ ID string }\n\nfunc (o *Order) Get() string { return o.ID }\n",
    ),
];

/// XL-5, XL-6, XL-7, XL-11 (Go): the full client path `NewOrderServiceClient(conn)` -> typed
/// stub -> `c.Get` reaches exactly `OrderService.Get` (not the same-named `AdminService.Get`),
/// and each rpc reaches exactly its server's handler, declared in another file than the
/// server type. A client decorator embedding the stub calls the rpc but never implements it
/// (no rpc -> decorator edge, no recursive group). A chained accessor follows the proto field
/// type into the other package; a workspace type sharing a message's name is not bridged.
#[test]
fn go_grpc_client_and_server_bridge_end_to_end() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "go_grpc_client_and_server_bridge_end_to_end",
        &polyglot_registry(),
        GO_APP,
    );
    let fetch = "client/client.go::client.Fetch";
    assert_eq!(workspace_targets(&dag, fetch), vec![ORDER_GET]);
    uhdiff_test_harness::assert_edge_confidence(&dag, fetch, ORDER_GET, Confidence::Certain);
    assert!(
        targets(&dag, fetch)
            .contains(&"ext::generated::proto/shop/v1/shop.proto::shop.v1.NewOrderServiceClient"),
        "{:?}",
        targets(&dag, fetch)
    );
    // `o.GetTotal().GetUnits()`: `GetUnits` is a member of `common.v1.Money`.
    assert!(
        targets(&dag, fetch)
            .contains(&"ext::generated::proto/common/v1/money.proto::common.v1.Money.GetUnits"),
        "{:?}",
        targets(&dag, fetch)
    );
    assert!(
        !targets(&dag, fetch)
            .iter()
            .any(|to| to.contains("GetTotal.GetUnits")),
        "{:?}",
        targets(&dag, fetch)
    );
    assert_eq!(
        workspace_targets(&dag, ORDER_GET),
        vec!["server/handlers.go::orderServer.Get"]
    );
    assert_eq!(
        workspace_targets(&dag, ADMIN_GET),
        vec!["server/handlers.go::adminServer.Get"]
    );
    assert_eq!(
        workspace_targets(&dag, "client/logging.go::loggingClient.Get"),
        vec![ORDER_GET]
    );
    assert!(dag.intra_scc_edges.is_empty(), "{:?}", dag.intra_scc_edges);
    assert_eq!(
        workspace_targets(&dag, "client/client.go::client.Local"),
        vec!["model/order.go::Order.Get"]
    );
    uhdiff_test_harness::assert_external_edge(
        &dag,
        "server/server.go::server.Register",
        "generated::proto/shop/v1/shop.proto::shop.v1.RegisterOrderServiceServer",
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// The generated Go package checked in beside the `.proto` (`gen/shoppb/*.pb.go`) is workspace
/// code: the client's factory and stub calls go to it alone, never also to a generated
/// boundary or the rpc, and the rpc still reaches exactly its implementation.
#[test]
fn go_checked_in_generated_code_has_no_competing_targets() {
    let mut files = GO_APP.to_vec();
    files.push((
        "gen/shoppb/shop.pb.go",
        concat!(
            "package shoppb\n\n",
            "type GetOrderRequest struct{ Id string }\n\n",
            "func (x *GetOrderRequest) GetId() string { return x.Id }\n\n",
            "type Order struct{ Id string }\n",
        ),
    ));
    files.push((
        "gen/shoppb/shop_grpc.pb.go",
        concat!(
            "package shoppb\n\n",
            "import (\n",
            "\t\"context\"\n\n",
            "\t\"google.golang.org/grpc\"\n",
            ")\n\n",
            "type OrderServiceClient interface {\n",
            "\tGet(ctx context.Context, in *GetOrderRequest, opts ...grpc.CallOption) (*Order, error)\n",
            "}\n\n",
            "type orderServiceClient struct{ cc grpc.ClientConnInterface }\n\n",
            "func NewOrderServiceClient(cc grpc.ClientConnInterface) OrderServiceClient {\n",
            "\treturn &orderServiceClient{cc}\n",
            "}\n\n",
            "func (c *orderServiceClient) Get(ctx context.Context, in *GetOrderRequest, opts ...grpc.CallOption) (*Order, error) {\n",
            "\tout := new(Order)\n",
            "\terr := c.cc.Invoke(ctx, \"/shop.v1.OrderService/Get\", in, out, opts...)\n",
            "\treturn out, err\n",
            "}\n\n",
            "type UnimplementedOrderServiceServer struct{}\n\n",
            "type UnimplementedAdminServiceServer struct{}\n\n",
            "func RegisterOrderServiceServer(s grpc.ServiceRegistrar, srv any) {}\n\n",
            "func RegisterAdminServiceServer(s grpc.ServiceRegistrar, srv any) {}\n",
        ),
    ));
    let dag = uhdiff_test_harness::build_calls_dag(
        "go_checked_in_generated_code_has_no_competing_targets",
        &polyglot_registry(),
        &files,
    );
    let fetch = "client/client.go::client.Fetch";
    let fetch_targets = targets(&dag, fetch);
    assert!(
        fetch_targets.contains(&"gen/shoppb/shop_grpc.pb.go::shoppb.NewOrderServiceClient"),
        "{fetch_targets:?}"
    );
    assert!(
        !fetch_targets
            .iter()
            .any(|to| to.starts_with("ext::generated::") && to.contains("OrderService")),
        "{fetch_targets:?}"
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, fetch, ORDER_GET);
    assert_eq!(
        workspace_targets(&dag, ORDER_GET),
        vec!["server/handlers.go::orderServer.Get"]
    );
    assert_eq!(
        workspace_targets(&dag, ADMIN_GET),
        vec!["server/handlers.go::adminServer.Get"]
    );
}

/// Java files of the end-to-end bridge tests: two `ImplBase` servers, a client obtaining its
/// stub from `newBlockingStub` into a `var`, builder chains, and a workspace
/// `com.acme.app.model.Order` that only shares a message's name.
const JAVA_APP: &[(&str, &str)] = &[
    ("proto/shop/v1/shop.proto", SHOP_PROTO),
    ("proto/common/v1/money.proto", MONEY_PROTO),
    (
        "src/main/java/com/acme/app/OrderServer.java",
        concat!(
            "package com.acme.app;\n\n",
            "import com.acme.shop.v1.GetOrderRequest;\n",
            "import com.acme.shop.v1.Order;\n",
            "import com.acme.shop.v1.OrderServiceGrpc;\n",
            "import io.grpc.stub.StreamObserver;\n\n",
            "public class OrderServer extends OrderServiceGrpc.OrderServiceImplBase {\n",
            "  @Override\n",
            "  public void get(GetOrderRequest req, StreamObserver<Order> obs) {\n",
            "    obs.onNext(Order.newBuilder().setId(req.getId()).build());\n",
            "    obs.onCompleted();\n",
            "  }\n",
            "}\n",
        ),
    ),
    (
        "src/main/java/com/acme/app/AdminServer.java",
        concat!(
            "package com.acme.app;\n\n",
            "import com.acme.shop.v1.AdminServiceGrpc;\n",
            "import com.acme.shop.v1.GetOrderRequest;\n",
            "import com.acme.shop.v1.Order;\n",
            "import io.grpc.stub.StreamObserver;\n\n",
            "public class AdminServer extends AdminServiceGrpc.AdminServiceImplBase {\n",
            "  @Override\n",
            "  public void get(GetOrderRequest req, StreamObserver<Order> obs) {\n",
            "    obs.onCompleted();\n",
            "  }\n",
            "}\n",
        ),
    ),
    (
        "src/main/java/com/acme/app/OrderClient.java",
        concat!(
            "package com.acme.app;\n\n",
            "import com.acme.app.model.Order;\n",
            "import com.acme.shop.v1.GetOrderRequest;\n",
            "import com.acme.shop.v1.OrderServiceGrpc;\n",
            "import io.grpc.ManagedChannel;\n\n",
            "public class OrderClient {\n",
            "  long fetch(ManagedChannel ch) {\n",
            "    var stub = OrderServiceGrpc.newBlockingStub(ch);\n",
            "    com.acme.shop.v1.Order o = stub.get(GetOrderRequest.newBuilder().setId(\"1\").build());\n",
            "    return o.getTotal().getUnits();\n",
            "  }\n\n",
            "  String local(Order o) {\n",
            "    return o.get();\n",
            "  }\n",
            "}\n",
        ),
    ),
    (
        "src/main/java/com/acme/app/model/Order.java",
        "package com.acme.app.model;\n\npublic class Order {\n  private String id;\n\n  public String get() {\n    return id;\n  }\n}\n",
    ),
];

/// XL-7, XL-11 (Java): `var stub = FooGrpc.newBlockingStub(ch); stub.get(..)` reaches exactly
/// `OrderService.Get`; each rpc reaches exactly its `ImplBase` subclass's override; builder
/// chains (`newBuilder().setId(..).build()`) are reported link by link on the message, none
/// dropped; a workspace class sharing a message's name is not bridged.
#[test]
fn java_grpc_client_and_server_bridge_end_to_end() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "java_grpc_client_and_server_bridge_end_to_end",
        &polyglot_registry(),
        JAVA_APP,
    );
    let fetch = "src/main/java/com/acme/app/OrderClient.java::com/acme/app/OrderClient.fetch";
    assert_eq!(workspace_targets(&dag, fetch), vec![ORDER_GET]);
    let fetch_targets = targets(&dag, fetch);
    for member in ["newBuilder", "setId", "build"] {
        let id =
            format!("ext::generated::proto/shop/v1/shop.proto::shop.v1.GetOrderRequest.{member}");
        assert!(
            fetch_targets.contains(&id.as_str()),
            "{id}: {fetch_targets:?}"
        );
    }
    assert!(
        fetch_targets
            .contains(&"ext::generated::proto/common/v1/money.proto::common.v1.Money.getUnits"),
        "{fetch_targets:?}"
    );
    assert_eq!(
        workspace_targets(&dag, ORDER_GET),
        vec!["src/main/java/com/acme/app/OrderServer.java::com/acme/app/OrderServer.get"]
    );
    assert_eq!(
        workspace_targets(&dag, ADMIN_GET),
        vec!["src/main/java/com/acme/app/AdminServer.java::com/acme/app/AdminServer.get"]
    );
    assert_eq!(
        workspace_targets(
            &dag,
            "src/main/java/com/acme/app/OrderClient.java::com/acme/app/OrderClient.local"
        ),
        vec!["src/main/java/com/acme/app/model/Order.java::com/acme/app/model/Order.get"]
    );
    let server_get = "src/main/java/com/acme/app/OrderServer.java::com/acme/app/OrderServer.get";
    assert!(
        targets(&dag, server_get)
            .contains(&"ext::generated::proto/shop/v1/shop.proto::shop.v1.Order.build"),
        "{:?}",
        targets(&dag, server_get)
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// grpc-java's `OrderServiceGrpc.java` checked in beside the `.proto` is workspace code: the
/// client's stub calls go to it alone, never also to the rpc, and the rpc still reaches
/// exactly the implementation.
#[test]
fn java_checked_in_grpc_class_has_no_competing_targets() {
    let mut files = JAVA_APP.to_vec();
    files.push((
        "src/main/java/com/acme/shop/v1/OrderServiceGrpc.java",
        concat!(
            "package com.acme.shop.v1;\n\n",
            "public final class OrderServiceGrpc {\n",
            "  public static OrderServiceBlockingStub newBlockingStub(io.grpc.Channel channel) {\n",
            "    return new OrderServiceBlockingStub(channel);\n",
            "  }\n\n",
            "  public abstract static class OrderServiceImplBase {\n",
            "    public void get(GetOrderRequest request, io.grpc.stub.StreamObserver<Order> obs) {}\n",
            "  }\n\n",
            "  public static final class OrderServiceBlockingStub {\n",
            "    private final io.grpc.Channel channel;\n\n",
            "    OrderServiceBlockingStub(io.grpc.Channel channel) {\n",
            "      this.channel = channel;\n",
            "    }\n\n",
            "    public Order get(GetOrderRequest request) {\n",
            "      return io.grpc.stub.ClientCalls.blockingUnaryCall(channel, null, null, request);\n",
            "    }\n",
            "  }\n",
            "}\n",
        ),
    ));
    let dag = uhdiff_test_harness::build_calls_dag(
        "java_checked_in_grpc_class_has_no_competing_targets",
        &polyglot_registry(),
        &files,
    );
    let fetch = "src/main/java/com/acme/app/OrderClient.java::com/acme/app/OrderClient.fetch";
    let grpc =
        "src/main/java/com/acme/shop/v1/OrderServiceGrpc.java::com/acme/shop/v1/OrderServiceGrpc";
    assert_eq!(
        workspace_targets(&dag, fetch),
        vec![
            format!("{grpc}$OrderServiceBlockingStub.get").as_str(),
            format!("{grpc}.newBlockingStub").as_str(),
        ]
    );
    assert!(
        !targets(&dag, fetch)
            .iter()
            .any(|to| to.starts_with("ext::generated::") && to.contains("OrderService")),
        "{:?}",
        targets(&dag, fetch)
    );
    assert!(
        workspace_targets(&dag, ORDER_GET)
            .contains(&"src/main/java/com/acme/app/OrderServer.java::com/acme/app/OrderServer.get"),
        "{:?}",
        workspace_targets(&dag, ORDER_GET)
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        ORDER_GET,
        "src/main/java/com/acme/app/AdminServer.java::com/acme/app/AdminServer.get",
    );
}

/// XL-3, XL-7 (Rust): a tonic client from `FooClient::connect(addr).await?` or
/// `FooClient::new(channel)` reaches exactly `OrderService.Get`, through a package mounted at
/// a module path ending in the package's segments; each rpc reaches exactly the
/// `#[tonic::async_trait] impl Foo for MyFoo` method; a workspace `Order` with a `get`
/// method is not bridged.
#[test]
fn rust_tonic_client_and_server_bridge_end_to_end() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "rust_tonic_client_and_server_bridge_end_to_end",
        &polyglot_registry(),
        &[
            (
                "Cargo.toml",
                "[package]\nname = \"shop\"\nversion = \"0.1.0\"\nedition = \"2021\"\n",
            ),
            ("proto/shop/v1/shop.proto", SHOP_PROTO),
            ("proto/common/v1/money.proto", MONEY_PROTO),
            (
                "src/lib.rs",
                concat!(
                    "pub mod shop {\n",
                    "    pub mod v1 {\n",
                    "        tonic::include_proto!(\"shop.v1\");\n",
                    "    }\n",
                    "}\n",
                    "pub mod client;\n",
                    "pub mod model;\n",
                    "pub mod server;\n",
                ),
            ),
            (
                "src/client.rs",
                concat!(
                    "use crate::model::Order;\n",
                    "use crate::shop::v1::order_service_client::OrderServiceClient;\n",
                    "use crate::shop::v1::GetOrderRequest;\n",
                    "use tonic::transport::Channel;\n\n",
                    "pub async fn fetch(addr: String) -> Result<String, tonic::Status> {\n",
                    "    let mut client = OrderServiceClient::connect(addr).await.unwrap();\n",
                    "    let order = client.get(GetOrderRequest { id: \"1\".to_owned() }).await?;\n",
                    "    Ok(order.into_inner().id)\n",
                    "}\n\n",
                    "pub async fn fetch_on(channel: Channel) {\n",
                    "    let mut client = OrderServiceClient::new(channel);\n",
                    "    let _ = client.get(GetOrderRequest::default()).await;\n",
                    "}\n\n",
                    "pub fn local(order: &Order) -> String {\n",
                    "    order.get()\n",
                    "}\n",
                ),
            ),
            (
                "src/server.rs",
                concat!(
                    "use crate::shop::v1::admin_service_server::AdminService;\n",
                    "use crate::shop::v1::order_service_server::OrderService;\n",
                    "use crate::shop::v1::{GetOrderRequest, Order};\n",
                    "use tonic::{Request, Response, Status};\n\n",
                    "pub struct MyOrders;\n",
                    "pub struct MyAdmin;\n\n",
                    "#[tonic::async_trait]\n",
                    "impl OrderService for MyOrders {\n",
                    "    async fn get(&self, req: Request<GetOrderRequest>) -> Result<Response<Order>, Status> {\n",
                    "        let req = req.into_inner();\n",
                    "        Ok(Response::new(Order { id: req.id, total: None }))\n",
                    "    }\n",
                    "}\n\n",
                    "#[tonic::async_trait]\n",
                    "impl AdminService for MyAdmin {\n",
                    "    async fn get(&self, _req: Request<GetOrderRequest>) -> Result<Response<Order>, Status> {\n",
                    "        Err(Status::unimplemented(\"admin\"))\n",
                    "    }\n",
                    "}\n",
                ),
            ),
            (
                "src/model.rs",
                "pub struct Order {\n    pub id: String,\n}\n\nimpl Order {\n    pub fn get(&self) -> String {\n        self.id.clone()\n    }\n}\n",
            ),
        ],
    );
    for client in ["src/client.rs::fetch", "src/client.rs::fetch_on"] {
        assert_eq!(workspace_targets(&dag, client), vec![ORDER_GET], "{client}");
    }
    assert!(
        targets(&dag, "src/client.rs::fetch")
            .contains(&"ext::generated::proto/shop/v1/shop.proto::shop.v1.OrderService.connect"),
        "{:?}",
        targets(&dag, "src/client.rs::fetch")
    );
    assert_eq!(
        workspace_targets(&dag, ORDER_GET),
        vec!["src/server.rs::MyOrders.get"]
    );
    assert_eq!(
        workspace_targets(&dag, ADMIN_GET),
        vec!["src/server.rs::MyAdmin.get"]
    );
    assert_eq!(
        workspace_targets(&dag, "src/client.rs::local"),
        vec!["src/model.rs::Order.get"]
    );
}

/// XL-10: the same `.proto` checked in twice (a vendored `third_party/` copy) makes a stub
/// call and the implementation link to both copies of the rpc, each only `possible`
/// (`alternative-definition`), never certain.
#[test]
fn vendored_duplicate_proto_edges_are_possible() {
    let proto = concat!(
        "syntax = \"proto3\";\n",
        "package user.v1;\n",
        "option java_package = \"com.acme.user.v1\";\n",
        "option java_multiple_files = true;\n",
        "message GetUserRequest { string id = 1; }\n",
        "message User { string name = 1; }\n",
        "service UserService {\n",
        "  rpc GetUser(GetUserRequest) returns (User);\n",
        "}\n",
    );
    let dag = uhdiff_test_harness::build_calls_dag(
        "vendored_duplicate_proto_edges_are_possible",
        &polyglot_registry(),
        &[
            ("proto/user.proto", proto),
            ("third_party/proto/user.proto", proto),
            (
                "src/main/java/app/S.java",
                concat!(
                    "package app;\n\n",
                    "import com.acme.user.v1.GetUserRequest;\n",
                    "import com.acme.user.v1.User;\n",
                    "import com.acme.user.v1.UserServiceGrpc;\n\n",
                    "public class S extends UserServiceGrpc.UserServiceImplBase {\n",
                    "  @Override\n",
                    "  public void getUser(GetUserRequest req, io.grpc.stub.StreamObserver<User> obs) {}\n\n",
                    "  void call(UserServiceGrpc.UserServiceBlockingStub stub, GetUserRequest req) {\n",
                    "    stub.getUser(req);\n",
                    "  }\n",
                    "}\n",
                ),
            ),
        ],
    );
    let possible = Confidence::Possible;
    for rpc in [
        "proto/user.proto::UserService.GetUser",
        "third_party/proto/user.proto::UserService.GetUser",
    ] {
        uhdiff_test_harness::assert_edge_confidence(
            &dag,
            "src/main/java/app/S.java::app/S.call",
            rpc,
            possible,
        );
        uhdiff_test_harness::assert_edge_confidence(
            &dag,
            rpc,
            "src/main/java/app/S.java::app/S.getUser",
            possible,
        );
        assert_no_certain_edge(&dag, "src/main/java/app/S.java::app/S.call", rpc);
        assert_no_certain_edge(&dag, rpc, "src/main/java/app/S.java::app/S.getUser");
    }
}

/// XL-12: protobuf resolves a relative type name from the innermost package outward, so
/// `User` written in `package a.sub` is `a.User` from another file (not `b.User`).
#[test]
fn proto_reference_resolves_through_enclosing_package() {
    let dag = build_types_dag(
        "proto_reference_resolves_through_enclosing_package",
        &[
            (
                "a/user.proto",
                "syntax = \"proto3\";\npackage a;\nmessage User { string n = 1; }\n",
            ),
            (
                "b/user.proto",
                "syntax = \"proto3\";\npackage b;\nmessage User { string n = 1; }\n",
            ),
            (
                "c/svc.proto",
                concat!(
                    "syntax = \"proto3\";\n",
                    "package a.sub;\n",
                    "import \"a/user.proto\";\n",
                    "import \"b/user.proto\";\n",
                    "message Holder { User u = 1; b.User v = 2; }\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "c/svc.proto::a.sub.Holder", "a/user.proto::a.User");
    assert_edge(&dag, "c/svc.proto::a.sub.Holder", "b/user.proto::b.User");
}

/// Files of [`go_structural_servers_and_relative_go_package`].
const STRUCTURAL_GO_APP: &[(&str, &str)] = &[
    ("go.mod", "module github.com/acme/app\n\ngo 1.22\n"),
    (
        "proto/remote_execution.proto",
        concat!(
            "syntax = \"proto3\";\n",
            "package build.bazel.remote.execution.v2;\n",
            "option go_package = \"remote_execution\";\n",
            "message GetActionResultRequest { string id = 1; }\n",
            "message UpdateActionResultRequest { string id = 1; }\n",
            "message ActionResult { string id = 1; }\n",
            "service ActionCache {\n",
            "  rpc GetActionResult(GetActionResultRequest) returns (ActionResult) {}\n",
            "  rpc UpdateActionResult(UpdateActionResultRequest) returns (ActionResult) {}\n",
            "}\n",
        ),
    ),
    (
        "proto/bytestream.proto",
        concat!(
            "syntax = \"proto3\";\n",
            "package google.bytestream;\n",
            "option go_package = \"bytestream\";\n",
            "message ReadRequest { string name = 1; }\n",
            "message ReadResponse { bytes data = 1; }\n",
            "service ByteStream {\n",
            "  rpc Read(ReadRequest) returns (stream ReadResponse);\n",
            "}\n",
        ),
    ),
    (
        "server/server.go",
        concat!(
            "package server\n\n",
            "import (\n",
            "\t\"context\"\n\n",
            "\trepb \"github.com/acme/app/proto/remote_execution\"\n",
            "\t\"google.golang.org/grpc\"\n",
            ")\n\n",
            "type ActionCacheServer struct{ n int }\n\n",
            "func (s *ActionCacheServer) GetActionResult(ctx context.Context, req *repb.GetActionResultRequest) (*repb.ActionResult, error) {\n",
            "\treturn nil, nil\n",
            "}\n\n",
            "func (s *ActionCacheServer) UpdateActionResult(ctx context.Context, req *repb.UpdateActionResultRequest) (*repb.ActionResult, error) {\n",
            "\treturn nil, nil\n",
            "}\n\n",
            "type halfServer struct{}\n\n",
            "func (h *halfServer) GetActionResult(ctx context.Context, req *repb.GetActionResultRequest) (*repb.ActionResult, error) {\n",
            "\treturn nil, nil\n",
            "}\n\n",
            "type wrapper struct{ c repb.ActionCacheClient }\n\n",
            "func (w *wrapper) GetActionResult(ctx context.Context, req *repb.GetActionResultRequest, opts ...grpc.CallOption) (*repb.ActionResult, error) {\n",
            "\treturn w.c.GetActionResult(ctx, req, opts...)\n",
            "}\n\n",
            "func (w *wrapper) UpdateActionResult(ctx context.Context, req *repb.UpdateActionResultRequest, opts ...grpc.CallOption) (*repb.ActionResult, error) {\n",
            "\treturn w.c.UpdateActionResult(ctx, req, opts...)\n",
            "}\n",
        ),
    ),
    (
        "client/read.go",
        concat!(
            "package client\n\n",
            "import (\n",
            "\t\"context\"\n\n",
            "\tbspb \"google.golang.org/genproto/googleapis/bytestream\"\n",
            ")\n\n",
            "func Read(ctx context.Context, c bspb.ByteStreamClient) {\n",
            "\tc.Read(ctx, &bspb.ReadRequest{})\n",
            "}\n",
        ),
    ),
];

/// Go servers registered through an interface-typed value (no generated base embedded) and a
/// relative `go_package` (Bazel: the BUILD `importpath` ends in the `.proto`'s directory and
/// the `go_package`): a type with a method for every rpc of the service, taking proto
/// messages, is a `possible` implementation; one missing an rpc is not, nor is a client
/// wrapper (`...grpc.CallOption`). The relative `go_package` never matches another module's
/// package of the same last segment (`google.golang.org/genproto/googleapis/bytestream`).
#[test]
fn go_structural_servers_and_relative_go_package() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "go_structural_servers_and_relative_go_package",
        &polyglot_registry(),
        STRUCTURAL_GO_APP,
    );
    let get = "proto/remote_execution.proto::ActionCache.GetActionResult";
    let update = "proto/remote_execution.proto::ActionCache.UpdateActionResult";
    let possible = Confidence::Possible;
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        get,
        "server/server.go::ActionCacheServer.GetActionResult",
        possible,
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        update,
        "server/server.go::ActionCacheServer.UpdateActionResult",
        possible,
    );
    assert_eq!(
        workspace_targets(&dag, get),
        vec!["server/server.go::ActionCacheServer.GetActionResult"]
    );
    // The wrapper's calls through its `repb.ActionCacheClient` field reach the rpcs.
    assert_eq!(
        workspace_targets(&dag, "server/server.go::wrapper.GetActionResult"),
        vec![get]
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "client/read.go::client.Read",
        "proto/bytestream.proto::ByteStream.Read",
    );
}

/// The proto of the facade and structural tests.
const USER_PROTO: &str = concat!(
    "syntax = \"proto3\";\n",
    "package user.v1;\n",
    "option go_package = \"example.com/app/gen/userpb;userpb\";\n",
    "message GetUserRequest { string id = 1; }\n",
    "message User { string name = 1; }\n",
    "service UserService {\n",
    "  rpc GetUser(GetUserRequest) returns (User);\n",
    "}\n",
);

/// A Go type with `UserService`'s method set and nothing else: a server only by its shape.
const USER_LOOKALIKE: &str = concat!(
    "package shape\n\n",
    "import (\n",
    "\t\"context\"\n\n",
    "\t\"example.com/app/gen/userpb\"\n",
    ")\n\n",
    "type lookalike struct{}\n\n",
    "func (l *lookalike) GetUser(ctx context.Context, req *userpb.GetUserRequest) (*userpb.User, error) {\n",
    "\treturn nil, nil\n",
    "}\n",
);

const USER_GET: &str = "proto/user.proto::UserService.GetUser";

/// XL3-R1: a client-side facade (a struct holding the generated client, with the rpc's
/// method names and signatures) forwards the rpc; it never implements it. The rpc gets no
/// edge to the facade, so the two do not collapse into a cycle.
#[test]
fn go_client_facade_is_never_an_rpc_implementation() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "go_client_facade_is_never_an_rpc_implementation",
        &polyglot_registry(),
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            ("proto/user.proto", USER_PROTO),
            (
                "api/facade.go",
                concat!(
                    "package api\n\n",
                    "import (\n",
                    "\t\"context\"\n\n",
                    "\t\"example.com/app/gen/userpb\"\n",
                    ")\n\n",
                    "type UserAPI struct {\n",
                    "\tc userpb.UserServiceClient\n",
                    "}\n\n",
                    "func (a *UserAPI) GetUser(ctx context.Context, req *userpb.GetUserRequest) (*userpb.User, error) {\n",
                    "\treturn a.c.GetUser(ctx, req)\n",
                    "}\n\n",
                    "func Use(ctx context.Context, a *UserAPI) {\n",
                    "\ta.GetUser(ctx, &userpb.GetUserRequest{})\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_eq!(
        workspace_targets(&dag, "api/facade.go::UserAPI.GetUser"),
        vec![USER_GET]
    );
    assert_eq!(workspace_targets(&dag, USER_GET), Vec::<&str>::new());
    assert!(dag.intra_scc_edges.is_empty(), "{:?}", dag.intra_scc_edges);
    assert_eq!(
        workspace_targets(&dag, "api/facade.go::api.Use"),
        vec!["api/facade.go::UserAPI.GetUser"]
    );
}

/// XL3-R1: a method set alone is no proof. A type that merely has the service's methods is
/// a `possible` implementation only while nothing in the workspace is evidenced to serve
/// the service; next to a registered server it gets no edge at all.
#[test]
fn go_structural_lookalike_yields_to_an_evidenced_server() {
    let base: &[(&str, &str)] = &[
        ("go.mod", "module example.com/app\n\ngo 1.22\n"),
        ("proto/user.proto", USER_PROTO),
        ("shape/shape.go", USER_LOOKALIKE),
    ];
    let alone = uhdiff_test_harness::build_calls_dag(
        "go_structural_lookalike_alone",
        &polyglot_registry(),
        base,
    );
    uhdiff_test_harness::assert_possible_edge(
        &alone,
        USER_GET,
        "shape/shape.go::lookalike.GetUser",
        PossibleReason::DispatchNoEvidence,
    );

    let mut files = base.to_vec();
    files.push((
        "server/server.go",
        concat!(
            "package server\n\n",
            "import (\n",
            "\t\"context\"\n\n",
            "\t\"example.com/app/gen/userpb\"\n",
            "\t\"google.golang.org/grpc\"\n",
            ")\n\n",
            "type registered struct{}\n\n",
            "func (r *registered) GetUser(ctx context.Context, req *userpb.GetUserRequest) (*userpb.User, error) {\n",
            "\treturn nil, nil\n",
            "}\n\n",
            "func Register(s *grpc.Server) {\n",
            "\tuserpb.RegisterUserServiceServer(s, &registered{})\n",
            "}\n",
        ),
    ));
    let dag = uhdiff_test_harness::build_calls_dag(
        "go_structural_lookalike_yields_to_an_evidenced_server",
        &polyglot_registry(),
        &files,
    );
    assert_eq!(
        workspace_targets(&dag, USER_GET),
        vec!["server/server.go::registered.GetUser"]
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        USER_GET,
        "server/server.go::registered.GetUser",
        Confidence::Certain,
    );
}

/// Servers proven by registration, by the service descriptor and by conversion, over a `.proto` without `go_package`.
const REGISTERED_GO_APP: &[(&str, &str)] = &[
    ("go.mod", "module github.com/acme/app\n\ngo 1.22\n"),
    (
        "proto/index.proto",
        "syntax = \"proto3\";\npackage index;\nmessage IndexRequest { string id = 1; }\nmessage IndexResponse { string id = 1; }\n",
    ),
    (
        "proto/codesearch_service.proto",
        concat!(
            "syntax = \"proto3\";\n",
            "import \"proto/index.proto\";\n",
            "package codesearch.service;\n",
            "option go_package = \"codesearch_service\";\n",
            "service CodesearchService {\n",
            "  rpc Index(index.IndexRequest) returns (index.IndexResponse);\n",
            "}\n",
            "service Admin {\n",
            "  rpc Ping(index.IndexRequest) returns (index.IndexResponse);\n",
            "}\n",
            "service Stats {\n",
            "  rpc Count(index.IndexRequest) returns (index.IndexResponse);\n",
            "}\n",
            "service Unserved {\n",
            "  rpc Never(index.IndexRequest) returns (index.IndexResponse);\n",
            "}\n",
        ),
    ),
    (
        "server/impl.go",
        concat!(
            "package server\n\n",
            "import (\n",
            "\t\"context\"\n\n",
            "\tinpb \"github.com/acme/app/proto/index\"\n",
            "\tcspb \"github.com/acme/app/proto/codesearch_service\"\n",
            ")\n\n",
            "type codesearchServer struct{ n int }\n\n",
            "func NewCodesearchServer() *codesearchServer { return &codesearchServer{} }\n\n",
            "func (css *codesearchServer) Index(ctx context.Context, req *inpb.IndexRequest) (*inpb.IndexResponse, error) {\n",
            "\treq.GetId()\n",
            "\treturn nil, nil\n",
            "}\n\n",
            "type adminServer struct{}\n\n",
            "var _ cspb.AdminServer = (*adminServer)(nil)\n\n",
            "func (a *adminServer) Ping(ctx context.Context, req *inpb.IndexRequest) (*inpb.IndexResponse, error) {\n",
            "\treturn nil, nil\n",
            "}\n\n",
            "type statsServer struct{}\n\n",
            "func (s *statsServer) Count(ctx context.Context, req *inpb.IndexRequest) (*inpb.IndexResponse, error) {\n",
            "\treturn nil, nil\n",
            "}\n\n",
            "type holder struct{ c cspb.UnservedClient }\n\n",
            "func (h *holder) Never(ctx context.Context, req *inpb.IndexRequest) (*inpb.IndexResponse, error) {\n",
            "\treturn h.c.Never(ctx, req)\n",
            "}\n",
        ),
    ),
    (
        "cmd/main.go",
        concat!(
            "package main\n\n",
            "import (\n",
            "\t\"github.com/acme/app/server\"\n",
            "\tcspb \"github.com/acme/app/proto/codesearch_service\"\n",
            "\t\"google.golang.org/grpc\"\n",
            ")\n\n",
            "func run(s *grpc.Server) {\n",
            "\tsrv := server.NewCodesearchServer()\n",
            "\tcspb.RegisterCodesearchServiceServer(s, srv)\n",
            "\ts.RegisterService(&cspb.Stats_ServiceDesc, server.NewStats())\n",
            "}\n",
        ),
    ),
    (
        "server/stats.go",
        "package server\n\nfunc NewStats() *statsServer { return &statsServer{} }\n",
    ),
];

/// XL3-3: a Go server that embeds no generated base is proven by what the source does with
/// it: passed to the service's registration function (directly, or as the result of a
/// constructor in another file), registered through the service descriptor, or converted to
/// the generated server interface. The messages come from a `.proto` without `go_package`
/// (Bazel style): its package is named by the file, and its accessors are `generated`.
#[test]
fn go_registration_and_conversion_prove_servers() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "go_registration_and_conversion_prove_servers",
        &polyglot_registry(),
        REGISTERED_GO_APP,
    );
    let service = "proto/codesearch_service.proto";
    for (rpc, method) in [
        ("CodesearchService.Index", "codesearchServer.Index"),
        ("Admin.Ping", "adminServer.Ping"),
        ("Stats.Count", "statsServer.Count"),
    ] {
        let from = format!("{service}::{rpc}");
        let to = format!("server/impl.go::{method}");
        assert_eq!(workspace_targets(&dag, &from), vec![to.as_str()], "{rpc}");
        uhdiff_test_harness::assert_edge_confidence(&dag, &from, &to, Confidence::Certain);
    }
    // A type holding the service's client forwards it, whatever its methods look like.
    assert_eq!(
        workspace_targets(&dag, &format!("{service}::Unserved.Never")),
        Vec::<&str>::new()
    );
    uhdiff_test_harness::assert_external_edge(
        &dag,
        "server/impl.go::codesearchServer.Index",
        "generated::proto/index.proto::index.IndexRequest.GetId",
    );
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to.starts_with("ext::github.com/acme/app/proto/")),
        "{:?}",
        dag.edges
    );
}

/// A client and a server of the four rpc kinds.
const STREAMING_GO_APP: &[(&str, &str)] = &[
    ("go.mod", "module example.com/app\n\ngo 1.22\n"),
    (
        "proto/chat.proto",
        concat!(
            "syntax = \"proto3\";\n",
            "package chat.v1;\n",
            "option go_package = \"example.com/app/gen/chatpb;chatpb\";\n",
            "message Msg { string text = 1; }\n",
            "service Chat {\n",
            "  rpc Unary(Msg) returns (Msg);\n",
            "  rpc ServerStream(Msg) returns (stream Msg);\n",
            "  rpc ClientStream(stream Msg) returns (Msg);\n",
            "  rpc Bidi(stream Msg) returns (stream Msg);\n",
            "}\n",
        ),
    ),
    (
        "client/client.go",
        concat!(
            "package client\n\n",
            "import (\n",
            "\t\"context\"\n\n",
            "\t\"example.com/app/gen/chatpb\"\n",
            "\t\"google.golang.org/grpc\"\n",
            ")\n\n",
            "func Run(ctx context.Context, conn *grpc.ClientConn) {\n",
            "\tc := chatpb.NewChatClient(conn)\n",
            "\tu, _ := c.Unary(ctx, &chatpb.Msg{})\n",
            "\tu.GetText()\n",
            "\tss, _ := c.ServerStream(ctx, &chatpb.Msg{})\n",
            "\tm, _ := ss.Recv()\n",
            "\tm.GetText()\n",
            "\tcs, _ := c.ClientStream(ctx)\n",
            "\tcs.Send(&chatpb.Msg{})\n",
            "\tcs.CloseAndRecv()\n",
            "\tbs, _ := c.Bidi(ctx)\n",
            "\tbs.Send(&chatpb.Msg{})\n",
            "\tbs.CloseSend()\n",
            "}\n",
        ),
    ),
    (
        "server/server.go",
        concat!(
            "package server\n\n",
            "import (\n",
            "\t\"context\"\n\n",
            "\t\"example.com/app/gen/chatpb\"\n",
            ")\n\n",
            "type srv struct {\n",
            "\tchatpb.UnimplementedChatServer\n",
            "}\n\n",
            "func (s *srv) Unary(ctx context.Context, m *chatpb.Msg) (*chatpb.Msg, error) { return m, nil }\n",
            "func (s *srv) ServerStream(m *chatpb.Msg, stream chatpb.Chat_ServerStreamServer) error {\n",
            "\treturn stream.Send(m)\n",
            "}\n",
            "func (s *srv) ClientStream(stream chatpb.Chat_ClientStreamServer) error {\n",
            "\tm, _ := stream.Recv()\n",
            "\tm.GetText()\n",
            "\treturn stream.SendAndClose(m)\n",
            "}\n",
            "func (s *srv) Bidi(stream chatpb.Chat_BidiServer) error { return nil }\n",
        ),
    ),
];

/// XL3-1 (Go): a streaming stub method returns the runtime's stream, not the message.
/// `Recv` on it yields the message (so the chain goes on, typed); every other member is a
/// boundary on the grpc stream type, never an invented member of the message. The legacy
/// per-rpc server stream names are those same runtime types.
#[test]
fn go_streaming_stubs_are_typed_by_rpc_kind() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "go_streaming_stubs_are_typed_by_rpc_kind",
        &polyglot_registry(),
        STREAMING_GO_APP,
    );
    let run = "client/client.go::client.Run";
    let rpc = |name: &str| format!("proto/chat.proto::Chat.{name}");
    let mut expected: Vec<String> = ["Bidi", "ClientStream", "ServerStream", "Unary"]
        .iter()
        .map(|name| rpc(name))
        .collect();
    expected.sort_unstable();
    assert_eq!(workspace_targets(&dag, run), expected);
    let run_targets = targets(&dag, run);
    let grpc = "ext::google.golang.org/grpc.";
    for boundary in [
        "ServerStreamingClient.Recv",
        "ClientStreamingClient.Send",
        "ClientStreamingClient.CloseAndRecv",
        "BidiStreamingClient.Send",
        "BidiStreamingClient.CloseSend",
    ] {
        let id = format!("{grpc}{boundary}");
        assert!(run_targets.contains(&id.as_str()), "{id}: {run_targets:?}");
    }
    // `m, _ := ss.Recv(); m.GetText()` and `u.GetText()`: the message's accessor, twice.
    let get_text = "ext::generated::proto/chat.proto::chat.v1.Msg.GetText";
    let lines: Vec<u32> = dag
        .edges
        .iter()
        .filter(|edge| edge.from == run && edge.to == get_text)
        .flat_map(|edge| edge.call_lines.clone())
        .collect();
    assert_eq!(lines, vec![13, 16], "{run_targets:?}");
    let server_targets = targets(&dag, "server/server.go::srv.ServerStream");
    assert!(
        server_targets.contains(&"ext::google.golang.org/grpc.ServerStreamingServer.Send"),
        "{server_targets:?}"
    );
    let upload_targets = targets(&dag, "server/server.go::srv.ClientStream");
    for id in [
        "ext::google.golang.org/grpc.ClientStreamingServer.Recv",
        "ext::google.golang.org/grpc.ClientStreamingServer.SendAndClose",
        get_text,
    ] {
        assert!(upload_targets.contains(&id), "{id}: {upload_targets:?}");
    }
    // Nothing is an invented member of the message.
    for invented in [
        "Msg.Recv",
        "Msg.Send",
        "Msg.CloseAndRecv",
        "Msg.CloseSend",
        "Msg.SendAndClose",
    ] {
        assert!(
            !dag.edges.iter().any(|edge| edge.to.ends_with(invented)),
            "{invented}: {:?}",
            dag.edges
        );
    }
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// Python gRPC (`grpcio`): `<stem>_pb2_grpc.FooStub(channel).Method(..)` invokes the rpc; a
/// subclass of `FooServicer` implements it (and a class that is none does not); a
/// server-streaming call returns the call object, not the message.
#[test]
fn python_grpc_stub_and_servicer_bridge_end_to_end() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "python_grpc_stub_and_servicer_bridge_end_to_end",
        &polyglot_registry(),
        &[
            (
                "proto/user.proto",
                concat!(
                    "syntax = \"proto3\";\n",
                    "package user.v1;\n",
                    "message Req { string id = 1; }\n",
                    "message User { string name = 1; }\n",
                    "service UserService {\n",
                    "  rpc GetUser(Req) returns (User);\n",
                    "  rpc ListUsers(Req) returns (stream User);\n",
                    "}\n",
                ),
            ),
            ("app/__init__.py", ""),
            (
                "app/main.py",
                concat!(
                    "import grpc\n",
                    "from gen import user_pb2\n",
                    "from gen import user_pb2_grpc\n\n\n",
                    "class Impl(user_pb2_grpc.UserServiceServicer):\n",
                    "    def GetUser(self, request, context):\n",
                    "        return user_pb2.User(name=request.id)\n\n\n",
                    "class Lookalike:\n",
                    "    def GetUser(self, request, context):\n",
                    "        return None\n\n\n",
                    "def client():\n",
                    "    ch = grpc.insecure_channel(\"x\")\n",
                    "    stub = user_pb2_grpc.UserServiceStub(ch)\n",
                    "    stub.GetUser(user_pb2.Req(id=\"1\"))\n",
                    "    call = stub.ListUsers(user_pb2.Req())\n",
                    "    call.cancel()\n",
                    "    for user in stub.ListUsers(user_pb2.Req()):\n",
                    "        user.SerializeToString()\n",
                    "    stub.GetUser.future(user_pb2.Req())\n\n\n",
                    "def serve(server):\n",
                    "    user_pb2_grpc.add_UserServiceServicer_to_server(Impl(), server)\n",
                ),
            ),
        ],
    );
    let get = "proto/user.proto::UserService.GetUser";
    let list = "proto/user.proto::UserService.ListUsers";
    assert_eq!(
        workspace_targets(&dag, "app/main.py::client"),
        vec![get, list]
    );
    assert_eq!(
        workspace_targets(&dag, get),
        vec!["app/main.py::Impl.GetUser"]
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        get,
        "app/main.py::Impl.GetUser",
        Confidence::Certain,
    );
    let client_targets = targets(&dag, "app/main.py::client");
    // The stream is the call object, its elements the message, and `stub.GetUser.future(...)`
    // bridges directly to the RPC rather than stopping at `UnaryUnaryMultiCallable.future`.
    for boundary in [
        "ext::grpc.Call.cancel",
        "ext::generated::proto/user.proto::user.v1.User.SerializeToString",
    ] {
        assert!(
            client_targets.contains(&boundary),
            "{boundary}: {client_targets:?} {:?}",
            dag.unresolved_internal
        );
    }
    assert!(
        !client_targets.contains(&"ext::grpc.UnaryUnaryMultiCallable.future"),
        "{client_targets:?}"
    );
    let get_lines: Vec<Vec<u32>> = dag
        .edges
        .iter()
        .filter(|edge| edge.from == "app/main.py::client" && edge.to == get)
        .map(|edge| edge.call_lines.clone())
        .collect();
    assert_eq!(get_lines, vec![vec![19, 24]]);
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to.ends_with("User.cancel") || edge.to.ends_with("User.future")),
        "{:?}",
        dag.edges
    );
    uhdiff_test_harness::assert_external_edge(
        &dag,
        "app/main.py::serve",
        "generated::proto/user.proto::user.v1.add_UserServiceServicer_to_server",
    );
}

/// XL3-4 (Python): generated modules checked in beside the app (`gen/user_pb2_grpc.py`)
/// are workspace code, and still lead from the client to the rpc and on to the servicer:
/// the stub's rpc "methods" are attributes its `__init__` assigns, so the call goes to the
/// rpc itself.
#[test]
fn python_checked_in_stubs_keep_the_bridge() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "python_checked_in_stubs_keep_the_bridge",
        &polyglot_registry(),
        &[
            (
                "proto/user.proto",
                "syntax = \"proto3\";\npackage user.v1;\nmessage Req { string id = 1; }\nservice UserService {\n  rpc GetUser(Req) returns (Req);\n}\n",
            ),
            ("app/__init__.py", ""),
            ("gen/__init__.py", ""),
            (
                "gen/user_pb2_grpc.py",
                concat!(
                    "import grpc\n\n\n",
                    "class UserServiceStub(object):\n",
                    "    def __init__(self, channel):\n",
                    "        self.GetUser = channel.unary_unary('/user.v1.UserService/GetUser')\n\n\n",
                    "class UserServiceServicer(object):\n",
                    "    def GetUser(self, request, context):\n",
                    "        raise NotImplementedError()\n\n\n",
                    "def add_UserServiceServicer_to_server(servicer, server):\n",
                    "    handlers = {'GetUser': grpc.unary_unary_rpc_method_handler(servicer.GetUser)}\n",
                ),
            ),
            (
                "app/main.py",
                concat!(
                    "import grpc\n",
                    "from gen import user_pb2_grpc\n\n\n",
                    "class Impl(user_pb2_grpc.UserServiceServicer):\n",
                    "    def GetUser(self, request, context):\n",
                    "        return request\n\n\n",
                    "def client():\n",
                    "    ch = grpc.insecure_channel(\"x\")\n",
                    "    stub = user_pb2_grpc.UserServiceStub(ch)\n",
                    "    stub.GetUser(None)\n",
                ),
            ),
        ],
    );
    let get = "proto/user.proto::UserService.GetUser";
    assert_edge(&dag, "app/main.py::client", get);
    assert_edge(&dag, get, "app/main.py::Impl.GetUser");
}

/// XL3-6: a `generated` edge from an rpc to its implementation carries the rpc's own line
/// (the edge leaves the `.proto` file; no call site there makes it), as an `override` edge
/// carries the overridden declaration's.
#[test]
fn rpc_to_implementation_edges_carry_the_rpc_line() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "rpc_to_implementation_edges_carry_the_rpc_line",
        &polyglot_registry(),
        GO_APP,
    );
    let lines: Vec<Vec<u32>> = dag
        .edges
        .iter()
        .filter(|edge| edge.from == ORDER_GET && edge.to == "server/handlers.go::orderServer.Get")
        .map(|edge| edge.call_lines.clone())
        .collect();
    // `rpc Get(..)` is line 16 of `SHOP_PROTO`; the Go method is on line 9 of its file.
    assert_eq!(lines, vec![vec![16]]);
}

/// XL3-3 (Bazel): without `go_package`, the Go import path of a `.proto` file's generated
/// code is whatever the `go_proto_library` built from it says (`importpath`). A reference
/// through that path is the proto's; a path no build file binds to the file is not.
#[test]
fn bazel_importpath_names_the_generated_go_package() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "bazel_importpath_names_the_generated_go_package",
        &polyglot_registry(),
        &[
            ("go.mod", "module github.com/acme/app\n\ngo 1.22\n"),
            ("MODULE.bazel", "module(name = \"app\")\n"),
            (
                "api/BUILD.bazel",
                concat!(
                    "load(\"@rules_go//proto:def.bzl\", \"go_proto_library\")\n",
                    "load(\"@rules_proto//proto:defs.bzl\", \"proto_library\")\n\n",
                    "proto_library(\n    name = \"index_proto\",\n    srcs = [\"index.proto\"],\n)\n\n",
                    "go_proto_library(\n    name = \"index_go_proto\",\n",
                    "    importpath = \"github.com/acme/app/gen/ix\",\n",
                    "    proto = \":index_proto\",\n)\n",
                ),
            ),
            (
                "api/index.proto",
                "syntax = \"proto3\";\npackage search.index;\nmessage IndexRequest { string id = 1; }\n",
            ),
            (
                "use/use.go",
                concat!(
                    "package use\n\n",
                    "import (\n",
                    "\tixpb \"github.com/acme/app/gen/ix\"\n",
                    "\totherpb \"github.com/acme/app/gen/other\"\n",
                    ")\n\n",
                    "func Bound(r *ixpb.IndexRequest) string { return r.GetId() }\n\n",
                    "func Unbound(r *otherpb.IndexRequest) string { return r.GetId() }\n",
                ),
            ),
        ],
    );
    let accessor = "ext::generated::api/index.proto::search.index.IndexRequest.GetId";
    assert_eq!(targets(&dag, "use/use.go::use.Bound"), vec![accessor]);
    assert!(
        !targets(&dag, "use/use.go::use.Unbound").contains(&accessor),
        "{:?}",
        targets(&dag, "use/use.go::use.Unbound")
    );
}

/// XL-9 (cgo): `C.f(..)` in a Go file calls the C function `f` the workspace defines. With
/// the C source in the Go package's own directory (cgo compiles it into the package) the
/// edge is certain; a single definition elsewhere is `possible`, since nothing says which
/// library the preamble links. A `static` function, a name defined twice and a name the
/// workspace does not define stay the `ext::C.f` boundary.
#[test]
fn cgo_calls_reach_workspace_c_functions() {
    let mut reg = polyglot_registry();
    reg.register(uhdiff_cpp::CppAdapter::default());
    let dag = uhdiff_test_harness::build_calls_dag(
        "cgo_calls_reach_workspace_c_functions",
        &reg,
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            (
                "native/native.go",
                concat!(
                    "package native\n\n",
                    "// #include \"add.h\"\n",
                    "// #include \"../csrc/lib.h\"\n",
                    "import \"C\"\n\n",
                    "func Beside() int { return int(C.c_add(1, 2)) }\n\n",
                    "func Elsewhere() int { return int(C.c_mul(1, 2)) }\n\n",
                    "func Hidden() int { return int(C.c_static(1)) }\n\n",
                    "func Twice() int { return int(C.c_twice(1)) }\n\n",
                    "func Libc() { C.puts(nil) }\n",
                ),
            ),
            (
                "native/add.c",
                "int c_add(int a, int b) { return a + b; }\n",
            ),
            (
                "csrc/lib.c",
                concat!(
                    "int c_mul(int a, int b) { return a * b; }\n",
                    "static int c_static(int x) { return x; }\n",
                    "int c_twice(int x) { return x; }\n",
                ),
            ),
            ("other/lib.c", "int c_twice(int x) { return x + x; }\n"),
        ],
    );
    assert_eq!(
        workspace_targets(&dag, "native/native.go::native.Beside"),
        vec!["native/add.c::c_add"]
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "native/native.go::native.Beside",
        "native/add.c::c_add",
        Confidence::Certain,
    );
    uhdiff_test_harness::assert_possible_edge(
        &dag,
        "native/native.go::native.Elsewhere",
        "csrc/lib.c::c_mul",
        PossibleReason::FallbackNameMatch,
    );
    for (caller, boundary) in [
        ("Hidden", "ext::C.c_static"),
        ("Twice", "ext::C.c_twice"),
        ("Libc", "ext::C.puts"),
    ] {
        let from = format!("native/native.go::native.{caller}");
        assert_eq!(targets(&dag, &from), vec![boundary], "{from}");
    }
}

/// XL3-R1 (structural fallback): sharing an rpc's name is not handling it. A method taking
/// some other proto message (buildbuddy's `oci.Resolver.Resolve(ctx, name, *rgpb.Platform)`
/// beside kythe's `LinkService.Resolve`), or a request message of the same name from
/// another `.proto` package (`metadata.Server.Find(*mdpb.FindRequest)` beside
/// `IdentifierService.Find(kythe.proto.FindRequest)`), is no candidate; only a method taking the
/// rpc's own request is one, and then only `possible`.
#[test]
fn go_structural_candidates_take_the_rpc_request() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "go_structural_candidates_take_the_rpc_request",
        &polyglot_registry(),
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            (
                "proto/link.proto",
                concat!(
                    "syntax = \"proto3\";\n",
                    "package link.v1;\n",
                    "option go_package = \"example.com/app/gen/linkpb;linkpb\";\n",
                    "message FindRequest { string id = 1; }\n",
                    "message Platform { string os = 1; }\n",
                    "message Reply { string id = 1; }\n",
                    "service LinkService {\n  rpc Resolve(FindRequest) returns (Reply);\n}\n",
                    "service Finder {\n  rpc Find(FindRequest) returns (Reply);\n}\n",
                    "service Real {\n  rpc Get(FindRequest) returns (Reply);\n}\n",
                ),
            ),
            (
                "proto/meta.proto",
                concat!(
                    "syntax = \"proto3\";\n",
                    "package meta.v1;\n",
                    "option go_package = \"example.com/app/gen/metapb;metapb\";\n",
                    "message FindRequest { string key = 1; }\n",
                ),
            ),
            (
                "proto/ident.proto",
                concat!(
                    "syntax = \"proto3\";\n",
                    "package ident.v1;\n",
                    "option go_package = \"example.com/app/gen/identpb;identpb\";\n",
                    "import \"kythe/proto/identifier.proto\";\n",
                    "service Identifier {\n",
                    "  rpc Find(kythe.proto.FindRequest) returns (kythe.proto.FindReply);\n",
                    "}\n",
                ),
            ),
            (
                "oci/oci.go",
                concat!(
                    "package oci\n\n",
                    "import (\n",
                    "\t\"context\"\n\n",
                    "\t\"example.com/app/gen/linkpb\"\n",
                    "\t\"example.com/app/gen/metapb\"\n",
                    ")\n\n",
                    "type Resolver struct{}\n\n",
                    "func (r *Resolver) Resolve(ctx context.Context, name string, p *linkpb.Platform) (string, error) {\n",
                    "\treturn name, nil\n",
                    "}\n\n",
                    "type Store struct{}\n\n",
                    "func (s *Store) Find(ctx context.Context, req *metapb.FindRequest) (*linkpb.Reply, error) {\n",
                    "\treturn nil, nil\n",
                    "}\n\n",
                    "type Handler struct{}\n\n",
                    "func (h *Handler) Get(ctx context.Context, req *linkpb.FindRequest) (*linkpb.Reply, error) {\n",
                    "\treturn nil, nil\n",
                    "}\n",
                ),
            ),
        ],
    );
    let rpc = |name: &str| format!("proto/link.proto::{name}");
    assert_eq!(
        workspace_targets(&dag, &rpc("LinkService.Resolve")),
        Vec::<&str>::new()
    );
    assert_eq!(
        workspace_targets(&dag, &rpc("Finder.Find")),
        Vec::<&str>::new()
    );
    // The request names a package the workspace does not hold: `meta.v1.FindRequest` is not it.
    assert_eq!(
        workspace_targets(&dag, "proto/ident.proto::Identifier.Find"),
        Vec::<&str>::new()
    );
    uhdiff_test_harness::assert_possible_edge(
        &dag,
        &rpc("Real.Get"),
        "oci/oci.go::Handler.Get",
        PossibleReason::DispatchNoEvidence,
    );
}

/// XL-6: a Swift conformance declared by an extension (`extension Provider:
/// User_V1_UserServiceAsyncProvider` in its own file) proves the implementation as one in
/// the class's own inheritance clause does. An extension that conforms to nothing generated
/// proves nothing: its same-named method is no handler.
#[test]
fn swift_extension_conformance_proves_a_server() {
    let mut reg = polyglot_registry();
    reg.register(uhdiff_swift::SwiftAdapter::default());
    let dag = uhdiff_test_harness::build_calls_dag(
        "swift_extension_conformance_proves_a_server",
        &reg,
        &[
            (
                "proto/user.proto",
                concat!(
                    "syntax = \"proto3\";\n",
                    "package user.v1;\n",
                    "message GetUserRequest { string id = 1; }\n",
                    "message User { string name = 1; }\n",
                    "service UserService {\n  rpc GetUser(GetUserRequest) returns (User);\n}\n",
                ),
            ),
            (
                "Sources/App/Provider.swift",
                "import GRPC\n\nfinal class Provider {}\n\nfinal class Lookalike {}\n",
            ),
            (
                "Sources/App/Provider+RPC.swift",
                concat!(
                    "import GRPC\n\n",
                    "extension Provider: User_V1_UserServiceAsyncProvider {\n",
                    "    func getUser(request: User_V1_GetUserRequest, context: GRPCAsyncServerCallContext) async throws -> User_V1_User {\n",
                    "        return User_V1_User()\n",
                    "    }\n",
                    "}\n\n",
                    "extension Lookalike: CustomStringConvertible {\n",
                    "    func getUser(request: User_V1_GetUserRequest) -> User_V1_User {\n",
                    "        return User_V1_User()\n",
                    "    }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_eq!(
        workspace_targets(&dag, "proto/user.proto::UserService.GetUser"),
        vec!["Sources/App/Provider+RPC.swift::Provider.getUser"]
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "proto/user.proto::UserService.GetUser",
        "Sources/App/Provider+RPC.swift::Provider.getUser",
        Confidence::Certain,
    );
}

/// Asserts that no node, edge, external boundary, opaque chain, or unresolved call in `dag`
/// leaks an internal placeholder marker (`#gen:`, `#expr:`, `#elem`, `#sig`, `<lambda>`).
fn assert_no_internal_placeholders(dag: &Dag) {
    let bad = ["#gen:", "#expr:", "#elem", "#sig", "<lambda>"];
    let has_bad = |text: &str| bad.iter().any(|marker| text.contains(marker));
    for node in &dag.nodes {
        assert!(
            !has_bad(&node.id),
            "placeholder leaked in node id: {node:?}"
        );
    }
    for edge in dag.edges.iter().chain(&dag.intra_scc_edges) {
        assert!(
            !has_bad(&edge.from) && !has_bad(&edge.to),
            "placeholder leaked in edge: {edge:?}"
        );
    }
    for boundary in &dag.external_boundaries {
        assert!(
            !has_bad(&boundary.id) && !has_bad(&boundary.origin) && !has_bad(&boundary.target),
            "placeholder leaked in boundary: {boundary:?}"
        );
    }
    for chain in &dag.opaque_external_chains {
        assert!(
            !has_bad(&chain.head) && !has_bad(&chain.expression),
            "placeholder leaked in opaque chain: {chain:?}"
        );
    }
    for unresolved in &dag.unresolved_internal {
        assert!(
            !has_bad(&unresolved.expression) && !has_bad(&unresolved.reason),
            "placeholder leaked in unresolved call: {unresolved:?}"
        );
    }
}

const XL4_1_API_PROTO: &str = concat!(
    "syntax = \"proto3\";\n",
    "package api.v1;\n",
    "option go_package = \"example.com/app/gen/apipb;apipb\";\n",
    "message Req { string id = 1; }\n",
    "message Resp { string id = 1; }\n",
    "service ApiService {\n",
    "  rpc Get(Req) returns (Resp);\n",
    "  rpc List(Req) returns (Resp);\n",
    "}\n",
);

const XL4_1_SERVER_GO: &str = concat!(
    "package api\n\n",
    "import (\n",
    "\t\"context\"\n\n",
    "\t\"example.com/app/gen/apipb\"\n",
    ")\n\n",
    "type APIServer struct{}\n\n",
    "func (s *APIServer) Get(ctx context.Context, req *apipb.Req) (*apipb.Resp, error) {\n",
    "\treturn &apipb.Resp{Id: req.GetId()}, nil\n",
    "}\n\n",
    "func (s *APIServer) List(ctx context.Context, req *apipb.Req) (*apipb.Resp, error) {\n",
    "\treturn &apipb.Resp{}, nil\n",
    "}\n",
);

const XL4_1_CLIENT_WRAP_GO: &str = concat!(
    "package client\n\n",
    "import (\n",
    "\t\"context\"\n\n",
    "\t\"example.com/app/gen/apipb\"\n",
    "\t\"google.golang.org/grpc\"\n",
    ")\n\n",
    "type ClientWrap struct{ c apipb.ApiServiceClient }\n\n",
    "func (w *ClientWrap) Get(ctx context.Context, req *apipb.Req, opts ...grpc.CallOption) (*apipb.Resp, error) {\n",
    "\treturn w.c.Get(ctx, req, opts...)\n",
    "}\n\n",
    "func (w *ClientWrap) List(ctx context.Context, req *apipb.Req, opts ...grpc.CallOption) (*apipb.Resp, error) {\n",
    "\treturn w.c.List(ctx, req, opts...)\n",
    "}\n",
);

fn assert_xl4_1_test_fake_invariance() {
    let fake_test_go = concat!(
        "package api\n\n",
        "import (\n",
        "\t\"context\"\n\n",
        "\t\"example.com/app/gen/apipb\"\n",
        ")\n\n",
        "type fakeAPI struct{ apipb.UnimplementedApiServiceServer }\n\n",
        "func (f *fakeAPI) Get(ctx context.Context, req *apipb.Req) (*apipb.Resp, error) {\n",
        "\treturn nil, nil\n",
        "}\n",
    );
    let fixture = &[
        ("go.mod", "module example.com/app\n\ngo 1.22\n"),
        ("proto/api.proto", XL4_1_API_PROTO),
        ("api/server.go", XL4_1_SERVER_GO),
        ("api/server_test.go", fake_test_go),
        ("client/client.go", XL4_1_CLIENT_WRAP_GO),
    ];
    let get = "proto/api.proto::ApiService.Get";
    let list = "proto/api.proto::ApiService.List";
    let prod_get = "api/server.go::APIServer.Get";
    let prod_list = "api/server.go::APIServer.List";
    let fake_get = "api/server_test.go::fakeAPI.Get";

    let dag_with_tests = uhdiff_test_harness::build_calls_dag_with_tests(
        "xl4_1_with_tests",
        &polyglot_registry(),
        fixture,
    );
    assert_no_internal_placeholders(&dag_with_tests);
    uhdiff_test_harness::assert_edge_confidence(
        &dag_with_tests,
        get,
        fake_get,
        Confidence::Certain,
    );
    uhdiff_test_harness::assert_possible_edge(
        &dag_with_tests,
        get,
        prod_get,
        PossibleReason::DispatchNoEvidence,
    );
    uhdiff_test_harness::assert_possible_edge(
        &dag_with_tests,
        list,
        prod_list,
        PossibleReason::DispatchNoEvidence,
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag_with_tests,
        get,
        "client/client.go::ClientWrap.Get",
    );

    let dag_no_tests =
        uhdiff_test_harness::build_calls_dag("xl4_1_exclude_tests", &polyglot_registry(), fixture);
    assert_no_internal_placeholders(&dag_no_tests);
    assert_eq!(
        workspace_targets(&dag_no_tests, get),
        vec![prod_get],
        "production Get handler must match with --exclude-tests"
    );
    assert_eq!(
        workspace_targets(&dag_no_tests, list),
        vec![prod_list],
        "production List handler must match with --exclude-tests"
    );
    uhdiff_test_harness::assert_possible_edge(
        &dag_no_tests,
        get,
        prod_get,
        PossibleReason::DispatchNoEvidence,
    );
    uhdiff_test_harness::assert_possible_edge(
        &dag_no_tests,
        list,
        prod_list,
        PossibleReason::DispatchNoEvidence,
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag_no_tests, get, fake_get);
}

fn assert_xl4_1_wrapper_interface() {
    let env_go = concat!(
        "package env\n\n",
        "import (\n",
        "\t\"example.com/app/api\"\n",
        "\t\"example.com/app/gen/apipb\"\n",
        ")\n\n",
        "type ApiService interface {\n",
        "\tapipb.ApiServiceServer\n",
        "}\n\n",
        "func Set(s ApiService) {}\n\n",
        "func Wire() { Set(&api.APIServer{}) }\n",
    );
    let dag = uhdiff_test_harness::build_calls_dag(
        "xl4_1_wrapper_interface",
        &polyglot_registry(),
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            ("proto/api.proto", XL4_1_API_PROTO),
            ("api/server.go", XL4_1_SERVER_GO),
            ("env/env.go", env_go),
            ("client/client.go", XL4_1_CLIENT_WRAP_GO),
        ],
    );
    assert_no_internal_placeholders(&dag);
    let get = "proto/api.proto::ApiService.Get";
    let list = "proto/api.proto::ApiService.List";
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        get,
        "api/server.go::APIServer.Get",
        Confidence::Certain,
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        list,
        "api/server.go::APIServer.List",
        Confidence::Certain,
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, get, "env/env.go::ApiService.Get");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        get,
        "client/client.go::ClientWrap.Get",
    );
}

/// XL4-1: a test fake embedding `Unimplemented<Svc>Server` never suppresses production
/// structural servers (production edges stay identical with or without `--exclude-tests`),
/// and a workspace wrapper interface embedding `<Svc>Server` promotes evidenced
/// implementers without catching the interface itself as an implementation.
#[test]
fn xl4_1_test_fake_and_wrapper_interface_never_hide_prod_server() {
    assert_xl4_1_test_fake_invariance();
    assert_xl4_1_wrapper_interface();
}

/// XL4-2: inline `kvpb.NewAdminClient(cc).Get(..)` matches the two-statement form, extended
/// generated Go names (`oneof`, enum constants/methods, vtproto) stay `ext::generated::...`,
/// and workspace-generated Go packages never emit `opaque_external_chains` or `Dependency`
/// third-party boundaries.
#[test]
fn xl4_2_inline_client_factory_and_generated_go_names() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "xl4_2_inline_client_factory_and_generated_go_names",
        &polyglot_registry(),
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            (
                "proto/kv.proto",
                concat!(
                    "syntax = \"proto3\";\n",
                    "package kv.v1;\n",
                    "option go_package = \"example.com/app/gen/kvpb;kvpb\";\n",
                    "enum Mode {\n",
                    "  MODE_UNSPECIFIED = 0;\n",
                    "  MODE_FAST = 1;\n",
                    "}\n",
                    "message GetReq {\n",
                    "  oneof payload {\n",
                    "    string key = 1;\n",
                    "  }\n",
                    "}\n",
                    "message Msg { string val = 1; }\n",
                    "service Store { rpc Get(GetReq) returns (Msg); }\n",
                    "service Admin { rpc Get(GetReq) returns (Msg); }\n",
                ),
            ),
            (
                "app/main.go",
                concat!(
                    "package app\n\n",
                    "import (\n",
                    "\t\"context\"\n\n",
                    "\t\"example.com/app/gen/kvpb\"\n",
                    "\t\"google.golang.org/grpc\"\n",
                    ")\n\n",
                    "func Inline(ctx context.Context, cc *grpc.ClientConn) {\n",
                    "\tkvpb.NewAdminClient(cc).Get(ctx, &kvpb.GetReq{})\n",
                    "\tkvpb.NewStoreClient(cc).Get(ctx, &kvpb.GetReq{})\n",
                    "}\n\n",
                    "func TwoStep(ctx context.Context, cc *grpc.ClientConn) {\n",
                    "\ta := kvpb.NewAdminClient(cc)\n",
                    "\ta.Get(ctx, &kvpb.GetReq{})\n",
                    "\ts := kvpb.NewStoreClient(cc)\n",
                    "\ts.Get(ctx, &kvpb.GetReq{})\n",
                    "}\n\n",
                    "func ExtendedNames() {\n",
                    "\tvar _ kvpb.GetReq_Key\n",
                    "\t_ = kvpb.Mode_MODE_FAST.Enum().String()\n",
                    "\tm := kvpb.MsgFromVTPool()\n",
                    "\tm.MarshalVT()\n",
                    "\tm.ReturnToVTPool()\n",
                    "\tkvpb.SomeCustomHelper()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_no_internal_placeholders(&dag);
    let expected_rpcs = vec!["proto/kv.proto::Admin.Get", "proto/kv.proto::Store.Get"];
    assert_eq!(
        workspace_targets(&dag, "app/main.go::app.Inline"),
        expected_rpcs
    );
    assert_eq!(
        workspace_targets(&dag, "app/main.go::app.TwoStep"),
        expected_rpcs
    );
    assert!(
        !dag.opaque_external_chains.iter().any(|chain| {
            chain.head.contains("example.com/app/gen/kvpb") || chain.file == "app/main.go"
        }),
        "generated Go package must not emit opaque chains: {:?}",
        dag.opaque_external_chains
    );
    let ext_targets = targets(&dag, "app/main.go::app.ExtendedNames");
    for expected in [
        "ext::generated::proto/kv.proto::kv.v1.MsgFromVTPool",
        "ext::generated::proto/kv.proto::kv.v1.Msg.MarshalVT",
        "ext::generated::proto/kv.proto::kv.v1.Msg.ReturnToVTPool",
        "ext::generated::example.com/app/gen/kvpb.SomeCustomHelper",
    ] {
        assert!(
            ext_targets.contains(&expected),
            "missing `{expected}` in {ext_targets:?}"
        );
    }
    assert!(
        !dag.external_boundaries.iter().any(|boundary| {
            boundary.kind == ExternalKind::Dependency
                && boundary.origin.contains("example.com/app/gen/kvpb")
        }),
        "generated Go package must not become ExternalKind::Dependency: {:?}",
        dag.external_boundaries
    );
}

/// XL4-3: a missing imported `.proto` (`google.longrunning.Operation` returned by a unary or
/// streaming RPC) never leaks `#gen:` or other internal placeholders into any graph field.
#[test]
fn xl4_3_missing_imported_proto_never_leaks_internal_placeholders() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "xl4_3_missing_imported_proto_never_leaks_internal_placeholders",
        &polyglot_registry(),
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            (
                "proto/op.proto",
                concat!(
                    "syntax = \"proto3\";\n",
                    "package op.v1;\n",
                    "option go_package = \"example.com/app/gen/oppb;oppb\";\n",
                    "import \"google/longrunning/operations.proto\";\n",
                    "message ExecReq { string id = 1; }\n",
                    "service Op {\n",
                    "  rpc Execute(ExecReq) returns (stream google.longrunning.Operation);\n",
                    "  rpc Get(ExecReq) returns (google.longrunning.Operation);\n",
                    "}\n",
                ),
            ),
            (
                "app/main.go",
                concat!(
                    "package app\n\n",
                    "import (\n",
                    "\t\"context\"\n\n",
                    "\t\"example.com/app/gen/oppb\"\n",
                    ")\n\n",
                    "func Run(ctx context.Context, c oppb.OpClient, req *oppb.ExecReq) {\n",
                    "\ts, _ := c.Execute(ctx, req)\n",
                    "\top, _ := s.Recv()\n",
                    "\top.GetName()\n",
                    "\tr, _ := c.Get(ctx, req)\n",
                    "\tr.GetDone()\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_no_internal_placeholders(&dag);
    let run = "app/main.go::app.Run";
    assert_eq!(
        workspace_targets(&dag, run),
        vec!["proto/op.proto::Op.Execute", "proto/op.proto::Op.Get"]
    );
    uhdiff_test_harness::assert_external_edge(
        &dag,
        run,
        "google.golang.org/grpc.ServerStreamingClient.Recv",
    );
    assert!(
        !dag.edges.iter().any(|edge| {
            edge.to.contains("Op_ExecuteClient")
                || edge.to.ends_with("Op.Recv")
                || edge.to.ends_with("Op.GetName")
        }),
        "missing external proto message must not attach to service type: {:?}",
        dag.edges
    );
}

/// XL4-4: a `.proto` file with no `package` statement still generates Go (including Bazel
/// `go_proto_library` `importpath` bindings), Python, and C++ names, linking clients, servers,
/// and message accessors without misreporting `proto/` as unindexed.
#[test]
fn xl4_4_proto_without_package_generates_go_python_cpp_and_bazel_bindings() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "xl4_4_proto_without_package_generates_go_python_cpp_and_bazel_bindings",
        &polyglot_registry(),
        &[
            ("go.mod", "module github.com/acme/app\n\ngo 1.22\n"),
            ("MODULE.bazel", "module(name = \"app\")\n"),
            (
                "proto/BUILD.bazel",
                concat!(
                    "load(\"@rules_go//proto:def.bzl\", \"go_proto_library\")\n",
                    "load(\"@rules_proto//proto:defs.bzl\", \"proto_library\")\n\n",
                    "proto_library(\n",
                    "    name = \"kv_proto\",\n",
                    "    srcs = [\"kv.proto\"],\n",
                    ")\n\n",
                    "go_proto_library(\n",
                    "    name = \"kv_go_proto\",\n",
                    "    importpath = \"github.com/acme/app/proto\",\n",
                    "    proto = \":kv_proto\",\n",
                    ")\n",
                ),
            ),
            (
                "proto/kv.proto",
                concat!(
                    "syntax = \"proto3\";\n",
                    "option go_package = \"kvtest\";\n",
                    "message Req { string key = 1; }\n",
                    "message Resp { string val = 1; }\n",
                    "service Store { rpc Get(Req) returns (Resp); }\n",
                ),
            ),
            (
                "app/main.go",
                concat!(
                    "package app\n\n",
                    "import (\n",
                    "\t\"context\"\n\n",
                    "\tkvpb \"github.com/acme/app/proto\"\n",
                    "\t\"google.golang.org/grpc\"\n",
                    ")\n\n",
                    "type srv struct{}\n\n",
                    "func (s *srv) Get(ctx context.Context, req *kvpb.Req) (*kvpb.Resp, error) {\n",
                    "\treturn &kvpb.Resp{}, nil\n",
                    "}\n\n",
                    "func Serve(s *grpc.Server) {\n",
                    "\tkvpb.RegisterStoreServer(s, &srv{})\n",
                    "}\n\n",
                    "func Client(ctx context.Context, cc *grpc.ClientConn, req *kvpb.Req) string {\n",
                    "\tkvpb.NewStoreClient(cc).Get(ctx, req)\n",
                    "\treturn req.GetKey()\n",
                    "}\n",
                ),
            ),
            (
                "py/main.py",
                concat!(
                    "import grpc\n",
                    "import kv_pb2\n",
                    "import kv_pb2_grpc\n\n\n",
                    "def call():\n",
                    "    ch = grpc.insecure_channel(\"x\")\n",
                    "    stub = kv_pb2_grpc.StoreStub(ch)\n",
                    "    stub.Get(kv_pb2.Req())\n",
                ),
            ),
        ],
    );
    assert_no_internal_placeholders(&dag);
    let rpc = "proto/kv.proto::Store.Get";
    assert_eq!(
        workspace_targets(&dag, "app/main.go::app.Client"),
        vec![rpc]
    );
    assert_eq!(workspace_targets(&dag, "py/main.py::call"), vec![rpc]);
    assert_eq!(workspace_targets(&dag, rpc), vec!["app/main.go::srv.Get"]);
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        rpc,
        "app/main.go::srv.Get",
        Confidence::Certain,
    );
    uhdiff_test_harness::assert_external_edge(
        &dag,
        "app/main.go::app.Client",
        "generated::proto/kv.proto::Req.GetKey",
    );
    assert!(
        !dag.unresolved_internal.iter().any(|call| call
            .reason
            .contains("package of the workspace module not indexed")),
        "{:?}",
        dag.unresolved_internal
    );
}

const XL4_5_CPP_FILES: &[(&str, &str)] = &[
    (
        "proto/kv.proto",
        concat!(
            "syntax = \"proto3\";\n",
            "package kv.v1;\n",
            "message Req { string key = 1; }\n",
            "message Resp { string val = 1; }\n",
            "service Store {\n",
            "  rpc Get(Req) returns (Resp);\n",
            "  rpc Watch(Req) returns (stream Resp);\n",
            "}\n",
            "service Admin {\n",
            "  rpc Get(Req) returns (Resp);\n",
            "}\n",
        ),
    ),
    (
        "client/client.cc",
        concat!(
            "#include <memory>\n",
            "#include \"kv.grpc.pb.h\"\n\n",
            "void call_qualified(std::shared_ptr<grpc::Channel> ch) {\n",
            "    grpc::ClientContext ctx;\n",
            "    kv::v1::Req req;\n",
            "    kv::v1::Resp resp;\n",
            "    auto stub = kv::v1::Store::NewStub(ch);\n",
            "    stub->Get(&ctx, req, &resp);\n",
            "    stub->Watch(&ctx, req);\n",
            "}\n\n",
            "void call_using_ns(std::shared_ptr<grpc::Channel> ch) {\n",
            "    using namespace kv::v1;\n",
            "    grpc::ClientContext ctx;\n",
            "    Req req;\n",
            "    Resp resp;\n",
            "    auto u = Store::NewStub(ch);\n",
            "    u->Get(&ctx, req, &resp);\n",
            "}\n\n",
            "void call_using_decl(std::shared_ptr<grpc::Channel> ch) {\n",
            "    using kv::v1::Store;\n",
            "    grpc::ClientContext ctx;\n",
            "    kv::v1::Req req;\n",
            "    kv::v1::Resp resp;\n",
            "    auto s2 = Store::NewStub(ch);\n",
            "    s2->Get(&ctx, req, &resp);\n",
            "}\n\n",
            "void call_inline(std::shared_ptr<grpc::Channel> ch) {\n",
            "    grpc::ClientContext ctx;\n",
            "    kv::v1::Req req;\n",
            "    kv::v1::Resp resp;\n",
            "    kv::v1::Admin::NewStub(ch)->Get(&ctx, req, &resp);\n",
            "}\n\n",
            "void call_unique_ptr() {\n",
            "    grpc::ClientContext ctx;\n",
            "    kv::v1::Req req;\n",
            "    kv::v1::Resp resp;\n",
            "    std::unique_ptr<kv::v1::Store::Stub> sp;\n",
            "    sp->Get(&ctx, req, &resp);\n",
            "}\n",
        ),
    ),
];

/// XL4-5: C++ `auto stub = kv::v1::Store::NewStub(ch)`, `using namespace kv::v1;`,
/// `using kv::v1::Store;`, inline `kv::v1::Admin::NewStub(ch)->Get(...)`, and
/// `std::unique_ptr<kv::v1::Store::Stub>` all bridge to the `.proto` RPCs and gRPC runtime
/// boundaries.
#[test]
fn xl4_5_cpp_new_stub_auto_and_namespace_calls() {
    let mut reg = polyglot_registry();
    reg.register(uhdiff_cpp::CppAdapter::default());
    let dag = uhdiff_test_harness::build_calls_dag(
        "xl4_5_cpp_new_stub_auto_and_namespace_calls",
        &reg,
        XL4_5_CPP_FILES,
    );
    assert_no_internal_placeholders(&dag);
    let store_get = "proto/kv.proto::Store.Get";
    let store_watch = "proto/kv.proto::Store.Watch";
    let admin_get = "proto/kv.proto::Admin.Get";
    assert_eq!(
        workspace_targets(&dag, "client/client.cc::call_qualified"),
        vec![store_get, store_watch]
    );
    assert_eq!(
        workspace_targets(&dag, "client/client.cc::call_using_ns"),
        vec![store_get]
    );
    assert_eq!(
        workspace_targets(&dag, "client/client.cc::call_using_decl"),
        vec![store_get]
    );
    assert_eq!(
        workspace_targets(&dag, "client/client.cc::call_inline"),
        vec![admin_get]
    );
    assert_eq!(
        workspace_targets(&dag, "client/client.cc::call_unique_ptr"),
        vec![store_get]
    );
    uhdiff_test_harness::assert_external_edge(
        &dag,
        "client/client.cc::call_qualified",
        "generated::proto/kv.proto::kv.v1.Store.NewStub",
    );
    assert!(
        !dag.unresolved_internal.iter().any(|call| {
            call.expression.contains("NewStub")
                || call.expression.contains("->Get")
                || call.expression.contains("->Watch")
        }),
        "{:?}",
        dag.unresolved_internal
    );
}

/// XL4-6: calling a method on a Go `<Svc>Server` interface value dispatches directly to the
/// workspace server implementation (`DynamicDispatch`) rather than emitting a `Generated` edge
/// back to the `.proto` RPC, and production proxy calls never dispatch to test fakes.
#[test]
fn xl4_6_go_server_interface_calls_dispatch_to_implementations() {
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "xl4_6_go_server_interface_calls_dispatch_to_implementations",
        &polyglot_registry(),
        &[
            ("go.mod", "module example.com/app\n\ngo 1.22\n"),
            (
                "proto/cas.proto",
                concat!(
                    "syntax = \"proto3\";\n",
                    "package re.v1;\n",
                    "option go_package = \"example.com/app/gen/repb;repb\";\n",
                    "message Req {}\n",
                    "message Resp {}\n",
                    "service CAS { rpc SplitBlob(Req) returns (Resp); }\n",
                ),
            ),
            (
                "server/server.go",
                concat!(
                    "package server\n\n",
                    "import (\n",
                    "\t\"context\"\n\n",
                    "\t\"example.com/app/gen/repb\"\n",
                    ")\n\n",
                    "type LocalCAS struct{ repb.UnimplementedCASServer }\n\n",
                    "func (l *LocalCAS) SplitBlob(ctx context.Context, req *repb.Req) (*repb.Resp, error) {\n",
                    "\treturn &repb.Resp{}, nil\n",
                    "}\n\n",
                    "type Proxy struct{ local repb.CASServer }\n\n",
                    "func (p *Proxy) Do(ctx context.Context, req *repb.Req) (*repb.Resp, error) {\n",
                    "\treturn p.local.SplitBlob(ctx, req)\n",
                    "}\n\n",
                    "func ClientUse(ctx context.Context, c repb.CASClient, req *repb.Req) {\n",
                    "\tc.SplitBlob(ctx, req)\n",
                    "}\n",
                ),
            ),
            (
                "server/server_test.go",
                concat!(
                    "package server\n\n",
                    "import (\n",
                    "\t\"context\"\n\n",
                    "\t\"example.com/app/gen/repb\"\n",
                    ")\n\n",
                    "type TestFakeCAS struct{ repb.UnimplementedCASServer }\n\n",
                    "func (f *TestFakeCAS) SplitBlob(ctx context.Context, req *repb.Req) (*repb.Resp, error) {\n",
                    "\treturn nil, nil\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_no_internal_placeholders(&dag);
    let proxy_do = "server/server.go::Proxy.Do";
    let local_split = "server/server.go::LocalCAS.SplitBlob";
    let rpc = "proto/cas.proto::CAS.SplitBlob";
    let proxy_edge = dag
        .edges
        .iter()
        .find(|edge| edge.from == proxy_do && edge.to == local_split)
        .unwrap_or_else(|| {
            panic!(
                "expected dynamic dispatch edge `{proxy_do} -> {local_split}`: {:?}",
                dag.edges
            )
        });
    assert_eq!(proxy_edge.dispatch, DispatchKind::DynamicDispatch);
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, proxy_do, rpc);
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        proxy_do,
        "server/server_test.go::TestFakeCAS.SplitBlob",
    );
    let client_edge = dag
        .edges
        .iter()
        .find(|edge| edge.from == "server/server.go::server.ClientUse" && edge.to == rpc)
        .unwrap_or_else(|| panic!("expected client generated edge to `{rpc}`: {:?}", dag.edges));
    assert_eq!(client_edge.dispatch, DispatchKind::Generated);
}

/// XL4-7: Python `stub.Get.future(req)`, `mc.future(req)`, `stub.Get.with_call(req)` bridge to
/// the `.proto` RPC, `f.result()` types as `ext::grpc.Future.result` carrying the response
/// message type, and registration-only Python servicers without a `Servicer` base class link
/// via `add_<Svc>Servicer_to_server(...)`.
#[test]
fn xl4_7_python_future_with_call_and_registration_only_servicer() {
    let dag = uhdiff_test_harness::build_calls_dag(
        "xl4_7_python_future_with_call_and_registration_only_servicer",
        &polyglot_registry(),
        &[
            (
                "proto/kv.proto",
                concat!(
                    "syntax = \"proto3\";\n",
                    "package kv.v1;\n",
                    "message Req { string key = 1; }\n",
                    "message Resp { string val = 1; }\n",
                    "service Store { rpc Get(Req) returns (Resp); }\n",
                    "service Admin { rpc Get(Req) returns (Resp); }\n",
                ),
            ),
            ("app/__init__.py", ""),
            (
                "app/main.py",
                concat!(
                    "import grpc\n",
                    "from gen import kv_pb2\n",
                    "from gen import kv_pb2_grpc\n\n\n",
                    "class AdminOnlyRegistered:\n",
                    "    def Get(self, request, context):\n",
                    "        return None\n\n\n",
                    "class UnregisteredLookalike:\n",
                    "    def Get(self, request, context):\n",
                    "        return None\n\n\n",
                    "def serve(server):\n",
                    "    kv_pb2_grpc.add_AdminServicer_to_server(AdminOnlyRegistered(), server)\n\n\n",
                    "def client():\n",
                    "    ch = grpc.insecure_channel(\"x\")\n",
                    "    stub = kv_pb2_grpc.StoreStub(ch)\n",
                    "    f = stub.Get.future(kv_pb2.Req())\n",
                    "    res = f.result()\n",
                    "    res.SerializeToString()\n",
                    "    mc = stub.Get\n",
                    "    mc.future(kv_pb2.Req())\n",
                    "    stub.Get.with_call(kv_pb2.Req())\n",
                ),
            ),
        ],
    );
    assert_no_internal_placeholders(&dag);
    let store_get = "proto/kv.proto::Store.Get";
    let admin_get = "proto/kv.proto::Admin.Get";
    let client_fn = "app/main.py::client";
    assert_eq!(workspace_targets(&dag, client_fn), vec![store_get]);
    let client_edge = dag
        .edges
        .iter()
        .find(|edge| edge.from == client_fn && edge.to == store_get)
        .expect("client -> Store.Get");
    assert_eq!(client_edge.dispatch, DispatchKind::Generated);
    assert_eq!(client_edge.call_lines, vec![23, 27, 28]);
    let client_targets = targets(&dag, client_fn);
    for boundary in [
        "ext::grpc.Future.result",
        "ext::generated::proto/kv.proto::kv.v1.Resp.SerializeToString",
    ] {
        assert!(
            client_targets.contains(&boundary),
            "missing `{boundary}` in {client_targets:?}"
        );
    }
    for forbidden in [
        "ext::grpc.UnaryUnaryMultiCallable.future",
        "ext::grpc.UnaryUnaryMultiCallable.with_call",
    ] {
        assert!(
            !client_targets.contains(&forbidden),
            "unexpected `{forbidden}` in {client_targets:?}"
        );
    }
    assert_eq!(
        workspace_targets(&dag, admin_get),
        vec!["app/main.py::AdminOnlyRegistered.Get"]
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        admin_get,
        "app/main.py::AdminOnlyRegistered.Get",
        Confidence::Certain,
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        admin_get,
        "app/main.py::UnregisteredLookalike.Get",
    );
}
