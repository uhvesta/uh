//! Synthetic python end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]
#![expect(clippy::too_many_lines, reason = "synthetic multi-file fixtures")]

use uhdiff_hir::edge::Confidence;
use uhdiff_hir::edge::{DispatchKind, ExternalKind};
use uhdiff_hir::language::Registry;
use uhdiff_python::PythonAdapter;
use uhdiff_report::Dag;
use uhdiff_test_harness::{
    PossibleReason, Suppression, assert_edge, assert_edge_confidence, assert_external_edge,
    assert_no_certain_edge, assert_no_certain_external_call, assert_no_edge_any_confidence,
    assert_no_silent_calls, assert_possible_edge, assert_suppressed, assert_unresolved_call,
    audit_calls,
};

fn registry() -> Registry {
    let mut reg = Registry::new();
    reg.register(PythonAdapter::default());
    reg
}

fn build_calls_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_calls_dag(test_name, &registry(), files)
}

fn build_types_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_types_dag(test_name, &registry(), files)
}

/// Subclassing a re-exported class from package __init__.py.
#[test]
fn python_package_reexport_subclassing() {
    let dag = build_types_dag(
        "python_package_reexport_subclassing",
        &[
            (
                "src/async_rt/abc/_sockets.py",
                "class SocketStream:\n    pass\n",
            ),
            (
                "src/async_rt/abc/__init__.py",
                "from ._sockets import SocketStream\n",
            ),
            (
                "src/async_rt/_backends/_eventloop.py",
                "from .. import abc\nclass SocketStream(abc.SocketStream):\n    pass\n",
            ),
        ],
    );
    assert_edge(&dag, "SocketStream", "SocketStream");
}

/// Shadowing local workspace Future with concurrent.futures.Future preventing call edge.
#[test]
fn python_import_shadowing_external_future() {
    let dag = build_calls_dag(
        "python_import_shadowing_external_future",
        &[
            (
                "src/async_rt/_core/_futures.py",
                "class Future:\n    def cancel(self):\n        pass\n",
            ),
            (
                "src/async_rt/from_thread.py",
                "from concurrent.futures import Future\nclass BlockingPortal:\n    def _call_func(self):\n        future = Future()\n        future.cancel()\n",
            ),
        ],
    );
    assert_no_certain_edge(&dag, "_call_func", "Future.cancel");
}

/// Implicit __new__ invocation when instantiating a class without __init__.
#[test]
fn python_implicit_new_initialization() {
    let dag = build_calls_dag(
        "python_implicit_new_initialization",
        &[
            (
                "src/async_rt/_core/_synchronization.py",
                "class Event:\n    def __new__(cls):\n        return super().__new__(cls)\n",
            ),
            (
                "src/async_rt/streams/memory.py",
                "from .._core._synchronization import Event\nclass MemoryObjectReceiveStream:\n    def receive(self):\n        ev = Event()\n",
            ),
        ],
    );
    assert_edge(&dag, "MemoryObjectReceiveStream.receive", "Event.__new__");
}

/// Context manager yielding `TestRunner` resolves method call correctly and avoids external stdlib fallback.
#[test]
fn python_context_manager_runner_method() {
    let dag = build_calls_dag(
        "python_context_manager_runner_method",
        &[
            (
                "src/async_rt/abc/_testing.py",
                "class TestRunner:\n    def run_test(self):\n        pass\n",
            ),
            (
                "src/async_rt/plugin.py",
                "from contextlib import contextmanager\nfrom typing import Iterator\nfrom .abc._testing import TestRunner\n\n@contextmanager\ndef get_runner() -> Iterator[TestRunner]:\n    yield TestRunner()\n\ndef run_plugin_call():\n    with get_runner() as runner:\n        runner.run_test()\n",
            ),
        ],
    );
    assert_edge(&dag, "run_plugin_call", "TestRunner.run_test");
    assert_no_certain_external_call(&dag, "run_plugin_call", "contextlib", "run_test");
}

/// Union type stream receive produces uncertain/non-certain edges across members.
#[test]
fn python_union_type_stream_receive_uncertain() {
    let dag = build_calls_dag(
        "python_union_type_stream_receive_uncertain",
        &[
            (
                "src/async_rt/streams/memory.py",
                "class MemoryObjectReceiveStream:\n    def receive(self):\n        return 1\n",
            ),
            (
                "src/async_rt/abc/_streams.py",
                "class UnreliableObjectReceiveStream:\n    def receive(self):\n        return 2\n",
            ),
            (
                "src/async_rt/streams/text.py",
                "from typing import Union\nfrom .memory import MemoryObjectReceiveStream\nfrom ..abc._streams import UnreliableObjectReceiveStream\n\nclass TextReceiveStream:\n    def __init__(self, stream: Union[MemoryObjectReceiveStream, UnreliableObjectReceiveStream]):\n        self.transport_stream = stream\n\n    def receive(self):\n        return self.transport_stream.receive()\n",
            ),
        ],
    );
    assert_no_certain_edge(
        &dag,
        "TextReceiveStream.receive",
        "UnreliableObjectReceiveStream.receive",
    );
}

/// Conditional protocol/type definitions and dynamic builder method assignments.
#[test]
fn python_protocol_and_builder_edge_cases() {
    let files = [
        (
            "src/fields/_typing_compat.pyi",
            "import sys\n\nif sys.version_info >= (3, 8):\n    class RecordInstance_:\n        pass\nelse:\n    class RecordInstance_:\n        pass\n",
        ),
        (
            "src/fields/__init__.pyi",
            "from ._typing_compat import RecordInstance_\n\nclass RecordInstance(RecordInstance_):\n    pass\n",
        ),
        (
            "src/fields/_make.py",
            "def _make_hash_script(items):\n    return items\n\nclass _ClassBuilder:\n    def __init__(self, cls):\n        self.cls = cls\n        if True:\n            self._add_method_dunders = self._add_method_dunders_safe\n        else:\n            self._add_method_dunders = self._add_method_dunders_unsafe\n\n    def _add_method_dunders_safe(self):\n        pass\n\n    def _add_method_dunders_unsafe(self):\n        pass\n\n    def add_str(self):\n        self._add_method_dunders()\n\ndef _add_hash(cls, items: list):\n    _make_hash_script(items)\n",
        ),
    ];
    let types_dag = build_types_dag("python_protocol_and_builder_edge_cases_types", &files);
    assert_edge(
        &types_dag,
        "src/fields/__init__.pyi::RecordInstance",
        "src/fields/_typing_compat.pyi::RecordInstance_#4",
    );
    assert_edge(
        &types_dag,
        "src/fields/__init__.pyi::RecordInstance",
        "src/fields/_typing_compat.pyi::RecordInstance_#7",
    );
    assert_no_certain_edge(
        &types_dag,
        "src/fields/__init__.pyi::RecordInstance",
        "src/fields/_typing_compat.pyi::RecordInstance_#4",
    );
    assert_no_certain_edge(
        &types_dag,
        "src/fields/__init__.pyi::RecordInstance",
        "src/fields/_typing_compat.pyi::RecordInstance_#7",
    );

    let calls_dag = build_calls_dag("python_protocol_and_builder_edge_cases_calls", &files);
    assert_edge(
        &calls_dag,
        "_ClassBuilder.add_str",
        "_ClassBuilder._add_method_dunders_safe",
    );
    assert_edge(
        &calls_dag,
        "_ClassBuilder.add_str",
        "_ClassBuilder._add_method_dunders_unsafe",
    );
    assert_edge(&calls_dag, "_add_hash", "_make_hash_script");
    assert_no_certain_edge(
        &calls_dag,
        "_ClassBuilder.add_str",
        "_ClassBuilder._add_method_dunders_safe",
    );
    assert_no_certain_edge(
        &calls_dag,
        "_ClassBuilder.add_str",
        "_ClassBuilder._add_method_dunders_unsafe",
    );
}

/// Decorator wrapping a target function, where calling the wrapper resolves to a possible call to the target function.
#[test]
fn python_decorator_wrapper_call() {
    let dag = build_calls_dag(
        "python_decorator_wrapper_call",
        &[(
            "main_mod.py",
            "def dec(f):\n    def wrapper():\n        return f()\n    return wrapper\n\n@dec\ndef target_func():\n    pass\n\ndef caller_func():\n    target_func()\n",
        )],
    );
    assert_edge(&dag, "caller_func", "target_func");
}

/// Generator yielding a typed iterator whose element method is called inside a for loop.
#[test]
fn python_context_manager_yield() {
    let dag = build_calls_dag(
        "python_context_manager_yield",
        &[(
            "parser.py",
            "from typing import Iterator\n\nclass TokenProxy:\n    def can_advance(self):\n        pass\n\ndef release() -> Iterator[TokenProxy]:\n    yield TokenProxy()\n\ndef addtoken():\n    proxies: Iterator[TokenProxy] = release()\n    for proxy in proxies:\n        proxy.can_advance()\n",
        )],
    );
    assert_edge(&dag, "addtoken", "TokenProxy.can_advance");
}

/// Factory function returning an inner closure function, where invoking the returned factory result calls the inner function.
#[test]
fn python_factory_inner_func() {
    let dag = build_calls_dag(
        "python_factory_inner_func",
        &[(
            "trans.py",
            "def make_validator():\n    def inner_validator(x):\n        return x > 0\n    return inner_validator\n\ndef do_match():\n    check = make_validator()\n    check(5)\n",
        )],
    );
    assert_edge(&dag, "do_match", "make_validator.inner_validator");
}

/// Function parameter shadows module-level function, ensuring no certain call edge to the module-level function.
#[test]
fn python_parameter_shadowing_negative() {
    let dag = build_calls_dag(
        "python_parameter_shadowing_negative",
        &[(
            "service.py",
            "def executor():\n    pass\n\ndef format_code(executor):\n    run_in_executor(executor)\n",
        )],
    );
    assert_no_certain_edge(&dag, "format_code", "executor");
}

/// Method invoked on a Union or polymorphic node type resolving to the base class implementation inherited by subclasses.
#[test]
fn python_base_class_inheritance() {
    let dag = build_calls_dag(
        "python_base_class_inheritance",
        &[(
            "nodes.py",
            "class Base:\n    def prev_sibling(self):\n        pass\n\nclass Leaf(Base):\n    pass\n\nclass Node(Base):\n    pass\n\ndef preceding_leaf(node: Leaf | Node):\n    node.prev_sibling()\n",
        )],
    );
    assert_edge(&dag, "preceding_leaf", "Base.prev_sibling");
}

/// Synthetic CLI package test suite covering re-exported base classes, inherited methods, local shadowing of imported functions, dynamic default resolution, and conditional alternative imports.
#[test]
fn python_cli_package_edge_cases() {
    let files = [
        ("src/cli/__init__.py", "from .core import Group\n"),
        (
            "examples/complex/complex/cli_app.py",
            "import cli\n\nclass ComplexCLI(cli.Group):\n    pass\n",
        ),
        (
            "src/cli/core.py",
            "from .formatting import HelpFormatter\n\nclass Group:\n    def to_info_dict(self, ctx):\n        with ctx.scope():\n            return {}\n\nclass Context:\n    def make_formatter(self):\n        return HelpFormatter()\n    def scope(self):\n        return self\n\nclass Parameter:\n    def get_default(self, ctx):\n        return None\n\nclass Option(Parameter):\n    def get_default(self, ctx):\n        return None\n",
        ),
        (
            "examples/validation/validation.py",
            "from src.cli.types import ParamType\n\nclass URL(ParamType):\n    def convert(self):\n        self.fail(\"invalid url\")\n",
        ),
        (
            "src/cli/types.py",
            "class ParamType:\n    def fail(self, message: str):\n        pass\n",
        ),
        (
            "src/cli/termui.py",
            "import getpass\nfrom ._termui_impl import get_pager_file as _get_pager_file\n\ndef hidden_prompt_func(prompt: str):\n    return getpass.getpass(prompt)\n\ndef get_pager_file(color: bool = False):\n    from ._termui_impl import get_pager_file\n    return get_pager_file(color=color)\n",
        ),
        (
            "src/cli/_termui_impl.py",
            "def get_pager_file(color: bool = False):\n    return None\n",
        ),
        (
            "src/cli/formatting.py",
            "class HelpFormatter:\n    def __init__(self):\n        pass\n",
        ),
        (
            "src/cli/utils.py",
            "class _LazyFile:\n    def __init__(self, filename, mode):\n        open(filename, mode).close()\n",
        ),
        (
            "src/cli/parser.py",
            "class _Option:\n    def process(self, value, state):\n        pass\n\nclass _OptionParser:\n    def __init__(self):\n        self._short_opt: dict[str, _Option] = {}\n    def _match_short_opt(self, opt):\n        option = self._short_opt.get(opt)\n        option.process(None, None)\n",
        ),
        (
            "src/cli/_compat.py",
            "WIN = True\nif WIN:\n    from ._winconsole import _get_windows_console_stream\nelse:\n    def _get_windows_console_stream():\n        pass\n\ndef get_text_stdin():\n    return _get_windows_console_stream()\n",
        ),
        (
            "src/cli/_winconsole.py",
            "def _get_windows_console_stream():\n    pass\n",
        ),
    ];
    let types_dag = build_types_dag("python_cli_package_edge_cases_types", &files);
    assert_edge(
        &types_dag,
        "examples/complex/complex/cli_app.py::ComplexCLI",
        "src/cli/core.py::Group",
    );

    let dag = build_calls_dag("python_cli_package_edge_cases_calls", &files);
    assert_edge(
        &dag,
        "examples/validation/validation.py::URL.convert",
        "src/cli/types.py::ParamType.fail",
    );
    assert_edge(
        &dag,
        "src/cli/core.py::Context.make_formatter",
        "src/cli/formatting.py::HelpFormatter.__init__",
    );
    assert_edge(
        &dag,
        "src/cli/parser.py::_OptionParser._match_short_opt",
        "src/cli/parser.py::_Option.process",
    );
    assert_edge(
        &dag,
        "src/cli/termui.py::get_pager_file",
        "src/cli/_termui_impl.py::get_pager_file",
    );
    assert_edge(
        &dag,
        "src/cli/_compat.py::get_text_stdin",
        "src/cli/_compat.py::_get_windows_console_stream",
    );
    assert_edge(
        &dag,
        "src/cli/_compat.py::get_text_stdin",
        "src/cli/_winconsole.py::_get_windows_console_stream",
    );
    assert_no_certain_edge(
        &dag,
        "src/cli/termui.py::hidden_prompt_func",
        "src/cli/termui.py::prompt",
    );
    assert_no_certain_edge(
        &dag,
        "src/cli/termui.py::get_pager_file",
        "src/cli/termui.py::get_pager_file",
    );
    assert_no_certain_external_call(
        &dag,
        "src/cli/utils.py::_LazyFile.__init__",
        "typing",
        "close",
    );
    assert_no_certain_external_call(
        &dag,
        "src/cli/core.py::Group.to_info_dict",
        "typing",
        "scope",
    );
    assert_no_certain_edge(
        &dag,
        "src/cli/core.py::Option.get_default",
        "src/cli/core.py::Option.flag_activation_value",
    );
    assert_no_certain_external_call(
        &dag,
        "src/cli/core.py::Parameter.get_default",
        "abc.ABC",
        "default",
    );
    assert_no_certain_edge(
        &dag,
        "src/cli/_compat.py::get_text_stdin",
        "src/cli/_compat.py::_get_windows_console_stream",
    );
}

/// Synthetic external-dependency boundary resolution tests.
#[test]
fn python_framework_external_boundaries() {
    let dag = build_calls_dag(
        "python_framework_external_boundaries",
        &[(
            "app/routes.py",
            "import async_lib\nfrom web_fw.datastructures import UploadFile\nfrom api_fw.exceptions import ValidationException\nfrom schema_lib import BaseModel\n\nclass UserModel(BaseModel):\n    pass\n\ndef _read_file_bytes(file: UploadFile):\n    file.read()\n    file.seek(0)\n\ndef _validation_failed(exc: ValidationException):\n    return exc.errors()\n\nclass _FrontendStaticFiles:\n    def get_response(self, scope):\n        return scope.replace()\n\ndef main(m: UserModel):\n    return m.model_dump()\n\nasync def _sse_producer_cm():\n    async with async_lib.create_task_group() as tg:\n        tg.start_soon(lambda: None)\n",
        )],
    );
    assert_edge(
        &dag,
        "_read_file_bytes",
        "ext::web_fw.datastructures.UploadFile.read",
    );
    assert_edge(
        &dag,
        "_read_file_bytes",
        "ext::web_fw.datastructures.UploadFile.seek",
    );
    assert_edge(
        &dag,
        "_validation_failed",
        "ext::api_fw.exceptions.ValidationException.errors",
    );
    // `tg` is what a third-party call returns, of a type nothing states: its method is
    // reported, not named by the access path `create_task_group.start_soon`.
    assert_edge(&dag, "_sse_producer_cm", "ext::async_lib.create_task_group");
    assert_no_edge_any_confidence(
        &dag,
        "_sse_producer_cm",
        "ext::async_lib.create_task_group.start_soon",
    );
    assert_no_certain_external_call(&dag, "main", "web_fw.datastructures", "read");
}

/// Distilled test suite covering framework routing, class instantiation in body, dict-based type tags, context variables, and context manager wrapper sync calls.
#[test]
fn python_web_framework_edge_distillation() {
    let dag = build_calls_dag(
        "python_web_framework_edge_distillation",
        &[
            (
                "src/web/__init__.py",
                "from .sansio.scaffold import Scaffold as Blueprint\n",
            ),
            (
                "examples/worker/views.py",
                "from web import Blueprint\nbp = Blueprint()\n\n@bp.post(\"/add\")\ndef add():\n    return \"added\"\n",
            ),
            (
                "src/web/sansio/scaffold.py",
                "class Scaffold:\n    def post(self, rule):\n        pass\n",
            ),
            (
                "src/web/config.py",
                "import os\n\nclass Config:\n    def __init__(self, root_path=None, defaults=None):\n        pass\n\n    def from_prefixed_env(self, prefix=\"APP_\"):\n        for key in sorted(os.environ):\n            key.startswith(prefix)\n",
            ),
            (
                "src/web/sessions.py",
                "class SecureCookieSession:\n    def __init__(self):\n        pass\n\nclass SecureCookieSessionInterface:\n    def open_session(self, app, request):\n        session_class = SecureCookieSession\n        return session_class()\n",
            ),
            (
                "src/web/sansio/app.py",
                "from src.web.config import Config\n\nclass App:\n    def make_config(self, root_path=None):\n        config_class = Config\n        return config_class(root_path, None)\n\n    def redirect(self, location, code=302):\n        pass\n",
            ),
            (
                "src/web/json/tag.py",
                "class JSONTag:\n    def to_python(self, value):\n        return value\n\nclass TaggedJSONSerializer:\n    def __init__(self):\n        self.tags: dict[str, JSONTag] = {\"int\": JSONTag()}\n\n    def untag(self, value):\n        key = \"int\"\n        return self.tags[key].to_python(value[key])\n\n    def _untag_scan(self, data):\n        return data.items()\n",
            ),
            (
                "src/web/cli.py",
                "def shell_command(startup):\n    with open(startup) as f:\n        return f.read()\n",
            ),
            (
                "src/web/globals.py",
                "from typing import ContextVar\n\nclass AppContext:\n    def has_request(self) -> bool:\n        return True\n\n_cv_app: ContextVar[AppContext] = ContextVar(\"AppContext\")\n",
            ),
            (
                "src/web/ctx.py",
                "from src.web.globals import _cv_app, AppContext\n\ndef has_request_context() -> bool:\n    ctx = _cv_app.get(None)\n    return ctx is not None and ctx.has_request()\n\nclass copy_current_request_context:\n    def __init__(self, f):\n        self.f = f\n    def wrapper(self):\n        from src.web.app import WebApp\n        original = _cv_app.get(None)\n        app = WebApp()\n        with original.copy() as ctx:\n            app.ensure_sync(self.f)\n",
            ),
            (
                "src/web/helpers.py",
                "from src.web.sansio.app import App\n\ndef redirect(location, code=302):\n    app = App()\n    return app.redirect(location, code)\n",
            ),
            (
                "src/web/app.py",
                "from src.web.sansio.app import App\n\nclass WebApp(App):\n    def ensure_sync(self, func):\n        return func\n",
            ),
        ],
    );
    // `@bp.post("/add")` runs when the `def` statement does, at import (PY-14).
    assert_edge(&dag, "views.py::module-init", "scaffold.py::Scaffold.post");
    assert_no_edge_any_confidence(&dag, "views.py::add", "scaffold.py::Scaffold.post");
    assert_edge(
        &dag,
        "sessions.py::SecureCookieSessionInterface.open_session",
        "sessions.py::SecureCookieSession.__init__",
    );
    assert_edge(
        &dag,
        "app.py::App.make_config",
        "config.py::Config.__init__",
    );
    assert_edge(
        &dag,
        "tag.py::TaggedJSONSerializer.untag",
        "tag.py::JSONTag.to_python",
    );
    assert_edge(
        &dag,
        "ctx.py::has_request_context",
        "globals.py::AppContext.has_request",
    );
    assert_edge(&dag, "helpers.py::redirect", "app.py::App.redirect");
    assert_edge(
        &dag,
        "ctx.py::copy_current_request_context.wrapper",
        "app.py::WebApp.ensure_sync",
    );
    assert_no_certain_external_call(
        &dag,
        "config.py::Config.from_prefixed_env",
        "os",
        "startswith",
    );
    assert_no_certain_external_call(&dag, "cli.py::shell_command", "http_lib.test", "read");
    assert_no_certain_external_call(
        &dag,
        "ctx.py::copy_current_request_context.wrapper",
        "typing_extensions",
        "ensure_sync",
    );
    assert_no_certain_external_call(
        &dag,
        "tag.py::TaggedJSONSerializer._untag_scan",
        "typing",
        "items",
    );
}

/// `IntEnum` metaclass instantiation calls base class initialization rather than user-defined `__new__`.
#[test]
fn python_enum_new_metaclass() {
    let dag = build_calls_dag(
        "python_enum_new_metaclass",
        &[(
            "status_codes.py",
            "from enum import IntEnum\n\nclass Codes(IntEnum):\n    OK = 200\n\n    def __new__(cls, value):\n        return super().__new__(cls, value)\n\n    @classmethod\n    def get_reason(cls, val):\n        return cls(val)\n",
        )],
    );
    assert_no_certain_edge(&dag, "Codes.get_reason", "Codes.__new__");
}

/// Context manager declared returning Iterator yields concrete Response instead of typing Iterator.
#[test]
fn python_contextmanager_yield_response() {
    let dag = build_calls_dag(
        "python_contextmanager_yield_response",
        &[
            (
                "models.py",
                "class Response:\n    def read(self) -> bytes:\n        return b\"\"\n",
            ),
            (
                "main.py",
                "from contextlib import contextmanager\nfrom typing import Iterator\nfrom models import Response\n\n@contextmanager\ndef stream() -> Iterator[Response]:\n    yield Response()\n\ndef main():\n    with stream() as response:\n        response.read()\n",
            ),
        ],
    );
    assert_edge(&dag, "main", "Response.read");
    assert_no_certain_external_call(&dag, "main", "typing", "read");
}

/// Union with multiple members including non-context types crosses into external ssl methods only possibly.
#[test]
fn python_union_ssl_context() {
    let dag = build_calls_dag(
        "python_union_ssl_context",
        &[(
            "config.py",
            "import ssl\n\ndef create_ssl_context(verify: ssl.SSLContext | str | bool):\n    ctx = verify\n    ctx.load_cert_chain(\"cert.pem\")\n",
        )],
    );
    assert_edge(
        &dag,
        "create_ssl_context",
        "ext::ssl.SSLContext.load_cert_chain",
    );
    assert_no_certain_edge(
        &dag,
        "create_ssl_context",
        "ext::ssl.SSLContext.load_cert_chain",
    );
}

/// Conditional expression between property returning Timeout and Timeout constructor yields Timeout on both arms.
#[test]
fn python_timeout_property_branch() {
    let dag = build_calls_dag(
        "python_timeout_property_branch",
        &[(
            "config.py",
            "class Timeout:\n    def as_dict(self):\n        return {}\n\nclass BaseClient:\n    @property\n    def timeout(self) -> Timeout:\n        return Timeout()\n\n    def build_request(self, use_default: bool):\n        t = self.timeout if use_default else Timeout()\n        t.as_dict()\n",
        )],
    );
    assert_edge(&dag, "BaseClient.build_request", "Timeout.as_dict");
}

/// Property getter access reads value without referencing the property setter function.
#[test]
fn python_property_getter_setter() {
    let dag = build_calls_dag(
        "python_property_getter_setter",
        &[(
            "models.py",
            "class Headers:\n    def __init__(self, enc: str):\n        self._encoding = enc\n\n    @property\n    def encoding(self) -> str:\n        return self._encoding\n\n    @encoding.setter\n    def encoding(self, val: str):\n        self._encoding = val\n\n    def __getitem__(self, key: str):\n        return key.lower().encode(self.encoding)\n",
        )],
    );
    assert_edge(&dag, "Headers.__getitem__", "Headers.encoding#5");
    assert_no_certain_edge(&dag, "Headers.__getitem__", "Headers.encoding#9");
}

/// Synthetic model-binding edge cases: inherited methods, constructor calls, and stdlib/external boundaries.
#[test]
fn python_model_binding_edge_cases() {
    let dag = build_calls_dag(
        "python_model_binding_edge_cases",
        &[
            (
                "models/utils.py",
                "class GetterDict:\n    def get(self):\n        return None\n    def items(self):\n        return self.get()\n",
            ),
            (
                "docs/examples/orm_mode_binding.py",
                "from models.utils import GetterDict\n\nclass UserGetter(GetterDict):\n    def get(self):\n        return 42\n",
            ),
            (
                "models/main.py",
                "class BaseModel:\n    def __init__(self):\n        pass\n",
            ),
            (
                "docs/examples/postponed_annotations_works.py",
                "from models.main import BaseModel\n\ndef this_works():\n    return BaseModel()\n",
            ),
            (
                "models/json.py",
                "import datetime\n\ndef isoformat(o: datetime.date):\n    return o.isoformat()\n",
            ),
            (
                "models/datetime_parse.py",
                "import datetime\n\ndef parse_date(value):\n    return value.decode()\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "models/utils.py::GetterDict.items",
        "models/utils.py::GetterDict.get",
    );
    assert_edge(
        &dag,
        "docs/examples/postponed_annotations_works.py::this_works",
        "models/main.py::BaseModel.__init__",
    );
    assert_edge(
        &dag,
        "models/json.py::isoformat",
        "ext::datetime.date.isoformat",
    );
    assert_no_certain_external_call(
        &dag,
        "models/datetime_parse.py::parse_date",
        "datetime.date",
        "decode",
    );
    assert_no_certain_edge(
        &dag,
        "models/decorator.py::ValidatedFunction.__init__",
        "models/typing.py::get_all_type_hints",
    );
    assert_no_certain_external_call(
        &dag,
        "models/validators.py::anystr_lower",
        "typing",
        "lower",
    );
    assert_no_certain_edge(
        &dag,
        "models/class_validators.py::make_generic_validator",
        "models/class_validators.py::validator",
    );
    assert_no_certain_external_call(
        &dag,
        "models/networks.py::MultiHostDsn._build_url",
        "typing",
        "split",
    );
    assert_no_certain_external_call(
        &dag,
        "models/validators.py::decimal_validator",
        "decimal",
        "decode",
    );
    assert_no_certain_external_call(
        &dag,
        "models/main.py::BaseModel.validate",
        "typing",
        "_copy_and_set_values",
    );
}

/// Verify conditional control flow branch where cookiejar method call resolves to external cookiejar `set_cookie` rather than local jar type.
#[test]
fn python_cookiejar_branch_dispatch() {
    let dag = build_calls_dag(
        "python_cookiejar_branch_dispatch",
        &[(
            "cookies.py",
            "from http.cookiejar import CookieJar\n\nclass LocalCookieJar:\n    def set_cookie(self, cookie):\n        pass\n\ndef merge_cookies(cookiejar: CookieJar, response):\n    if isinstance(cookiejar, dict):\n        cookiejar = LocalCookieJar()\n    elif cookiejar is not None:\n        cookiejar.set_cookie(response)\n    return cookiejar\n",
        )],
    );
    assert_edge(
        &dag,
        "merge_cookies",
        "ext::http.cookiejar.CookieJar.set_cookie",
    );
    assert_no_certain_edge(&dag, "merge_cookies", "LocalCookieJar.set_cookie");
}

/// Tests that calling a bound member highlighter attribute correctly resolves to Highlighter.__call__.
#[test]
fn python_term_highlighter_call() {
    let dag = build_calls_dag(
        "python_term_highlighter_call",
        &[
            (
                "term/logging.py",
                "from .highlighter import Highlighter\n\nclass TermHandler:\n    def __init__(self, highlighter: Highlighter):\n        self.highlighter = highlighter\n\n    def render_message(self, record):\n        highlighter = getattr(record, \"highlighter\", self.highlighter)\n        return highlighter(\"test\")\n",
            ),
            (
                "term/highlighter.py",
                "class Highlighter:\n    def __call__(self, text: str) -> str:\n        return text\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "term/logging.py::TermHandler.render_message",
        "term/highlighter.py::Highlighter.__call__",
    );
}

/// Tests relative import palette match method dispatch.
#[test]
fn python_term_palette_match() {
    let dag = build_calls_dag(
        "python_term_palette_match",
        &[
            (
                "term/color.py",
                "from ._palettes import STANDARD_PALETTE\n\nclass Color:\n    def downgrade(self, triplet):\n        return STANDARD_PALETTE.match(triplet)\n",
            ),
            (
                "term/_palettes.py",
                "class Palette:\n    def match(self, triplet) -> int:\n        return 0\n\nSTANDARD_PALETTE = Palette()\nWINDOWS_PALETTE = Palette()\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "term/color.py::Color.downgrade",
        "term/_palettes.py::Palette.match",
    );
}

/// Tests local import hiding and multiple definitions in except/else arms.
#[test]
fn python_term_windows_console_features() {
    let dag = build_calls_dag(
        "python_term_windows_console_features",
        &[
            (
                "term/console.py",
                "def get_windows_console_features():\n    try:\n        from ._windows import get_windows_console_features\n        return get_windows_console_features()\n    except Exception:\n        from ._windows import get_windows_console_features\n        return get_windows_console_features()\n",
            ),
            (
                "term/_windows.py",
                "def get_windows_console_features():\n    return 1\n\ndef get_windows_console_features():\n    return 2\n",
            ),
        ],
    );
    // The second `def` replaces the first (PY-13): only it is bound by the import.
    assert_edge(
        &dag,
        "term/console.py::get_windows_console_features",
        "term/_windows.py::get_windows_console_features#4",
    );
    assert_no_edge_any_confidence(
        &dag,
        "term/console.py::get_windows_console_features",
        "term/_windows.py::get_windows_console_features#1",
    );
}

/// Tests union type copy method call possibility on `TextType`.
#[test]
fn python_term_prompt_copy_append() {
    let dag = build_calls_dag(
        "python_term_prompt_copy_append",
        &[
            (
                "term/prompt.py",
                "from typing import Union\nfrom .text import Text\n\nPromptType = Union[str, Text]\n\nclass PromptBase:\n    def __init__(self, prompt: PromptType):\n        self.prompt = prompt\n\n    def make_prompt(self):\n        prompt = self.prompt.copy()\n        prompt.append(\" \")\n        return prompt\n",
            ),
            (
                "term/text.py",
                "class Text:\n    def copy(self) -> \"Text\":\n        return self\n\n    def append(self, text: str) -> None:\n        pass\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "term/prompt.py::PromptBase.make_prompt",
        "term/text.py::Text.append",
    );
    assert_no_certain_edge(
        &dag,
        "term/prompt.py::PromptBase.make_prompt",
        "term/text.py::Text.append",
    );
}

/// Test dynamic middleware invocation where a router instantiates and calls middleware `__call__` method directly.
#[test]
fn python_router_middleware_call() {
    let dag = build_calls_dag(
        "python_router_middleware_call",
        &[
            (
                "asgi/routing.py",
                "from .middleware.body_limit import RequestBodyLimitMiddleware\n\nclass Router:\n    def __init__(self, app):\n        self.middleware_stack = RequestBodyLimitMiddleware(app)\n    async def __call__(self, scope, receive, send):\n        await self.middleware_stack(scope, receive, send)\n",
            ),
            (
                "asgi/middleware/body_limit.py",
                "class RequestBodyLimitMiddleware:\n    def __init__(self, app):\n        self.app = app\n    async def __call__(self, scope, receive, send):\n        return await self.app(scope, receive, send)\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "asgi/routing.py::Router.__call__",
        "asgi/middleware/body_limit.py::RequestBodyLimitMiddleware.__call__",
    );
}

/// Tests conditional import/def alternatives emission as possible edges.
#[test]
fn python_conditional_import_def() {
    let dag = build_calls_dag(
        "python_conditional_import_def",
        &[
            ("mod_a.py", "def helper():\n    pass\n"),
            (
                "main.py",
                "if True:\n    from mod_a import helper\nelse:\n    def helper():\n        pass\n\ndef run():\n    helper()\n",
            ),
        ],
    );
    assert_edge(&dag, "main.py::run", "main.py::helper");
    assert_edge(&dag, "main.py::run", "mod_a.py::helper");
}

/// Tests exclusion of property setters from function references.
#[test]
fn python_exclude_property_setter_reference() {
    let dag = build_calls_dag(
        "python_exclude_property_setter_reference",
        &[(
            "model.py",
            "class Item:\n    @property\n    def value(self):\n        return 42\n    @value.setter\n    def value(self, v):\n        pass\n    def run(self):\n        fn = self.value\n        fn()\n",
        )],
    );
    assert_edge(&dag, "model.py::Item.run", "model.py::Item.value#2");
    assert_no_certain_edge(&dag, "model.py::Item.run", "model.py::Item.value#5");
}

/// Codifies python type `cast()`, Path joins, `type(x)`, and `object.*` stdlib calls behavior.
#[test]
fn python_cast_path_type_features() {
    let dag = build_calls_dag(
        "python_cast_path_type_features",
        &[(
            "main.py",
            "from pathlib import Path\nimport typing\n\nclass Store:\n    def run(self, raw, path: Path) -> None:\n        casted = typing.cast(Store, raw)\n        casted.helper()\n        sub = path / \"sub.txt\"\n        sub.read_text()\n        t = type(self)\n        t.helper()\n        obj = object()\n\n    def helper(self) -> None:\n        pass\n",
        )],
    );
    assert_edge(&dag, "main.py::Store.run", "main.py::Store.helper");
}

/// An unknown-receiver call whose chain starts at an external import or call is an external boundary named by the chain.
#[test]
fn python_external_chain_boundary() {
    let dag = build_calls_dag(
        "python_external_chain_boundary",
        &[(
            "main.py",
            "import logging\n\ndef helper():\n    log = logging.getLogger(\"app\")\n    log.error(\"fail\")\n    target()\n\ndef target():\n    pass\n",
        )],
    );
    assert_edge(&dag, "main.py::helper", "main.py::target");
    assert_no_certain_edge(&dag, "main.py::helper", "main.py::log.error");
}

/// Chains through element accessors stay unresolved rather than forming incorrect workspace or external edges.
#[test]
fn python_external_accessor_chain_unresolved() {
    let dag = build_calls_dag(
        "python_external_accessor_chain_unresolved",
        &[(
            "lib.py",
            "import re\n\ndef worker():\n    re.compile(\"x\").get().run()\n\ndef run():\n    pass\n",
        )],
    );
    assert_no_edge_any_confidence(&dag, "lib.py::worker", "lib.py::run");
    // `get` runs on the `re.Pattern` that `re.compile` returns: a call into `re`'s code,
    // named by that type (never by the access path `re.compile.get`), not dropped because
    // `dict` has a method of that name. The `.run()` on its unknown result is a step of an
    // opaque external chain headed at that boundary (the core's bucket for a method on an
    // untyped external value), no longer an unresolved call.
    assert_external_edge(&dag, "lib.py::worker", "ext::re.Pattern.get");
    assert_no_certain_external_call(&dag, "lib.py::worker", "re", "compile.get");
    uhdiff_test_harness::assert_opaque_chain(
        &dag,
        "lib.py",
        ".get().run()",
        "ext::re.Pattern.get",
        ExternalKind::Stdlib,
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// A Python submodule loaded via `import pkg` and `from pkg.sub import Item` resolves `pkg.sub.Item()` construction.
#[test]
fn python_loaded_submodule_construction() {
    let dag = build_calls_dag(
        "python_loaded_submodule_construction",
        &[
            (
                "user.py",
                "import pkg\nfrom pkg.sub import Item\n\ndef run():\n    pkg.sub.Item()\n    pkg.other.helper()\n",
            ),
            ("pkg/__init__.py", "pass\n"),
            (
                "pkg/sub.py",
                "class Item:\n    def __init__(self):\n        pass\n",
            ),
            ("pkg/other.py", "def helper():\n    pass\n"),
        ],
    );
    assert_edge(&dag, "user.py::run", "pkg/sub.py::Item.__init__");
    assert_no_certain_edge(&dag, "user.py::run", "pkg/other.py::helper");
}

/// Synthetic E2E regression test for Python comprehension targets bound from the start.
#[test]
fn python_comprehension_target_binding() {
    let dag = build_calls_dag(
        "python_comprehension_target_binding",
        &[(
            "comprehension.py",
            "class Beta:\n    def f(self):\n        pass\n\nclass Alpha:\n    def f(self):\n        pass\n\ndef run(ps: list[Alpha]):\n    return [p.f() for p in ps]\n",
        )],
    );
    assert_edge(&dag, "comprehension.py::run", "comprehension.py::Alpha.f");
    assert_no_certain_edge(&dag, "comprehension.py::run", "comprehension.py::Beta.f");
}

/// Synthetic test validating that a call through a returned closure from a factory reaches the inner function returned.
#[test]
fn python_factory_closure_call() {
    let dag = build_calls_dag(
        "python_factory_closure_call",
        &[(
            "factory.py",
            "def maker():\n    def inner():\n        return 42\n    return inner\n\ndef runner():\n    fn = maker()\n    return fn()\n",
        )],
    );
    assert_edge(&dag, "factory.py::runner", "factory.py::maker.inner");
}

/// Of two Python workspace glob imports declaring the same name (e.g. `from a import *` and `from b import *`), a call to that name below both imports resolves to the later import's declaration (`b.py::k`) with certainty, while the earlier import's declaration is shadowed and no longer certain.
#[test]
fn python_later_glob_shadows_earlier() {
    let dag = build_calls_dag(
        "python_later_glob_shadows_earlier",
        &[
            (
                "app/main.py",
                "from a import *\nfrom b import *\n\ndef run():\n    k()\n",
            ),
            ("app/a.py", "def k():\n    pass\n"),
            ("app/b.py", "def k():\n    pass\n"),
        ],
    );
    assert_edge(&dag, "run", "app/b.py::k");
    assert_no_certain_edge(&dag, "run", "app/a.py::k");
}

/// Verify that a function-local import in Python binds calls inside that function but not outside in other functions.
#[test]
fn python_fn_local_import() {
    let dag = build_calls_dag(
        "python_fn_local_import",
        &[
            ("mod_a.py", "def helper():\n    pass\n"),
            (
                "main.py",
                "def lazy():\n    from mod_a import helper\n    helper()\n\ndef other():\n    helper()\n",
            ),
        ],
    );
    assert_edge(&dag, "main.py::lazy", "mod_a.py::helper");
    assert_no_certain_edge(&dag, "main.py::other", "mod_a.py::helper");
}

/// Function-local import shadows file-level def and calls imported function.
#[test]
fn python_local_import_calls_imported() {
    let dag = build_calls_dag(
        "python_local_import_calls_imported",
        &[
            ("pkg/helper.py", "def helper():\n    pass\n"),
            (
                "pkg/main.py",
                "def helper():\n    pass\n\ndef run():\n    from .helper import helper\n    helper()\n",
            ),
        ],
    );
    assert_edge(&dag, "pkg/main.py::run", "pkg/helper.py::helper");
    assert_no_certain_edge(&dag, "pkg/main.py::run", "pkg/main.py::helper");
}

/// Function-local imports in branches create possible alternative definition edges.
#[test]
fn python_branch_local_import_alternative() {
    let dag = build_calls_dag(
        "python_branch_local_import_alternative",
        &[
            ("pkg/helper.py", "def helper():\n    pass\n"),
            ("pkg/alt.py", "def helper():\n    pass\n"),
            (
                "pkg/main.py",
                "def run(cond):\n    if cond:\n        from .helper import helper\n    else:\n        from .alt import helper\n    helper()\n",
            ),
        ],
    );
    assert_edge(&dag, "pkg/main.py::run", "pkg/helper.py::helper");
    assert_edge(&dag, "pkg/main.py::run", "pkg/alt.py::helper");
}

/// A type redefined in a function binds the innermost visible declaration (certain edge).
#[test]
fn python_innermost_type_binding() {
    let dag = build_types_dag(
        "python_innermost_type_binding",
        &[(
            "model.py",
            "def run_a():\n    class Item:\n        pass\n\ndef run_b():\n    class Item:\n        pass\n    class Holder:\n        ref: Item\n",
        )],
    );
    assert_edge(&dag, "model.py::run_b.Holder", "model.py::run_b.Item");
    assert_no_certain_edge(&dag, "model.py::run_b.Holder", "model.py::run_a.Item");
}

/// Two module-level declarations remain alternative possible definitions rather than certain edges.
#[test]
fn python_module_type_alternatives() {
    let dag = build_types_dag(
        "python_module_type_alternatives",
        &[(
            "config.py",
            "class Settings:\n    pass\n\nclass Settings:\n    pass\n\nclass Client:\n    cfg: Settings\n",
        )],
    );
    assert_no_certain_edge(&dag, "config.py::Client", "config.py::Settings");
}

/// Verify that builtin collection element accessors (pop, get) read the element type of list and dict fields.
#[test]
fn python_builtin_collection_element_accessor() {
    let dag = build_calls_dag(
        "python_builtin_collection_element_accessor",
        &[(
            "pkg/a.py",
            "class Alpha:\n    def run(self):\n        pass\n\nclass Holder:\n    def __init__(self):\n        self.items: list[Alpha] = []\n        self.table: dict[str, Alpha] = {}\n\n    def go(self):\n        self.items.pop().run()\n        self.table.get(\"k\").run()\n",
        )],
    );
    assert_edge(&dag, "Holder.go", "Alpha.run");
}

/// A method call on a union receiver (external + workspace member) is never certain-first; the workspace member call is possible rather than certain.
#[test]
fn python_union_receiver_possible() {
    let dag = build_calls_dag(
        "python_union_receiver_possible",
        &[(
            "app.py",
            "from typing import Union\nimport ssl\n\nclass Alpha:\n    def run(self) -> None:\n        pass\n\ndef main(x: Union[ssl.SSLContext, Alpha]) -> None:\n    x.run()\n",
        )],
    );
    assert_no_certain_edge(&dag, "app.main", "app.Alpha.run");
}

/// Verifies that a use inside its own assignment reads the binding before it rather than the new binding being created.
#[test]
fn python_self_assignment_receiver() {
    let dag = build_calls_dag(
        "python_self_assignment_receiver",
        &[(
            "main.py",
            "class Alpha:\n    def conv(self) -> 'Beta':\n        pass\n\nclass Beta:\n    def conv(self) -> 'Alpha':\n        pass\n\ndef run():\n    x = Alpha()\n    x = x.conv()\n    x.conv()\n",
        )],
    );
    assert_edge(&dag, "main.py::run", "main.py::Alpha.conv");
    assert_edge(&dag, "main.py::run", "main.py::Beta.conv");
}

/// Verifies that self-reading conditional assignment correctly resolves receiver against prior binding.
#[test]
fn python_conditional_self_assignment() {
    let dag = build_calls_dag(
        "python_conditional_self_assignment",
        &[(
            "main.py",
            "class Alpha:\n    def check(self) -> bool:\n        return True\n    def helper(self) -> None:\n        pass\n\ndef run():\n    x = Alpha()\n    x = x.helper() if x.check() else None\n    x.helper()\n",
        )],
    );
    assert_edge(&dag, "main.py::run", "main.py::Alpha.check");
    assert_edge(&dag, "main.py::run", "main.py::Alpha.helper");
}

/// Test that Python `ContextVar[T].get()` and `get(None)` resolve to T (certain edge), while `get(fallback)` produces a `UnionMember` alternative (uncertain edge).
#[test]
fn python_context_var_get() {
    let dag = build_calls_dag(
        "python_context_var_get",
        &[(
            "src/main.py",
            "from contextvars import ContextVar\n\nclass Alpha:\n    def helper(self) -> None:\n        pass\n\nv: ContextVar[Alpha] = ContextVar(\"v\")\n\ndef run() -> None:\n    v.get().helper()\n\ndef alt_run() -> None:\n    y = v.get(fallback)\n    y.helper()\n",
        )],
    );
    assert_edge(&dag, "run", "Alpha.helper");
    assert_edge(&dag, "alt_run", "Alpha.helper");
    assert_no_certain_edge(&dag, "alt_run", "Alpha.helper");
}

/// Synthetic test verifying that module-qualified Self return annotations (like te.Self) correctly resolve to the owner class rather than the typing module, ensuring methods called on the returned instance resolve to the owner's methods.
#[test]
fn python_qualified_self_annotation() {
    let dag = build_calls_dag(
        "python_qualified_self_annotation",
        &[(
            "src/alpha.py",
            "import typing_extensions as te\n\nclass Alpha:\n    def clone(self) -> te.Self:\n        return self\n\n    def target(self) -> int:\n        return 42\n\ndef helper(obj: Alpha):\n    obj.clone().target()\n",
        )],
    );
    assert_edge(&dag, "src/alpha.py::helper", "src/alpha.py::Alpha.target");
    assert_no_certain_external_call(&dag, "src/alpha.py::helper", "typing_extensions", "target");
}

/// A bare call `open()` in Python calls the free function open rather than any instance method named open, and indexing method returns correctly follows the element type.
#[test]
fn python_open_bare_call_and_method_index() {
    let dag = build_calls_dag(
        "python_open_bare_call_and_method_index",
        &[(
            "app/main.py",
            "class Beta:\n    def run(self):\n        pass\n\nclass Alpha:\n    def open(self):\n        pass\n    def items(self) -> list[Beta]:\n        return [Beta()]\n\ndef open():\n    return Beta()\n\ndef helper():\n    open()\n    a = Alpha()\n    a.items()[0].run()\n",
        )],
    );
    assert_edge(&dag, "app/main.py::helper", "app/main.py::Beta.run");
    assert_no_certain_edge(&dag, "app/main.py::helper", "app/main.py::Alpha.open");
}

/// Class body assignment `target_class = Target` constructs Target on invocation.
#[test]
fn python_class_body_constructor() {
    let dag = build_calls_dag(
        "python_class_body_constructor",
        &[(
            "main.py",
            "class Target:\n    def __init__(self):\n        pass\n\nclass Store:\n    target_class = Target\n    def run(self):\n        self.target_class()\n",
        )],
    );
    assert_edge(&dag, "Store.run", "Target.__init__");
}

/// Annotated type parameter constructs Target, but receiver reassignment avoids certain edge.
#[test]
fn python_annotated_and_reassigned_class() {
    let dag = build_calls_dag(
        "python_annotated_and_reassigned_class",
        &[(
            "main.py",
            "class Target:\n    def __init__(self):\n        pass\n\nclass Other:\n    def __init__(self):\n        pass\n\nclass Store:\n    target_class: type[Target] = Target\n    def run(self):\n        self.target_class()\n    def swap(self):\n        self.target_class = Other\n",
        )],
    );
    assert_edge(&dag, "Store.run", "Target.__init__");
    assert_no_certain_edge(&dag, "Store.run", "Other.__init__");
}

/// Codifies that cls(...) inside a classmethod constructs the owner class and -> Self returns it, enabling method chaining on factory methods.
#[test]
fn python_classmethod_self() {
    let dag = build_calls_dag(
        "python_classmethod_self",
        &[(
            "main.py",
            "class Alpha:\n    @classmethod\n    def factory(cls) -> Self:\n        return cls()\n    def helper(self) -> None:\n        pass\n\ndef test_run():\n    Alpha.factory().helper()\n",
        )],
    );
    assert_edge(&dag, "test_run", "Alpha.helper");
}

/// Codifies that conditional expressions (either-arm assignments) correctly type-infer when one arm has an explicit constructor type and the other is a fallback.
#[test]
fn python_either_arm() {
    let dag = build_calls_dag(
        "python_either_arm",
        &[(
            "main.py",
            "class Beta:\n    def process(self) -> None:\n        pass\n\ndef compute(b: Beta | None) -> None:\n    res = b if b is not None else Beta()\n    res.process()\n",
        )],
    );
    assert_edge(&dag, "compute", "Beta.process");
}

/// Multiple-inheritance `super()` searches all bases in MRO order, and two-argument
/// `super(Mixin, self)` starts lookup after `Mixin`.
#[test]
fn python_multi_base_and_two_arg_super() {
    let dag = build_calls_dag(
        "python_multi_base_and_two_arg_super",
        &[(
            "main.py",
            "class Mixin:\n    def tag(self):\n        pass\n    def run(self):\n        pass\n\nclass Base:\n    def __init__(self, x):\n        pass\n    def run(self):\n        pass\n\nclass Child(Mixin, Base):\n    def __init__(self, x):\n        super().__init__(x)\n    def execute(self):\n        return super(Mixin, self).run()\n",
        )],
    );
    assert_edge(&dag, "Child.__init__", "Base.__init__");
    assert_edge(&dag, "Child.execute", "Base.run");
    assert_no_certain_edge(&dag, "Child.execute", "Mixin.run");
}

/// Classes defined inside a function carry the enclosing function's qualified name and attribute
/// class-body evaluation calls to the enclosing function.
#[test]
fn python_function_nested_class_and_body_calls() {
    let dag = build_calls_dag(
        "python_function_nested_class_and_body_calls",
        &[(
            "main.py",
            "class Config:\n    def __init__(self, name):\n        pass\n\ndef make_worker(name):\n    class Worker:\n        cfg = Config(name)\n        def helper(self):\n            pass\n        def run(self):\n            self.helper()\n    return Worker\n",
        )],
    );
    assert_edge(&dag, "make_worker", "Config.__init__");
    assert_edge(&dag, "make_worker.Worker.run", "make_worker.Worker.helper");
}

/// An imported project class whose name shadows a Python builtin still resolves its constructor.
#[test]
fn python_shadowed_builtin_class_constructor() {
    let dag = build_calls_dag(
        "python_shadowed_builtin_class_constructor",
        &[
            (
                "pkg/messages.py",
                "class Warning:\n    def __init__(self, msg):\n        pass\n",
            ),
            (
                "pkg/checks.py",
                "from .messages import Warning\n\ndef check():\n    return Warning('oops')\n",
            ),
        ],
    );
    assert_edge(&dag, "checks.py::check", "messages.py::Warning.__init__");
}

/// `self.__class__(...)` constructs the enclosing class and chained assignments propagate types.
#[test]
fn python_self_class_and_chained_assignment() {
    let dag = build_calls_dag(
        "python_self_class_and_chained_assignment",
        &[(
            "main.py",
            "class Node:\n    def __init__(self, val):\n        pass\n    def render(self):\n        pass\n    def clone_and_render(self):\n        copy = self.__class__(1)\n        copy.render()\n        return self.__class__(2).render()\n\ndef build():\n    root = cur = Node(0)\n    root.render()\n",
        )],
    );
    assert_edge(&dag, "Node.clone_and_render", "Node.__init__");
    assert_edge(&dag, "Node.clone_and_render", "Node.render");
    assert_edge(&dag, "build", "Node.render");
}

/// `isinstance` narrows walrus targets, dotted attributes, and negated `or` guards;
/// parenthesized walrus expressions preserve receiver types for property reads.
#[test]
fn python_isinstance_walrus_attr_and_negated_or() {
    let dag = build_calls_dag(
        "python_isinstance_walrus_attr_and_negated_or",
        &[(
            "main.py",
            "class Worker:\n    def __init__(self, x):\n        pass\n    def step(self):\n        pass\n    @property\n    def ready(self):\n        return True\n\nclass Holder:\n    def run(self, other):\n        if isinstance(w := self.item, Worker):\n            w.step()\n        if isinstance(self.item, Worker):\n            self.item.step()\n        ok = not isinstance(other, Worker) or other.step()\n        if (inst := Worker(1)).ready:\n            return ok\n",
        )],
    );
    assert_edge(&dag, "Holder.run", "Worker.step");
    assert_edge(&dag, "Holder.run", "Worker.ready");
}

/// Callable-returning properties, class-valued default parameters, `__init__`-assigned class
/// attributes, and module-level callable instances all resolve cleanly.
#[test]
fn python_callable_property_default_class_and_module_callable() {
    let dag = build_calls_dag(
        "python_callable_property_default_class_and_module_callable",
        &[(
            "main.py",
            "class Client:\n    def __init__(self, host):\n        pass\n\nclass Codec:\n    def encode(self, data):\n        pass\n\nclass Runner:\n    def __call__(self, val):\n        pass\n\ndefault_runner = Runner()\n\nclass Service:\n    def __init__(self):\n        self._client_cls = Client\n    @property\n    def builder(self):\n        return Client\n    def connect(self, codec=Codec):\n        self._client_cls('localhost')\n        self.builder('localhost')\n        codec().encode('hi')\n        default_runner(1)\n",
        )],
    );
    assert_edge(&dag, "Service.connect", "Client.__init__");
    assert_edge(&dag, "Service.connect", "Service.builder");
    assert_edge(&dag, "Service.connect", "Codec.encode");
    assert_edge(&dag, "Service.connect", "Runner.__call__");
}

/// Fixed-arity `Tuple[A, B]` returns, parallel tuple assignments, custom property descriptors,
/// and property reads on call/cast results propagate concrete receiver types.
#[test]
fn python_tuple_returns_custom_properties_and_call_prop_reads() {
    let dag = build_calls_dag(
        "python_tuple_returns_custom_properties_and_call_prop_reads",
        &[(
            "main.py",
            "from typing import Tuple, cast\n\ndef memoized_property(fn):\n    return fn\n\nclass Engine:\n    def execute(self):\n        pass\n\nclass Query:\n    def compile(self):\n        pass\n\nclass Box:\n    @memoized_property\n    def engine(self) -> Engine:\n        return Engine()\n\n    def make_pair(self) -> Tuple[Engine, Query]:\n        return Engine(), Query()\n\ndef get_box() -> Box:\n    return Box()\n\ndef run(raw):\n    b = get_box()\n    eng, q = b.make_pair()\n    eng.execute()\n    q.compile()\n    e2, q2 = (Engine(), Query())\n    e2.execute()\n    q2.compile()\n    get_box().engine.execute()\n    cast(Box, raw).engine.execute()\n",
        )],
    );
    assert_edge(&dag, "run", "Box.make_pair");
    assert_edge(&dag, "run", "Engine.execute");
    assert_edge(&dag, "run", "Query.compile");
    assert_edge(&dag, "run", "Box.engine");
    assert_no_certain_external_call(&dag, "run", "typing", "execute");
}

/// Inherited `-> Self`, `cast(T, x).method()`, `self.__class__.method()`, `type(self).method()`,
/// and cross-module bounded `TypeVar` aliases preserve concrete subclass receivers.
#[test]
fn python_self_return_cast_receiver_and_bounded_typevar() {
    let dag = build_calls_dag(
        "python_self_return_cast_receiver_and_bounded_typevar",
        &[
            (
                "types_mod.py",
                "from typing import TypeVar\n\nclass Item:\n    def inspect(self):\n        pass\n\n_TItem = TypeVar('_TItem', bound=Item)\n",
            ),
            (
                "main.py",
                "from typing import Self, cast\nfrom types_mod import _TItem\n\nclass Base:\n    def copy(self) -> Self:\n        return self\n    @classmethod\n    def build(cls):\n        pass\n\nclass Derived(Base):\n    def finalize(self):\n        pass\n    @property\n    def item(self) -> _TItem:\n        pass\n    def work(self, raw):\n        self.copy().finalize()\n        cast(Derived, raw).finalize()\n        self.__class__.build()\n        type(self).build()\n        self.item.inspect()\n",
            ),
        ],
    );
    assert_edge(&dag, "main.py::Derived.work", "main.py::Base.copy");
    assert_edge(&dag, "main.py::Derived.work", "main.py::Derived.finalize");
    assert_edge(&dag, "main.py::Derived.work", "main.py::Base.build");
    assert_edge(&dag, "main.py::Derived.work", "types_mod.py::Item.inspect");
}

/// `__new__`-only constructors, nested class constructors, private `_LeadingUnderscore`
/// callable protocols, qualified project decorators, class-body decorators, and explicit
/// `mod.Base.__init__(self, ...)` calls resolve cleanly.
#[test]
fn python_new_ctor_nested_class_private_callable_and_decorators() {
    let dag = build_calls_dag(
        "python_new_ctor_nested_class_private_callable_and_decorators",
        &[
            (
                "helpers.py",
                "def cache(fn, *extra):\n    return fn\n\nclass Base:\n    def __init__(self, a, b):\n        pass\n",
            ),
            (
                "main.py",
                "from typing import Protocol, overload\nimport helpers\n\nclass _Handler(Protocol):\n    def __call__(self, x: int) -> int: ...\n\nclass Token(str):\n    def __new__(cls, raw: str):\n        return super().__new__(cls, raw)\n\nclass Outer:\n    class Inner:\n        def __init__(self, val: int):\n            pass\n\n    def _register(fn):\n        return fn\n\n    @_register\n    def on_event(self):\n        pass\n\n    @helpers.cache\n    def cached(self):\n        return Outer.Inner(1)\n\nclass Child(helpers.Base):\n    def __init__(self, a, b, handler: _Handler):\n        helpers.Base.__init__(self, a, b)\n        self.handler = handler\n\n    @overload\n    def run(self, x: int) -> int: ...\n    def run(self, x):\n        Token('ok')\n        return self.handler(x)\n",
            ),
        ],
    );
    // Decorators run (and are applied) with the class body, at import (PY-14).
    assert_edge(&dag, "main.py::module-init", "main.py::Outer._register");
    assert_edge(&dag, "main.py::module-init", "helpers.py::cache");
    assert_no_edge_any_confidence(&dag, "main.py::Outer.on_event", "main.py::Outer._register");
    assert_no_edge_any_confidence(&dag, "main.py::Outer.cached", "helpers.py::cache");
    assert_edge(
        &dag,
        "main.py::Outer.cached",
        "main.py::Outer.Inner.__init__",
    );
    assert_edge(&dag, "main.py::Child.__init__", "helpers.py::Base.__init__");
    assert_edge(&dag, "main.py::Child.run", "main.py::Token.__new__");
    assert_edge(&dag, "main.py::Child.run", "main.py::_Handler.__call__");
}

/// Project-imported decorators shadowing stdlib marker names (`contextmanager`), `self()` and
/// `isinstance`-narrowed `v()` `__call__` dispatch, and `cls.__new__(cls)` / `object.__new__(cls)`
/// instance typing resolve cleanly.
#[test]
fn python_project_decorator_dunder_call_and_new_instance_typing() {
    let dag = build_calls_dag(
        "python_project_decorator_dunder_call_and_new_instance_typing",
        &[
            ("ctx_helper.py", "def contextmanager(fn):\n    return fn\n"),
            (
                "main.py",
                "from typing import Type\nfrom ctx_helper import contextmanager\n\nclass Ref:\n    def __call__(self):\n        return 1\n\n    def clone(self):\n        return self()\n\nclass Record:\n    def post_init(self):\n        pass\n\n    @classmethod\n    def construct(cls):\n        inst = cls.__new__(cls)\n        inst.post_init()\n        return inst\n\n    @contextmanager\n    def scoped(self):\n        yield self\n\ndef rebuild(cls: Type[Record]):\n    obj = cls.__new__(cls)\n    obj.post_init()\n    return obj\n\ndef unwrap(val):\n    if isinstance(val, Ref):\n        return val()\n    return val\n",
            ),
        ],
    );
    // The decorator is applied with the class body, at import (PY-14).
    assert_edge(
        &dag,
        "main.py::module-init",
        "ctx_helper.py::contextmanager",
    );
    assert_no_edge_any_confidence(
        &dag,
        "main.py::Record.scoped",
        "ctx_helper.py::contextmanager",
    );
    assert_edge(&dag, "main.py::Ref.clone", "main.py::Ref.__call__");
    assert_edge(&dag, "main.py::unwrap", "main.py::Ref.__call__");
    assert_edge(
        &dag,
        "main.py::Record.construct",
        "main.py::Record.post_init",
    );
    assert_edge(&dag, "main.py::rebuild", "main.py::Record.post_init");
}

/// Callable-returning setterless `@property` getters, nested-class closures over enclosing
/// nested `def`s, set/sorted iteration, dictionary comprehensions, and parenthesized receivers
/// resolve without letting property stores match non-callable getters.
#[test]
fn python_callable_property_nested_class_closure_and_receivers() {
    let dag = build_calls_dag(
        "python_callable_property_nested_class_closure_and_receivers",
        &[(
            "main.py",
            "from typing import Callable, List, Set\n\nclass Item:\n    def process(self):\n        pass\n\nclass Holder:\n    def __init__(self, item: Item):\n        self.item = item\n\nclass Stream:\n    @property\n    def size(self) -> int:\n        return 0\n\n    @property\n    def next_fn(self) -> Callable[[int], int]:\n        return lambda x: x\n\n    def init_size(self):\n        self.size = 42\n\n    def fetch(self):\n        return self.next_fn(1)\n\nclass DescriptorOwner:\n    def __init__(self):\n        def raise_err():\n            pass\n\n        class LocalDesc:\n            def trigger(self):\n                raise_err()\n\n        self.desc = LocalDesc()\n\ndef drive(items: Set[Item], extra: List[Item], holders: List[Holder]):\n    for it in items.union(extra):\n        it.process()\n    for it in sorted(items, key=lambda x: x):\n        it.process()\n    mapping = {i: Item() for i in range(2)}\n    for val in mapping.values():\n        val.process()\n    (\n        holders[0]\n    ).item.process()\n",
        )],
    );
    assert_edge(&dag, "Stream.fetch", "Stream.next_fn");
    assert_no_certain_edge(&dag, "Stream.init_size", "Stream.size");
    assert_edge(
        &dag,
        "DescriptorOwner.__init__.LocalDesc.trigger",
        "DescriptorOwner.__init__.raise_err",
    );
    assert_edge(&dag, "drive", "Item.process");
}

/// Chained module assignments (`a = b = mod.Cls()`), unannotated class-body constructor fields
/// with class-namespace decorators (`@_reg.on(...)`), double-call factory instantiations
/// (`Factory.pick(k)(...)`), and `@classmethod` calls passing `self` (`Cls.walk(self)`) resolve.
#[test]
fn python_chained_dispatchers_factory_double_call_and_classmethod_self() {
    let dag = build_calls_dag(
        "python_chained_dispatchers_factory_double_call_and_classmethod_self",
        &[
            (
                "util.py",
                "class Registry:\n    def on(self, tag):\n        return lambda fn: fn\n    def lookup(self, tag):\n        pass\n\nclass Backend:\n    @classmethod\n    def pick(cls, name: str) -> type['Backend']:\n        return cls\n    def execute(self):\n        pass\n",
            ),
            (
                "main.py",
                "import util\n\ndefault_reg = reg = util.Registry()\n\n@reg.on('a')\ndef handle_a():\n    return reg.lookup('a')\n\nclass Engine:\n    _bus = util.Registry()\n\n    def __init__(self, name: str):\n        self.backend = util.Backend.pick(name)()\n\n    @_bus.on('ev')\n    def on_ev(self):\n        self._bus.lookup('ev')\n        self.backend.execute()\n\n    def run(self):\n        return Engine.step(self)\n\n    @classmethod\n    def step(cls, eng: 'Engine'):\n        pass\n",
            ),
        ],
    );
    // `@reg.on('a')` / `@_bus.on('ev')` run when the `def` / class body does (PY-14).
    assert_edge(&dag, "main.py::module-init", "util.py::Registry.on");
    assert_no_edge_any_confidence(&dag, "main.py::handle_a", "util.py::Registry.on");
    assert_no_edge_any_confidence(&dag, "main.py::Engine.on_ev", "util.py::Registry.on");
    assert_edge(&dag, "main.py::handle_a", "util.py::Registry.lookup");
    assert_edge(&dag, "main.py::Engine.on_ev", "util.py::Registry.lookup");
    assert_edge(&dag, "main.py::Engine.on_ev", "util.py::Backend.execute");
    assert_edge(&dag, "main.py::Engine.run", "main.py::Engine.step");
}

/// Private `_CamelCase` type aliases, comprehension element/value propagation through unions and
/// dict subscripts, `Callable[..., Iterable[T]]` iteration, and `assert isinstance(x, Cls)`
/// narrowing resolve method and property accesses.
#[test]
fn python_private_alias_comp_propagation_callable_iter_and_assert_narrow() {
    let dag = build_calls_dag(
        "python_private_alias_comp_propagation_callable_iter_and_assert_narrow",
        &[(
            "main.py",
            "from typing import Callable, Iterable\n\nclass Entry:\n    @property\n    def label(self) -> str:\n        return ''\n    def touch(self):\n        pass\n\nclass Maker:\n    def build(self, raw) -> Entry:\n        return Entry()\n\n_EntryMap = dict[str, 'Entry']\n\nclass Runner:\n    def __init__(self, gen: Callable[[], Iterable[Entry]]):\n        self._gen = gen\n\n    def run(self, maker: Maker, items, raw):\n        built = {maker.build(x) for x in items}\n        by_name = {e.label: e for e in built.union(set())}\n        first = by_name['k']\n        first.touch()\n        mapping: _EntryMap = {}\n        for val in mapping.values():\n            val.touch()\n        for item in self._gen():\n            _ = item.label\n        assert isinstance(raw, Entry)\n        _ = raw.label\n",
        )],
    );
    assert_edge(&dag, "Runner.run", "Maker.build");
    assert_edge(&dag, "Runner.run", "Entry.label");
    assert_edge(&dag, "Runner.run", "Entry.touch");
}

/// `if TYPE_CHECKING:` stub return/param inheritance, parenthesized callees, `@staticmethod` and
/// `super().__new__(cls, ...)` arity, `cast(T, x).attr.m()` chains, and PEP 484 typed parameter
/// preservation across tuple unpacking all resolve cleanly.
#[test]
fn python_type_checking_stubs_paren_callees_staticmethod_and_cast_chains() {
    let dag = build_calls_dag(
        "python_type_checking_stubs_paren_callees_staticmethod_and_cast_chains",
        &[(
            "app.py",
            "\
from typing import TYPE_CHECKING, Any, Tuple, cast

class Leaf:
    def finish(self) -> None:
        pass

class Box:
    leaf: Leaf
    prev: 'Box'

    def run(self) -> None:
        pass

    @staticmethod
    def merge(left: 'Box', right: 'Box') -> 'Box':
        return left

    def combine(self, other: 'Box') -> 'Box':
        return Box.merge(self, other)

class ChildBox(Box):
    def __init__(self, parent: Box) -> None:
        self.prev = parent.prev

    def cancel(self) -> None:
        if self.prev:
            self.prev.run()

class BaseTag(str):
    def __new__(cls, value: str, flag: bool = False):
        return super().__new__(cls, value)

class SubTag(BaseTag):
    def __new__(cls, value: str, flag: bool = False):
        return super().__new__(cls, value, flag)

if TYPE_CHECKING:
    def lookup_box(key: str) -> Box: ...
else:
    def lookup_box(key):
        return Box()

def wrap_pair(x: Any) -> Tuple[Any, int]:
    return (x, 1)

def drive(box: Box, raw: Any) -> None:
    found = lookup_box('k')
    (found.run)()
    cast('Box', raw).leaf.finish()
    box, _n = wrap_pair(box)
    box.run()
",
        )],
    );
    assert_edge(&dag, "Box.combine", "Box.merge");
    assert_edge(&dag, "ChildBox.cancel", "Box.run");
    assert_edge(&dag, "SubTag.__new__", "BaseTag.__new__");
    assert_edge(&dag, "drive", "lookup_box");
    assert_edge(&dag, "drive", "Box.run");
    assert_edge(&dag, "drive", "Leaf.finish");
}

/// Generic container bases (`Dict[K, V]`), `__getitem__ -> V` element synthesis in dotted
/// subscript chains (`holder.items[k].leaf.finish()`), `Callable[[T], R]` lambda parameter
/// inference, callable `Protocol` locals (`proc = make_proc(); proc(x)`), and lowercase class
/// imports used in type annotations (`Set[registry_cls]`) all resolve cleanly.
#[test]
fn python_container_subscript_chains_lambda_params_callable_protocols_and_lowercase_classes() {
    let dag = build_calls_dag(
        "python_container_subscript_chains_lambda_params_callable_protocols_and_lowercase_classes",
        &[
            (
                "pkg/reg.py",
                "\
class registry_cls:
    @classmethod
    def check_cls(cls) -> None:
        pass
    def check(self) -> None:
        pass
",
            ),
            (
                "pkg/main.py",
                "\
from typing import Callable, Dict, Protocol, Set
from .reg import registry_cls

class Leaf:
    def finish(self) -> None:
        pass

class Item:
    leaf: Leaf

class ItemMap(Dict[str, Item]):
    pass

class CustomLookup:
    def __getitem__(self, key: str) -> Item:
        return Item()

class Holder:
    items: ItemMap
    custom: CustomLookup

    def apply(self, fn: Callable[[Leaf], Leaf]) -> Leaf:
        return fn(Leaf())

    def run_all(self, key: str) -> None:
        self.items[key].leaf.finish()
        self.custom[key].leaf.finish()
        self.apply(lambda lf: lf.finish())

class Proc(Protocol):
    def __call__(self, value: int) -> int: ...

def make_proc() -> Proc:
    raise NotImplementedError

def all_regs() -> Set[registry_cls]:
    return set()

def drive(x: int, reg: registry_cls) -> None:
    proc = make_proc()
    proc(x)
    registry_cls.check_cls()
    reg.check()
",
            ),
        ],
    );
    assert_edge(
        &dag,
        "pkg/main.py::Holder.run_all",
        "pkg/main.py::Leaf.finish",
    );
    assert_edge(&dag, "pkg/main.py::drive", "pkg/main.py::Proc.__call__");
    assert_edge(
        &dag,
        "pkg/main.py::drive",
        "pkg/reg.py::registry_cls.check_cls",
    );
    assert_edge(&dag, "pkg/main.py::drive", "pkg/reg.py::registry_cls.check");
}

/// `@overload -> None` followed by `@overload -> Optional[T]` stub inheritance,
/// `isinstance(x, (A, B))` tuple and `isinstance(x, self.__class__)` narrowing, comprehension
/// `if isinstance(x, Cls)` filtering, `zip(xs, ys)` loops, `for x in cast(T, o).attr:`,
/// `__iter__ -> Iterator[T]` `#elem` synthesis, same-file `Self`-returning `self.x = p.m()`,
/// and PEP 484 typed parameter preservation across self-subscript reassignment all resolve.
#[test]
fn python_overload_none_isinstance_tuple_comp_zip_and_self_method_attrs() {
    let dag = build_calls_dag(
        "python_overload_none_isinstance_tuple_comp_zip_and_self_method_attrs",
        &[(
            "app.py",
            "\
from typing import Any, Iterator, List, Optional, Self, TYPE_CHECKING, cast, overload

class Leaf:
    def finish(self) -> None:
        pass

class Alpha:
    def ping(self) -> None:
        pass

class Beta:
    def ping(self) -> None:
        pass

class Node:
    variants: Any

    def clone(self) -> Self:
        return self

    def dispatch(self) -> None:
        pass

    def unwrap(self, other: Any) -> None:
        if isinstance(other, self.__class__):
            other.dispatch()

class Wrapper:
    def __init__(self, node: Node) -> None:
        self.node = node.clone()

    def run(self) -> None:
        self.node.dispatch()

class LeafBag:
    items: List[Leaf]

    def __iter__(self) -> Iterator[Leaf]:
        return iter(self.items)

if TYPE_CHECKING:
    @overload
    def find_node(flag: bool) -> None: ...
    @overload
    def find_node(flag: int) -> Optional[Node]: ...
    def find_node(flag: Any) -> Optional[Node]: ...
else:
    def find_node(flag):
        return Node()

def drive(node: Node, raw: Any, bag: LeafBag, alphas: List[Alpha], items: List[Any]) -> None:
    found = find_node(1)
    if found is not None:
        found.dispatch()
    if isinstance(raw, (Alpha, Beta)):
        raw.ping()
    _ = [x.ping() for x in items if isinstance(x, Alpha)]
    for a, lf in zip(alphas, bag):
        a.ping()
        lf.finish()
    for lf in cast(LeafBag, raw).items:
        lf.finish()
    node = node.variants['k']
    node.dispatch()
",
        )],
    );
    assert_edge(&dag, "Node.unwrap", "Node.dispatch");
    assert_edge(&dag, "Wrapper.run", "Node.dispatch");
    assert_edge(&dag, "drive", "find_node");
    assert_edge(&dag, "drive", "Node.dispatch");
    assert_edge(&dag, "drive", "Alpha.ping");
    assert_edge(&dag, "drive", "Beta.ping");
    assert_edge(&dag, "drive", "Leaf.finish");
}

/// Synthetic E2E regression test for multi-hop re-exported module chains, local module/symbol
/// aliases, and `Type[T]` call-return variable instantiation.
#[test]
fn python_multihop_module_chains_and_local_aliases() {
    let dag = build_calls_dag(
        "python_multihop_module_chains_and_local_aliases",
        &[
            (
                "core/engine.py",
                "
class Query:
    def execute(self) -> None:
        pass

class Engine:
    def run(self) -> None:
        pass

def make_query() -> Query:
    return Query()

def pick_engine() -> type[Engine]:
    return Engine
",
            ),
            ("core/sub.py", "from .engine import Engine, make_query\n"),
            ("core/__init__.py", "from . import sub\n"),
            (
                "app.py",
                "
import core
from core.engine import pick_engine

def drive_chains() -> None:
    core.sub.make_query().execute()
    sub_mod = core.sub
    sub_mod.make_query().execute()
    EngCls = core.sub.Engine
    EngCls().run()
    eng_cls = pick_engine()
    eng = eng_cls()
    eng.run()
",
            ),
        ],
    );
    assert_edge(&dag, "app.py::drive_chains", "engine.py::Query.execute");
    assert_edge(&dag, "app.py::drive_chains", "engine.py::Engine.run");
}

/// Synthetic E2E regression test for `TypeGuard`/`TypeIs`, ternary `isinstance`, negative
/// early-exit `isinstance`, boolean `isinstance` flags, `issubclass`, and mixin narrowing.
#[test]
fn python_typeguard_ternary_negative_and_flag_narrowing() {
    let dag = build_calls_dag(
        "python_typeguard_ternary_negative_and_flag_narrowing",
        &[(
            "narrowing.py",
            "
from typing import Any, List, TypeGuard

class Mixin:
    def extra(self) -> None:
        pass

class Widget:
    def render(self) -> None:
        pass

    def copy(self) -> 'Widget':
        return self

class Holder:
    widget: Widget

    def duplicate(self) -> None:
        w = self.widget
        if isinstance(w, Mixin):
            w.extra()
            w.copy()

def is_widget(val: Any) -> TypeGuard[Widget]:
    return isinstance(val, Widget)

def drive_guards(items: List[Any], raw: Any, other: Any) -> None:
    _ = [x.render() for x in items if is_widget(x)]
    _ = raw.render() if isinstance(raw, Widget) else None
    is_w = isinstance(other, Widget)
    if is_w:
        other.render()
    if not isinstance(raw, Widget):
        raise ValueError('expected widget')
    raw.render()
",
        )],
    );
    assert_edge(&dag, "Holder.duplicate", "Mixin.extra");
    assert_edge(&dag, "Holder.duplicate", "Widget.copy");
    assert_edge(&dag, "drive_guards", "Widget.render");
}

/// Synthetic E2E regression test for `TypedDict` subscripting, nullable callable properties,
/// class-body dict literals, tuple comprehensions, `list(d.items())`, variadic parameters,
/// list accumulators, `dict.pop(m, k)`, and nested-class outer-`self` capture.
#[test]
fn python_typed_dict_protocols_variadics_tuple_comps_and_accumulators() {
    let dag = build_calls_dag(
        "python_typed_dict_protocols_variadics_tuple_comps_and_accumulators",
        &[(
            "patterns.py",
            "
from typing import Any, Dict, Optional, Protocol, TypedDict

class Handler:
    def handle(self) -> None:
        pass

class AdapterProto(Protocol):
    def __call__(self, item: Handler) -> Handler: ...

class InfoDict(TypedDict):
    handler: Handler

class BaseNode:
    def __new__(cls, *args: Any, **kwargs: Any) -> 'BaseNode':
        return super().__new__(cls)

class ChildNode(BaseNode):
    def __init__(self) -> None:
        pass

class Runner:
    handlers = {'default': Handler()}

    def __init__(self, adapter: Optional[AdapterProto] = None) -> None:
        self._adapter = adapter

    @property
    def adapter(self) -> Optional[AdapterProto]:
        return self._adapter

    def info(self) -> InfoDict:
        return {'handler': Handler()}

    def dispatch(self, *items: Handler) -> None:
        _ = ChildNode()
        self.info()['handler'].handle()
        if self.adapter is not None:
            for item in items:
                self.adapter(item)
        pairs = [(k, self.handlers[k]) for k in self.handlers]
        for _, h in pairs:
            h.handle()
        copied = list(self.handlers.items())
        for _, h2 in copied:
            h2.handle()
        acc = []
        for item in items:
            acc.append(item)
        for h3 in acc:
            h3.handle()
        popped = dict.pop(self.handlers, 'default', None)
        if popped is not None:
            popped.handle()

    def make_proxy(self) -> Any:
        outer = self
        def forward() -> None:
            outer.info()
        return forward
",
        )],
    );
    assert_edge(&dag, "Runner.dispatch", "BaseNode.__new__");
    assert_edge(&dag, "Runner.dispatch", "ChildNode.__init__");
    assert_edge(&dag, "Runner.dispatch", "Handler.handle");
    assert_edge(&dag, "Runner.dispatch", "AdapterProto.__call__");
    assert_edge(&dag, "Runner.make_proxy.forward", "Runner.info");
}

/// PY-4 / RES-3: a Python name is visible only if the module defines it, imports it, or it
/// is a builtin. The builtin `ConnectionError` / `TimeoutError`, an unimported `Session`,
/// and `Button` from an external `from tkinter import *` never bind to a same-named
/// workspace class elsewhere; an imported class still does.
#[test]
fn unimported_class_names_do_not_bind_workspace_classes() {
    let dag = build_calls_dag(
        "unimported_class_names_do_not_bind_workspace_classes",
        &[
            ("app/__init__.py", ""),
            ("app/widgets/__init__.py", ""),
            (
                "app/widgets/button.py",
                "class Button:\n    def pack(self):\n        pass\n\nclass TimeoutError(Exception):\n    def describe(self):\n        pass\n\nclass ConnectionError(Exception):\n    def describe(self):\n        pass\n\nclass Session:\n    def close(self):\n        pass\n",
            ),
            (
                "app/net.py",
                "import socket\n\n\ndef fetch():\n    try:\n        socket.create_connection((\"x\", 1))\n    except ConnectionError as e:\n        e.describe()\n    err = TimeoutError(\"slow\")\n    err.describe()\n\n\ndef run(s: Session):\n    s.close()\n",
            ),
            (
                "app/gui.py",
                "from tkinter import *\n\n\ndef build(root):\n    b = Button(root, text=\"ok\")\n    b.pack()\n",
            ),
            (
                "app/ok.py",
                "from app.widgets.button import Session\n\n\ndef run(s: Session):\n    s.close()\n",
            ),
        ],
    );
    for (from, to) in [
        ("app/net.py::fetch", "ConnectionError.describe"),
        ("app/net.py::fetch", "TimeoutError.describe"),
        ("app/net.py::run", "Session.close"),
        ("app/gui.py::build", "Button.pack"),
    ] {
        assert_no_edge_any_confidence(&dag, from, to);
    }
    assert_edge(
        &dag,
        "app/ok.py::run",
        "app/widgets/button.py::Session.close",
    );
}

/// PY-9: method lookup follows the C3 MRO. `TimestampedPost(Post, TimestampMixin)` with
/// `Post(Model)` and `TimestampMixin(Model)` linearizes to `TimestampedPost, Post,
/// TimestampMixin, Model`, so `save` is `TimestampMixin.save`, not `Model.save`.
#[test]
fn method_lookup_follows_c3_mro_in_diamond() {
    let dag = build_calls_dag(
        "method_lookup_follows_c3_mro_in_diamond",
        &[(
            "models.py",
            "class Model:\n    def save(self):\n        pass\n\n\nclass TimestampMixin(Model):\n    def save(self):\n        super().save()\n\n\nclass Post(Model):\n    pass\n\n\nclass TimestampedPost(Post, TimestampMixin):\n    pass\n\n\ndef publish(p: TimestampedPost):\n    p.save()\n\n\ndef create():\n    TimestampedPost().save()\n\n\ndef plain(p: Post):\n    p.save()\n",
        )],
    );
    for caller in ["models.py::publish", "models.py::create"] {
        assert_edge(&dag, caller, "models.py::TimestampMixin.save");
        assert_no_edge_any_confidence(&dag, caller, "models.py::Model.save");
    }
    assert_edge(
        &dag,
        "models.py::TimestampMixin.save",
        "models.py::Model.save",
    );
    assert_edge(&dag, "models.py::plain", "models.py::Model.save");
}

/// PY-3: a `typing.Protocol` is satisfied structurally: `File` never subclasses `Closer`
/// or `Reader` but has their methods, so it implements both; `Other` lacks `read`.
#[test]
fn protocol_is_matched_by_method_set() {
    let dag = build_calls_dag(
        "protocol_is_matched_by_method_set",
        &[(
            "io_proto.py",
            "from typing import Protocol\n\n\nclass Closer(Protocol):\n    def close(self) -> None: ...\n\n\nclass Reader(Protocol):\n    def read(self, n: int) -> bytes:\n        ...\n\n\nclass File:\n    def close(self) -> None:\n        pass\n\n    def read(self, n: int) -> bytes:\n        return b\"\"\n\n\nclass Other:\n    def close(self):\n        pass\n\n    def read(self) -> bytes:\n        return b\"\"\n\n\ndef shutdown(c: Closer):\n    c.close()\n\n\ndef consume(r: Reader):\n    r.read(1)\n",
        )],
    );
    assert_edge(&dag, "io_proto.py::Closer.close", "io_proto.py::File.close");
    assert_edge(&dag, "io_proto.py::Reader.read", "io_proto.py::File.read");
    assert_edge(
        &dag,
        "io_proto.py::Closer.close",
        "io_proto.py::Other.close",
    );
    assert_no_edge_any_confidence(&dag, "io_proto.py::Reader.read", "io_proto.py::Other.read");
}

/// PIPE-2: a recursive group spanning two files is changed by an edit to either member, not
/// only to the member whose lines the node carries.
#[test]
fn python_cross_file_recursion_group_is_changed_by_any_member() {
    let files = [
        (
            "a_first.py",
            "from z_second import zeta\n\n\ndef omega(n):\n    if n <= 0:\n        return 0\n    return zeta(n - 1)\n",
        ),
        (
            "z_second.py",
            "def zeta(n):\n    from a_first import omega\n    return omega(n)\n",
        ),
    ];
    let dag = build_calls_dag("python_cross_file_group", &files);
    let group = uhdiff_test_harness::node(&dag, "scc::a_first.py::omega");
    assert_eq!(
        (group.file.as_str(), group.start_line, group.end_line),
        ("a_first.py", 4, 7)
    );
    let patch = "--- a/z_second.py\n+++ b/z_second.py\n@@ -3 +3 @@\n-    return omega(n + 0)\n+    return omega(n)\n";
    let diffed = uhdiff_test_harness::build_calls_dag_with_diff(
        "python_cross_file_group_diff",
        &registry(),
        &files,
        patch,
        false,
    );
    assert_eq!(
        uhdiff_test_harness::changed_ids(&diffed),
        ["scc::a_first.py::omega"]
    );
}

/// PIPE-4: deleting a function's last line marks that function at any context size, and
/// deleting a whole function marks neither neighbour.
#[test]
fn python_deletions_mark_the_same_function_at_any_context_size() {
    let files = [(
        "m.py",
        "def a():\n    return 1\n\n\ndef b():\n    x = 1\n\n\ndef c():\n    return 3\n",
    )];
    let u0 = "--- a/m.py\n+++ b/m.py\n@@ -7 +6,0 @@ def b():\n-    log(x)\n";
    let u3 = "--- a/m.py\n+++ b/m.py\n@@ -4,7 +4,6 @@ def a():\n \n def b():\n     x = 1\n-    log(x)\n \n \n def c():\n";
    for (name, patch) in [("u0", u0), ("u3", u3)] {
        let dag = uhdiff_test_harness::build_calls_dag_with_diff(
            &format!("python_deletion_{name}"),
            &registry(),
            &files,
            patch,
            false,
        );
        assert_eq!(
            uhdiff_test_harness::changed_ids(&dag),
            ["m.py::b"],
            "{name}"
        );
    }
    let without_b = [(
        "m.py",
        "def a():\n    return 1\n\n\ndef c():\n    return 3\n",
    )];
    let delete_b = "--- a/m.py\n+++ b/m.py\n@@ -2,10 +2,5 @@ def a():\n     return 1\n \n \n-def b():\n-    x = 1\n-    log(x)\n-\n-\n def c():\n     return 3\n";
    let dag = uhdiff_test_harness::build_calls_dag_with_diff(
        "python_delete_whole_function",
        &registry(),
        &without_b,
        delete_b,
        false,
    );
    assert_eq!(uhdiff_test_harness::changed_ids(&dag), Vec::<String>::new());
}

/// PIPE-6: `super().save()` in an override is the one edge allowed to point up a layer; every
/// other edge points down, also after `--bridges` recomputes layers.
#[test]
fn python_super_call_is_the_only_edge_not_pointing_down() {
    let files = [(
        "m.py",
        "class Base:\n    def save(self):\n        return 1\n\n\nclass Child(Base):\n    def save(self):\n        return super().save() + 1\n",
    )];
    let check = |dag: &Dag| {
        let layer = |id: &str| uhdiff_test_harness::node(dag, id).topo_layer;
        for edge in &dag.edges {
            if layer(&edge.from) <= layer(&edge.to) {
                assert_eq!(
                    edge.dispatch,
                    DispatchKind::NonVirtual,
                    "{} -> {}",
                    edge.from,
                    edge.to
                );
            }
        }
        (layer("m.py::Base.save"), layer("m.py::Child.save"))
    };
    let dag = build_calls_dag("python_super_call_layers", &files);
    assert_eq!(check(&dag), (1, 0));
    let patch = "--- a/m.py\n+++ b/m.py\n@@ -3 +3 @@\n-        return 0\n+        return 1\n@@ -8 +8 @@\n-        return super().save()\n+        return super().save() + 1\n";
    let sliced = uhdiff_test_harness::build_calls_dag_with_diff(
        "python_super_call_bridges",
        &registry(),
        &files,
        patch,
        true,
    );
    assert_eq!(check(&sliced), (1, 0));
}

/// An initializer's span covers the functions between its first and last statement: a change
/// inside such a function marks only that function, and a change to module-level code marks
/// the initializer.
#[test]
fn python_module_initializer_is_changed_only_by_module_level_lines() {
    let files = [(
        "m.py",
        "import os\n\nX = os.getcwd()\n\n\ndef f():\n    return 1\n\n\nY = f()\n",
    )];
    let inside_f = "--- a/m.py\n+++ b/m.py\n@@ -7 +7 @@\n-    return 0\n+    return 1\n";
    let dag = uhdiff_test_harness::build_calls_dag_with_diff(
        "python_init_inside_f",
        &registry(),
        &files,
        inside_f,
        false,
    );
    assert!(uhdiff_test_harness::node(&dag, "m.py::module-init").is_initializer);
    assert_eq!(uhdiff_test_harness::changed_ids(&dag), ["m.py::f"]);
    let top_level = "--- a/m.py\n+++ b/m.py\n@@ -3 +3 @@\n-X = os.getpid()\n+X = os.getcwd()\n";
    let top_dag = uhdiff_test_harness::build_calls_dag_with_diff(
        "python_init_top_level",
        &registry(),
        &files,
        top_level,
        false,
    );
    assert_eq!(
        uhdiff_test_harness::changed_ids(&top_dag),
        ["m.py::module-init"]
    );
}

/// PY-14 / RES-1: module-level calls, `if __name__ == "__main__":` blocks and class-body
/// expressions run at import, in the synthetic `module_init` node; a bare call of a user
/// function named `module_init` never reaches the synthetic one.
#[test]
fn python_module_level_calls_belong_to_module_init() {
    let files = [(
        "app.py",
        concat!(
            "def load_config():\n",
            "    return {}\n",
            "def register(x):\n",
            "    return x\n",
            "def main():\n",
            "    module_init()\n",
            "def module_init():\n",
            "    pass\n",
            "CONFIG = load_config()\n",
            "class Handler:\n",
            "    table = register(load_config)\n",
            "if __name__ == \"__main__\":\n",
            "    main()\n",
        ),
    )];
    let dag = build_calls_dag("python_module_level_calls_belong_to_module_init", &files);
    // PY3-10: the initializer's name is no identifier, so the user's `module_init` keeps its
    // plain id and neither node needs a `#line` suffix.
    let init = uhdiff_test_harness::node(&dag, "app.py::module-init");
    assert!(init.is_initializer, "{init:?}");
    assert_eq!((init.start_line, init.end_line), (9, 13));
    assert_edge(&dag, "app.py::module-init", "app.py::load_config");
    assert_edge(&dag, "app.py::module-init", "app.py::register");
    assert_edge(&dag, "app.py::module-init", "app.py::main");
    assert_edge_confidence(
        &dag,
        "app.py::main",
        "app.py::module_init",
        Confidence::Certain,
    );
    assert!(!uhdiff_test_harness::node(&dag, "app.py::module_init").is_initializer);
    assert_no_edge_any_confidence(&dag, "app.py::main", "app.py::module-init");
    assert!(
        dag.nodes.iter().all(|node| !node.id.contains('#')),
        "{:?}",
        dag.nodes
    );
    let audit = audit_calls(
        "python_module_level_calls_belong_to_module_init",
        &registry(),
        &files,
    );
    assert_no_silent_calls(&audit);
}

/// A module of definitions and imports only has no initializer node.
#[test]
fn python_definitions_only_module_has_no_module_init() {
    let dag = build_calls_dag(
        "python_definitions_only_module_has_no_module_init",
        &[(
            "lib.py",
            "import os\nX = 3\ndef f():\n    return os.getcwd()\n",
        )],
    );
    assert!(
        !dag.nodes.iter().any(|node| node.is_initializer),
        "{:?}",
        dag.nodes
    );
}

/// PY-7: `from m import *` without `__all__` binds no `_private` name: `_priv()` stays
/// unresolved instead of linking the module's private function; public names still link.
#[test]
fn python_star_import_skips_private_names() {
    let dag = build_calls_dag(
        "python_star_import_skips_private_names",
        &[
            ("lib/a.py", "def pub():\n    pass\ndef _priv():\n    pass\n"),
            ("lib/__init__.py", ""),
            (
                "main.py",
                "from lib.a import *\n\ndef m():\n    pub()\n    _priv()\n",
            ),
        ],
    );
    assert_edge(&dag, "main.py::m", "lib/a.py::pub");
    assert_no_edge_any_confidence(&dag, "main.py::m", "lib/a.py::_priv");
    assert_unresolved_call(&dag, "main.py", "_priv()");
}

/// RES-4: a parameter shadows a module global of the same name, and a global another file
/// of the package declares never types a bare name here (whichever file sorts first).
#[test]
fn python_params_shadow_globals_and_sibling_globals_never_leak() {
    let dag = build_calls_dag(
        "python_params_shadow_globals_and_sibling_globals_never_leak",
        &[
            (
                "app/models.py",
                "class Cache:\n    def clear(self):\n        pass\n\ncache = Cache()\n",
            ),
            (
                "app/same_file.py",
                "class Conn:\n    def close(self):\n        pass\n\nconn = Conn()\n\ndef shutdown(conn):\n    conn.close()\n\ndef stop():\n    conn.close()\n",
            ),
            (
                "app/views.py",
                "def reset():\n    cache.clear()\n\ndef reset2(cache):\n    cache.clear()\n",
            ),
        ],
    );
    // The module global still types a use that no parameter shadows.
    assert_edge(
        &dag,
        "app/same_file.py::stop",
        "app/same_file.py::Conn.close",
    );
    assert_no_edge_any_confidence(
        &dag,
        "app/same_file.py::shutdown",
        "app/same_file.py::Conn.close",
    );
    assert_no_edge_any_confidence(&dag, "app/views.py::reset", "app/models.py::Cache.clear");
    assert_no_edge_any_confidence(&dag, "app/views.py::reset2", "app/models.py::Cache.clear");
    assert_unresolved_call(&dag, "app/views.py", "cache.clear()");
}

/// RES-10: a top type (`Any`, `object`, `list[Any]` elements) types nothing, so a call on it
/// is unresolved rather than an `ext::typing` boundary.
#[test]
fn python_top_type_receivers_are_unknown() {
    let dag = build_calls_dag(
        "python_top_type_receivers_are_unknown",
        &[(
            "m.py",
            "from typing import Any\n\nclass Sink:\n    def flush(self):\n        pass\n\ndef f(c: Any):\n    c.flush()\n\ndef g(items: list[Any]):\n    for c in items:\n        c.flush()\n\ndef h(c: object):\n    c.flush()\n\ndef k(c: Sink):\n    c.flush()\n",
        )],
    );
    assert_edge(&dag, "m.py::k", "m.py::Sink.flush");
    for caller in ["m.py::f", "m.py::g", "m.py::h"] {
        assert_no_edge_any_confidence(&dag, caller, "m.py::Sink.flush");
        assert_no_certain_external_call(&dag, caller, "typing", "flush");
        assert_no_certain_external_call(&dag, caller, "builtins", "flush");
    }
    assert_unresolved_call(&dag, "m.py", "c.flush()");
}

/// RES-12 / PY-1: a value assigned in exclusive branches is either one after them (possible
/// edges to both), as is an unannotated `self` field assigned differently in two places.
#[test]
fn python_branch_assignments_and_widened_fields_are_unions() {
    let dag = build_calls_dag(
        "python_branch_assignments_and_widened_fields_are_unions",
        &[(
            "m.py",
            "class A:\n    def m(self): pass\nclass B:\n    def m(self): pass\n\ndef g(flag):\n    y = A()\n    if flag:\n        y = B()\n    y.m()\n\ndef h(flag):\n    y = A()\n    y = B()\n    y.m()\n\nclass Holder:\n    def __init__(self, flag):\n        self.store = A()\n    def swap(self):\n        self.store = B()\n    def run(self):\n        self.store.m()\n",
        )],
    );
    assert_edge(&dag, "m.py::g", "m.py::A.m");
    assert_edge(&dag, "m.py::g", "m.py::B.m");
    assert_no_certain_edge(&dag, "m.py::g", "m.py::A.m");
    // A straight-line rebinding replaces the value: only the last one is called.
    assert_edge(&dag, "m.py::h", "m.py::B.m");
    assert_no_edge_any_confidence(&dag, "m.py::h", "m.py::A.m");
    assert_edge(&dag, "m.py::Holder.run", "m.py::A.m");
    assert_edge(&dag, "m.py::Holder.run", "m.py::B.m");
    assert_no_certain_edge(&dag, "m.py::Holder.run", "m.py::B.m");
}

/// STAR-3 (Python form): a module's public alias of its private function (`public = _impl`)
/// imported elsewhere calls that function, not its sibling.
#[test]
fn python_imported_public_function_alias_calls_its_target() {
    let dag = build_calls_dag(
        "python_imported_public_function_alias_calls_its_target",
        &[
            ("pkg/__init__.py", ""),
            (
                "pkg/lib.py",
                "def _impl(x):\n    pass\n\ndef _other():\n    pass\n\npublic = _impl\n",
            ),
            (
                "main.py",
                "from pkg.lib import public\n\ndef use():\n    public(1)\n",
            ),
        ],
    );
    assert_edge(&dag, "main.py::use", "pkg/lib.py::_impl");
    assert_no_edge_any_confidence(&dag, "main.py::use", "pkg/lib.py::_other");
}

/// External boundary ids name the type a method belongs to (`ext::requests.Session.get`) and
/// the module of a free function (`ext::os.path.join`); an element of an external collection
/// is no member of it.
#[test]
fn python_external_ids_name_module_type_and_method() {
    let dag = build_calls_dag(
        "python_external_ids_name_module_type_and_method",
        &[(
            "m.py",
            "import os\nimport requests\nfrom collections import OrderedDict\n\ndef run(s: requests.Session, d: OrderedDict):\n    os.path.join('a', 'b')\n    s.get('u')\n    d.popitem()\n    for key in os.environ:\n        key.startswith('x')\n",
        )],
    );
    assert_edge(&dag, "m.py::run", "ext::os.path.join");
    assert_edge(&dag, "m.py::run", "ext::requests.Session.get");
    assert_edge(&dag, "m.py::run", "ext::collections.OrderedDict.popitem");
    assert_no_edge_any_confidence(&dag, "m.py::run", "ext::os.join");
    assert_no_edge_any_confidence(&dag, "m.py::run", "ext::requests.get");
    assert_no_certain_external_call(&dag, "m.py::run", "os", "startswith");
}

/// PY-6: `import a.b.c` loads the submodule `a.b.c`, so `a.b.c.f()` calls it even when
/// `a/b/__init__.py` exists (it is no symbol `c` of the package).
#[test]
fn python_dotted_import_chain_names_the_submodule() {
    let dag = build_calls_dag(
        "python_dotted_import_chain_names_the_submodule",
        &[
            ("app/__init__.py", ""),
            ("app/sub/__init__.py", ""),
            (
                "app/sub/core.py",
                "def other():\n    pass\n\nclass Engine:\n    def start(self):\n        pass\n",
            ),
            ("app/sub/deep/leaf.py", "def leaf():\n    pass\n"),
            ("app/sub/deep/__init__.py", ""),
            (
                "app/main.py",
                "import app.sub.core\nimport app.sub.deep.leaf\n\ndef a():\n    app.sub.core.other()\n\ndef b():\n    app.sub.core.Engine().start()\n\ndef c():\n    app.sub.deep.leaf.leaf()\n",
            ),
        ],
    );
    assert_edge(&dag, "app/main.py::a", "app/sub/core.py::other");
    assert_edge(&dag, "app/main.py::b", "app/sub/core.py::Engine.start");
    assert_edge(&dag, "app/main.py::c", "app/sub/deep/leaf.py::leaf");
}

/// PY-2: `with X() as v` calls `X.__enter__` and `X.__exit__` and binds `v` to what
/// `__enter__` returns (`async with`: `__aenter__` / `__aexit__`); an `@contextmanager`
/// generator binds what it yields; an external manager hands out itself.
#[test]
fn python_with_statement_runs_enter_and_exit() {
    let dag = build_calls_dag(
        "python_with_statement_runs_enter_and_exit",
        &[(
            "db.py",
            concat!(
                "import requests\n",
                "from contextlib import contextmanager\n",
                "from typing import Iterator\n",
                "class Cursor:\n",
                "    def execute(self, sql): pass\n",
                "    def close(self): pass\n",
                "class Connection:\n",
                "    def __enter__(self) -> Cursor:\n",
                "        return Cursor()\n",
                "    def __exit__(self, *exc):\n",
                "        self.close()\n",
                "    def close(self): pass\n",
                "class Selfish:\n",
                "    def __enter__(self):\n",
                "        return self\n",
                "    def __exit__(self, *exc): pass\n",
                "    def go(self): pass\n",
                "class AConn:\n",
                "    async def __aenter__(self) -> Cursor:\n",
                "        return Cursor()\n",
                "    async def __aexit__(self, *exc): pass\n",
                "    def execute(self, sql): pass\n",
                "@contextmanager\n",
                "def cursor() -> Iterator[Cursor]:\n",
                "    yield Cursor()\n",
                "def run():\n",
                "    with Connection() as cur:\n",
                "        cur.execute('select 1')\n",
                "        cur.close()\n",
                "def run_plain():\n",
                "    with Connection():\n",
                "        pass\n",
                "def run_self():\n",
                "    with Selfish() as s:\n",
                "        s.go()\n",
                "async def run_async():\n",
                "    async with AConn() as cur:\n",
                "        cur.execute('y')\n",
                "def run_generator():\n",
                "    with cursor() as cur:\n",
                "        cur.execute('z')\n",
                "def run_external():\n",
                "    with requests.Session() as s:\n",
                "        s.mount('u')\n",
            ),
        )],
    );
    assert_edge(&dag, "db.py::run", "db.py::Connection.__enter__");
    assert_edge(&dag, "db.py::run", "db.py::Connection.__exit__");
    assert_edge(&dag, "db.py::run", "db.py::Cursor.execute");
    assert_edge(&dag, "db.py::run", "db.py::Cursor.close");
    assert_no_edge_any_confidence(&dag, "db.py::run", "db.py::Connection.close");
    assert_edge(&dag, "db.py::run_plain", "db.py::Connection.__enter__");
    assert_edge(&dag, "db.py::run_plain", "db.py::Connection.__exit__");
    assert_edge(&dag, "db.py::run_self", "db.py::Selfish.go");
    assert_edge(&dag, "db.py::run_async", "db.py::AConn.__aenter__");
    assert_edge(&dag, "db.py::run_async", "db.py::AConn.__aexit__");
    assert_edge(&dag, "db.py::run_async", "db.py::Cursor.execute");
    assert_no_edge_any_confidence(&dag, "db.py::run_async", "db.py::AConn.execute");
    assert_edge(&dag, "db.py::run_generator", "db.py::cursor");
    assert_edge(&dag, "db.py::run_generator", "db.py::Cursor.execute");
    assert_external_edge(&dag, "db.py::run_external", "requests.Session.mount");
}

/// PY-5: a comprehension's targets are its own: they never retype or shadow the enclosing
/// function's names after it.
#[test]
fn python_comprehension_targets_do_not_leak() {
    let dag = build_calls_dag(
        "python_comprehension_targets_do_not_leak",
        &[(
            "m.py",
            concat!(
                "class Alpha:\n",
                "    def f(self): pass\n",
                "class Beta:\n",
                "    def f(self): pass\n",
                "def process(): pass\n",
                "def run(item: Beta, items: list[Alpha]):\n",
                "    names = [item.f() for item in items]\n",
                "    item.f()\n",
                "def run2():\n",
                "    total = [process for process in range(3)]\n",
                "    process()\n",
                "def run3(item: Beta, items: list[Alpha]):\n",
                "    gen = {k: item for k, item in enumerate(items)}\n",
                "    item.f()\n",
            ),
        )],
    );
    assert_edge(&dag, "m.py::run", "m.py::Alpha.f");
    assert_edge(&dag, "m.py::run", "m.py::Beta.f");
    assert_edge(&dag, "m.py::run2", "m.py::process");
    assert_edge(&dag, "m.py::run3", "m.py::Beta.f");
    assert_no_edge_any_confidence(&dag, "m.py::run3", "m.py::Alpha.f");
}

/// PY-8: a call through a subscript (a dispatch table) or through a call's result is a call
/// site: each function a visible table holds is possibly called, a function the inner call
/// returns is called, and a table the file does not show is reported, never dropped.
#[test]
fn python_subscript_and_call_result_callees() {
    let files = [(
        "m.py",
        concat!(
            "def on_a(): pass\n",
            "def on_b(): pass\n",
            "HANDLERS = {'a': on_a, 'b': on_b}\n",
            "PIPELINE = [on_a, on_b]\n",
            "def dispatch(kind):\n",
            "    HANDLERS[kind]()\n",
            "def first():\n",
            "    PIPELINE[0]()\n",
            "def local_table(kind):\n",
            "    table = {'a': on_a}\n",
            "    table[kind]()\n",
            "def getter():\n",
            "    return on_a\n",
            "def curried():\n",
            "    getter()()\n",
            "def unknown(handlers, kind):\n",
            "    handlers[kind]()\n",
        ),
    )];
    let dag = build_calls_dag("python_subscript_and_call_result_callees", &files);
    assert_edge_confidence(&dag, "m.py::dispatch", "m.py::on_a", Confidence::Possible);
    assert_edge_confidence(&dag, "m.py::dispatch", "m.py::on_b", Confidence::Possible);
    assert_edge(&dag, "m.py::first", "m.py::on_b");
    assert_edge_confidence(&dag, "m.py::local_table", "m.py::on_a", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "m.py::local_table", "m.py::on_b");
    assert_edge(&dag, "m.py::curried", "m.py::getter");
    assert_edge(&dag, "m.py::curried", "m.py::on_a");
    assert_unresolved_call(&dag, "m.py", "handlers[kind]");
    let audit = audit_calls(
        "python_subscript_and_call_result_callees_audit",
        &registry(),
        &files,
    );
    assert_no_silent_calls(&audit);
}

/// PY-14: decorators and parameter defaults run when the `def` statement does, in the scope
/// that runs it (`module_init` at module level and in class bodies, the enclosing function
/// for a nested `def`); applying a workspace decorator calls it with the function, and a
/// decorator factory's returned decorator is called too.
#[test]
fn python_decorators_and_defaults_run_at_definition_time() {
    let dag = build_calls_dag(
        "python_decorators_and_defaults_run_at_definition_time",
        &[(
            "app.py",
            concat!(
                "def h(): pass\n",
                "def deco(fn):\n",
                "    return fn\n",
                "def retry(times):\n",
                "    def wrap(fn):\n",
                "        return fn\n",
                "    return wrap\n",
                "@deco\n",
                "def endpoint(cb=h()):\n",
                "    pass\n",
                "@retry(times=3)\n",
                "def flaky():\n",
                "    pass\n",
                "class Svc:\n",
                "    @deco\n",
                "    def run(self, x=h()):\n",
                "        pass\n",
                "def outer():\n",
                "    @deco\n",
                "    def inner(y=h()):\n",
                "        pass\n",
                "    return inner\n",
            ),
        )],
    );
    assert_edge(&dag, "app.py::module-init", "app.py::deco");
    assert_edge(&dag, "app.py::module-init", "app.py::h");
    assert_edge(&dag, "app.py::module-init", "app.py::retry");
    assert_edge(&dag, "app.py::module-init", "app.py::retry.wrap");
    for decorated in ["app.py::endpoint", "app.py::flaky", "app.py::Svc.run"] {
        assert_no_edge_any_confidence(&dag, decorated, "app.py::deco");
        assert_no_edge_any_confidence(&dag, decorated, "app.py::h");
        assert_no_edge_any_confidence(&dag, decorated, "app.py::retry");
    }
    assert_edge(&dag, "app.py::outer", "app.py::deco");
    assert_edge(&dag, "app.py::outer", "app.py::h");
    assert_no_edge_any_confidence(&dag, "app.py::outer.inner", "app.py::deco");
    assert_no_edge_any_confidence(&dag, "app.py::outer.inner", "app.py::h");
}

/// PY-11: `super().m()` in a mixin that lists no bases reaches the class after it in the
/// MRO of the classes mixing it in (possibly: other subclasses may differ), and is reported
/// when no class of the file mixes it in, never dropped.
#[test]
fn python_super_in_mixin_reaches_next_base() {
    let files = [(
        "models.py",
        concat!(
            "class Model:\n",
            "    def save(self): pass\n",
            "class AuditMixin:\n",
            "    def save(self):\n",
            "        record_audit()\n",
            "        super().save()\n",
            "class Post(AuditMixin, Model):\n",
            "    pass\n",
            "class Lonely:\n",
            "    def run(self):\n",
            "        super().run()\n",
            "def record_audit(): pass\n",
        ),
    )];
    let dag = build_calls_dag("python_super_in_mixin_reaches_next_base", &files);
    assert_edge_confidence(
        &dag,
        "models.py::AuditMixin.save",
        "models.py::Model.save",
        Confidence::Possible,
    );
    assert_no_edge_any_confidence(
        &dag,
        "models.py::AuditMixin.save",
        "models.py::AuditMixin.save",
    );
    assert_unresolved_call(&dag, "models.py", "super().run()");
    let audit = audit_calls(
        "python_super_in_mixin_reaches_next_base_audit",
        &registry(),
        &files,
    );
    assert_no_silent_calls(&audit);
}

/// Whether `dag` reports the call `expression` of `file` as unresolved.
fn is_unresolved(dag: &Dag, file: &str, expression: &str) -> bool {
    dag.unresolved_internal
        .iter()
        .any(|call| call.file == file && call.expression == expression)
}

/// PY-5: a comprehension variable that is called (`[helper() for helper in fns]`) is the
/// comprehension's own local, in a function and at module level: never the global `helper`.
#[test]
fn python_called_comprehension_variable_is_local() {
    let dag = build_calls_dag(
        "python_called_comprehension_variable_is_local",
        &[(
            "m.py",
            concat!(
                "def helper(): pass\n",
                "def g(fns):\n",
                "    return [helper() for helper in fns]\n",
                "HOOKS = [helper() for helper in [g]]\n",
                "def after():\n",
                "    helper()\n",
            ),
        )],
    );
    assert_no_edge_any_confidence(&dag, "m.py::g", "m.py::helper");
    assert_no_edge_any_confidence(&dag, "m.py::module-init", "m.py::helper");
    // Reported as written: the `__call__` the comprehension variable is lowered to is not
    // source text (PY3-6).
    assert_unresolved_call(&dag, "m.py", "helper()");
    assert_edge(&dag, "m.py::after", "m.py::helper");
}

/// A literal receiver and a local or parameter typed as a builtin (`str`, `dict`, `list`)
/// run the builtin's own method, even when a workspace class declares a method of that
/// name: suppressed as builtin, never linked and never reported unresolved.
#[test]
fn python_builtin_typed_receivers_are_builtin_calls() {
    let files = [(
        "m.py",
        concat!(
            "class Repo:\n",
            "    def get(self, k): pass\n",
            "    def join(self, x): pass\n",
            "    def append(self, x): pass\n",
            "def f(xs, s: str, d: dict, items: list[int]):\n",
            "    '/'.join(xs)\n",
            "    [].append(1)\n",
            "    {}.get(1)\n",
            "    s.join(xs)\n",
            "    d.get(1)\n",
            "    items.append(2)\n",
            "    t = 'a'\n",
            "    t.join(xs)\n",
            "    u = {}\n",
            "    u.get(2)\n",
            "def g(r):\n",
            "    r.get(1)\n",
        ),
    )];
    let dag = build_calls_dag("python_builtin_typed_receivers_are_builtin_calls", &files);
    for method in ["get", "join", "append"] {
        assert_no_edge_any_confidence(&dag, "m.py::f", &format!("m.py::Repo.{method}"));
    }
    for expr in [
        "\"/\".join()",
        "'/'.join()",
        "[].append()",
        "{}.get()",
        "s.join()",
        "d.get()",
        "items.append()",
        "t.join()",
        "u.get()",
    ] {
        assert!(
            !is_unresolved(&dag, "m.py", expr),
            "{expr} reported unresolved"
        );
    }
    // An untyped receiver could be a `Repo`: still reported.
    assert_unresolved_call(&dag, "m.py", "r.get()");
    let audit = audit_calls(
        "python_builtin_typed_receivers_are_builtin_calls_audit",
        &registry(),
        &files,
    );
    assert_no_silent_calls(&audit);
}

/// Constructing a parametrized class (`Context[dict](..)`) runs its `__init__` and types
/// the `with` target; a class a function defines (a schema in a test) types what it constructs.
#[test]
fn python_parametrized_and_function_local_class_construction() {
    let dag = build_calls_dag(
        "python_parametrized_and_function_local_class_construction",
        &[
            (
                "pkg/base.py",
                concat!(
                    "from typing import Generic, TypeVar\n",
                    "T = TypeVar('T')\n",
                    "class Schema:\n",
                    "    def load(self, data): pass\n",
                    "class Context(Generic[T]):\n",
                    "    def __init__(self, value: T): pass\n",
                    "    def __enter__(self): return self\n",
                    "    def __exit__(self, *a): pass\n",
                ),
            ),
            (
                "scenario.py",
                concat!(
                    "from pkg.base import Context, Schema\n",
                    "def run_one():\n",
                    "    class MySchema(Schema):\n",
                    "        def extra(self): pass\n",
                    "    MySchema().load({})\n",
                    "    s = MySchema()\n",
                    "    s.extra()\n",
                    "    with Context[dict]({}):\n",
                    "        pass\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "scenario.py::run_one", "pkg/base.py::Schema.load");
    assert_edge(
        &dag,
        "scenario.py::run_one",
        "scenario.py::run_one.MySchema.extra",
    );
    assert_edge(
        &dag,
        "scenario.py::run_one",
        "pkg/base.py::Context.__init__",
    );
    assert_edge(
        &dag,
        "scenario.py::run_one",
        "pkg/base.py::Context.__enter__",
    );
    assert_no_edge_any_confidence(
        &dag,
        "scenario.py::run_one",
        "pkg/base.py::Context.__call__",
    );
}

/// `self.f = copy.deepcopy(self.f)` keeps the field's type for later calls through it.
#[test]
fn python_deepcopy_of_same_field_keeps_its_type() {
    let dag = build_calls_dag(
        "python_deepcopy_of_same_field_keeps_its_type",
        &[(
            "m.py",
            concat!(
                "import copy\n",
                "class Field:\n",
                "    def bind(self): pass\n",
                "def make() -> Field:\n",
                "    return Field()\n",
                "class Holder:\n",
                "    def __init__(self):\n",
                "        self.inner = make()\n",
                "    def rebind(self):\n",
                "        self.inner = copy.deepcopy(self.inner)\n",
                "        self.inner.bind()\n",
            ),
        )],
    );
    assert_edge(&dag, "m.py::Holder.rebind", "m.py::Field.bind");
}

/// PY-10: every `sys.stdlib_module_names` module is a stdlib boundary (`cProfile`,
/// `graphlib`, `tomllib`, `_thread`), and a module outside it is third-party.
#[test]
fn python_stdlib_modules_are_stdlib_boundaries() {
    let dag = build_calls_dag(
        "python_stdlib_modules_are_stdlib_boundaries",
        &[(
            "cli.py",
            concat!(
                "import cProfile, graphlib, tomllib, _thread, requests\n",
                "def main():\n",
                "    cProfile.run('x')\n",
                "    graphlib.TopologicalSorter()\n",
                "    tomllib.loads('')\n",
                "    _thread.get_ident()\n",
                "    requests.get('u')\n",
            ),
        )],
    );
    let kind = |id: &str| {
        dag.external_boundaries
            .iter()
            .find(|boundary| boundary.id == id)
            .map(|boundary| boundary.kind)
    };
    for id in [
        "ext::cProfile.run",
        "ext::graphlib.TopologicalSorter",
        "ext::tomllib.loads",
        "ext::_thread.get_ident",
    ] {
        assert_eq!(kind(id), Some(ExternalKind::Stdlib), "{id}");
    }
    assert_eq!(kind("ext::requests.get"), Some(ExternalKind::Dependency));
}

/// A loop body may run zero times: a binding made in it is one alternative after the loop.
#[test]
fn python_loop_binding_is_one_arm() {
    let dag = build_calls_dag(
        "python_loop_binding_is_one_arm",
        &[(
            "m.py",
            concat!(
                "class A:\n",
                "    def m(self): pass\n",
                "class B:\n",
                "    def m(self): pass\n",
                "def run(xs):\n",
                "    v = A()\n",
                "    for x in xs:\n",
                "        v = B()\n",
                "    v.m()\n",
            ),
        )],
    );
    assert_edge_confidence(&dag, "m.py::run", "m.py::A.m", Confidence::Possible);
    assert_edge_confidence(&dag, "m.py::run", "m.py::B.m", Confidence::Possible);
}

/// A marker decorator's call (`@dataclass(frozen=True)`) runs when the class statement does;
/// `from pkg import validate` stays the submodule when a list literal (`validate=[validate]`)
/// passes a same-named local, which is no type subscript.
#[test]
fn python_marker_decorator_call_and_list_literal_submodule_use() {
    let dag = build_calls_dag(
        "python_marker_decorator_call_and_list_literal_submodule_use",
        &[
            ("pkg/__init__.py", ""),
            (
                "pkg/validate.py",
                "class Length:\n    def __init__(self, n): pass\n",
            ),
            (
                "app.py",
                concat!(
                    "from dataclasses import dataclass\n",
                    "from pkg import validate\n",
                    "@dataclass(frozen=True)\n",
                    "class Policy:\n",
                    "    limit: int = 1\n",
                    "def build():\n",
                    "    return validate.Length(3)\n",
                    "def other():\n",
                    "    def validate(v): pass\n",
                    "    return dict(validate=[validate])\n",
                ),
            ),
        ],
    );
    assert_external_edge(&dag, "app.py::module-init", "ext::dataclasses.dataclass");
    assert_edge(&dag, "app.py::build", "pkg/validate.py::Length.__init__");
}

/// A chain on a module alias (`import datetime as dt`) is named by the module, never by the
/// alias (`ext::datetime.date.strftime`, not `ext::datetime.dt.date.strftime`).
#[test]
fn python_module_alias_chain_named_by_module() {
    let dag = build_calls_dag(
        "python_module_alias_chain_named_by_module",
        &[(
            "m.py",
            "import datetime as dt\ndef f():\n    return dt.date(2014, 8, 21).strftime('%d')\n",
        )],
    );
    assert_external_edge(&dag, "m.py::f", "ext::datetime.date.strftime");
    assert!(
        dag.external_boundaries
            .iter()
            .all(|boundary| !boundary.id.contains(".dt.")),
        "alias leaked into an external id"
    );
}

/// PY-7: `from m import *` binds exactly the names `__all__` lists (literal, `+=`,
/// `.extend`, `.append`), an underscore name included when listed, and re-exports through a
/// package `__init__.py`; a computed `__all__` falls back to the underscore rule.
#[test]
fn python_star_import_honours_dunder_all() {
    let dag = build_calls_dag(
        "python_star_import_honours_dunder_all",
        &[
            (
                "lib/b.py",
                "__all__ = ['shown', '_listed']\n__all__ += ['added']\n__all__.extend(['extended'])\n__all__.append('appended')\n\ndef shown(): pass\ndef hidden(): pass\ndef _listed(): pass\ndef added(): pass\ndef extended(): pass\ndef appended(): pass\n",
            ),
            ("lib/__init__.py", "from lib.b import *\n"),
            (
                "dyn.py",
                "import other\n__all__ = other.__all__ + ['x']\n\ndef public(): pass\ndef _private(): pass\n",
            ),
            (
                "main.py",
                "from lib.b import *\nfrom lib import *\nfrom dyn import *\n\ndef run():\n    shown()\n    hidden()\n    _listed()\n    added()\n    extended()\n    appended()\n    public()\n    _private()\n",
            ),
        ],
    );
    for name in ["shown", "_listed", "added", "extended", "appended"] {
        assert_edge(&dag, "main.py::run", &format!("lib/b.py::{name}"));
    }
    assert_no_edge_any_confidence(&dag, "main.py::run", "lib/b.py::hidden");
    assert_unresolved_call(&dag, "main.py", "hidden()");
    assert_edge(&dag, "main.py::run", "dyn.py::public");
    assert_no_edge_any_confidence(&dag, "main.py::run", "dyn.py::_private");
}

/// PY-7: a name reached only through a package's `from .b import *` follows the chain,
/// and `__all__` of the inner module still filters it.
#[test]
fn python_star_reexport_chain_through_init() {
    let dag = build_calls_dag(
        "python_star_reexport_chain_through_init",
        &[
            (
                "pkg/b.py",
                "__all__ = ['api']\n\ndef api(): pass\ndef internal(): pass\n",
            ),
            ("pkg/__init__.py", "from pkg.b import *\n"),
            (
                "main.py",
                "from pkg import *\n\ndef run():\n    api()\n    internal()\n",
            ),
        ],
    );
    assert_edge(&dag, "main.py::run", "pkg/b.py::api");
    assert_no_edge_any_confidence(&dag, "main.py::run", "pkg/b.py::internal");
}

/// PY-12: a `.pyi` stub beside its `.py` adds no callables; a stub alone keeps its nodes.
#[test]
fn python_stub_beside_source_adds_no_nodes() {
    let dag = build_calls_dag(
        "python_stub_beside_source_adds_no_nodes",
        &[
            ("m.py", "def f(): pass\nclass C:\n    def g(self): pass\n"),
            (
                "m.pyi",
                "def f() -> None: ...\nclass C:\n    def g(self) -> None: ...\n",
            ),
            ("only.pyi", "def s() -> None: ...\n"),
            (
                "main.py",
                "from m import f, C\nfrom only import s\n\ndef run():\n    f()\n    C().g()\n    s()\n",
            ),
        ],
    );
    assert!(
        dag.nodes.iter().all(|node| !node.id.starts_with("m.pyi::")),
        "{:?}",
        dag.nodes.iter().map(|node| &node.id).collect::<Vec<_>>()
    );
    assert_edge(&dag, "main.py::run", "m.py::f");
    assert_edge(&dag, "main.py::run", "m.py::C.g");
    assert_no_edge_any_confidence(&dag, "main.py::run", "m.pyi::f");
    assert!(dag.nodes.iter().any(|node| node.id == "only.pyi::s"));
}

/// PY-13: a later `def` of the same name supersedes an earlier one in the same scope
/// (module-level and in a class); conditional and decorated definitions stay alternatives,
/// and a module-level call between the two binds the earlier.
#[test]
fn python_sequential_redefinition_supersedes() {
    let dag = build_calls_dag(
        "python_sequential_redefinition_supersedes",
        &[(
            "m.py",
            "import sys\n\ndef f(): pass\nf()\ndef f(): pass\n\nif sys.platform == 'win32':\n    def g(): pass\nelse:\n    def g(): pass\n\n@register\ndef h(): pass\ndef h(): pass\n\nclass K:\n    def m(self): pass\n    def m(self): pass\n\ndef run(k: K):\n    f()\n    g()\n    h()\n    k.m()\n",
        )],
    );
    assert_edge(&dag, "m.py::run", "m.py::f#5");
    assert_no_edge_any_confidence(&dag, "m.py::run", "m.py::f#3");
    assert_edge(&dag, "m.py::module-init", "m.py::f#3");
    assert_edge(&dag, "m.py::run", "m.py::g#8");
    assert_edge(&dag, "m.py::run", "m.py::g#10");
    assert_edge(&dag, "m.py::run", "m.py::h#14");
    assert_edge(&dag, "m.py::run", "m.py::K.m#18");
    assert_no_edge_any_confidence(&dag, "m.py::run", "m.py::K.m#17");
}

/// Item 8: a method on what an external call returns is named by the type a stdlib table
/// gives that result (`re.Pattern`, `logging.Logger`, `datetime.datetime`), never by the
/// access path; an untyped result (`json.loads`, a third-party call) is unresolved with its
/// own reason. A subclass of an external context manager is itself in `with ... as s`, an
/// upper-case module alias of a class is the class, and a local holding a returned
/// function is called without a spurious `__call__`.
#[test]
fn python_external_results_and_aliases() {
    let dag = build_calls_dag(
        "python_external_results_and_aliases",
        &[
            (
                "pkg/fields.py",
                "class Url:\n    def __init__(self, x): pass\n    def check(self): pass\nURL = Url\n",
            ),
            (
                "m.py",
                "import contextlib\nimport datetime as dt\nimport re\nimport logging\nimport json\nimport thirdparty\nfrom pkg import fields\n\nclass Inherits(contextlib.AbstractContextManager):\n    def work(self): pass\n\ndef getter():\n    return helper\n\ndef helper(): pass\n\ndef main():\n    with Inherits() as s:\n        s.work()\n    f = getter()\n    f()\n    fields.URL('a').check()\n    dt.datetime.now().isoformat()\n    re.compile('x').match('y')\n    logging.getLogger('a').info('x')\n    json.loads('1').get('a')\n    thirdparty.make().go()\n",
            ),
        ],
    );
    assert_edge(&dag, "m.py::main", "m.py::Inherits.work");
    assert_edge(&dag, "m.py::main", "m.py::helper");
    assert_edge(&dag, "m.py::main", "pkg/fields.py::Url.check");
    assert_edge(&dag, "m.py::main", "ext::datetime.datetime.now");
    assert_edge(&dag, "m.py::main", "ext::re.Pattern.match");
    assert_edge(&dag, "m.py::main", "ext::logging.Logger.info");
    assert_edge(&dag, "m.py::main", "ext::thirdparty.make");
    assert_no_edge_any_confidence(&dag, "m.py::main", "ext::re.compile.match");
    assert_no_edge_any_confidence(&dag, "m.py::main", "ext::thirdparty.make.go");
    assert_no_edge_any_confidence(&dag, "m.py::main", "ext::json.loads.get");
    // No workspace source could type what these external calls return: the method calls on
    // them are steps of opaque external chains, not unresolved calls. A chain headed in the
    // standard library is a gap of the type table (`kind: "stdlib"`).
    uhdiff_test_harness::assert_opaque_chain(
        &dag,
        "m.py",
        "json.loads('1').get()",
        "ext::json.loads",
        ExternalKind::Stdlib,
    );
    uhdiff_test_harness::assert_opaque_chain(
        &dag,
        "m.py",
        ".go()",
        "ext::thirdparty.make",
        ExternalKind::Dependency,
    );
    assert_eq!(
        (dag.stats.opaque_external, dag.stats.untyped_stdlib),
        (1, 1),
        "{:?}",
        dag.opaque_external_chains
    );
    assert!(
        dag.unresolved_internal
            .iter()
            .all(|entry| !entry.expression.contains("__call__")),
        "{:?}",
        dag.unresolved_internal
    );
}

/// PY3-R1: a subscript reads what the container holds, never the container. A
/// `defaultdict(F)` holds what `F()` makes (a builtin `list`, a workspace class), a typed
/// mapping its value type, a `Counter` counts, a class what its `__getitem__` declares; a
/// factory that names no class leaves the element untyped.
#[test]
fn python_subscript_reads_the_mapping_value_type() {
    let files = [(
        "m.py",
        "import collections\nfrom collections import defaultdict, OrderedDict, Counter, ChainMap, deque\n\nclass Foo:\n    def go(self): pass\n    def append(self, x): pass\n\nclass Box:\n    def __getitem__(self, k) -> Foo:\n        return Foo()\n    def go(self): pass\n\nclass Holder:\n    def __init__(self):\n        self.groups = defaultdict(list)\n        self.foos = defaultdict(Foo)\n    def run(self, k):\n        self.groups[k].append(k)\n        self.foos[k].go()\n\ndef lists(keys):\n    groups = defaultdict(list)\n    for k in keys:\n        groups[k].append(k)\n    counts = Counter()\n    counts['a'].bit_length()\n\ndef foos():\n    made = defaultdict(Foo)\n    made['a'].go()\n    made['a'].append(1)\n    via_module = collections.defaultdict(lambda: Foo())\n    via_module['x'].go()\n    for key, val in made.items():\n        val.go()\n    made.get('a').go()\n\ndef typed():\n    od: dict[str, Foo] = OrderedDict()\n    od['a'].go()\n    cm: ChainMap[str, Foo] = ChainMap()\n    cm['a'].go()\n    dq: deque[Foo] = deque()\n    dq[0].go()\n\ndef boxed():\n    box = Box()\n    box[0].go()\n\ndef unknown():\n    made = defaultdict(lambda: make())\n    made['a'].go()\n    made['a'].append(1)\n\ndef make():\n    return 1\n",
    )];
    let dag = build_calls_dag("python_subscript_reads_the_mapping_value_type", &files);
    assert_edge(&dag, "m.py::foos", "m.py::Foo.go");
    assert_edge(&dag, "m.py::foos", "m.py::Foo.append");
    assert_edge(&dag, "m.py::typed", "m.py::Foo.go");
    assert_edge(&dag, "m.py::boxed", "m.py::Foo.go");
    assert_edge(&dag, "m.py::Holder.run", "m.py::Foo.go");
    assert_no_edge_any_confidence(&dag, "m.py::boxed", "m.py::Box.go");
    assert_no_edge_any_confidence(&dag, "m.py::lists", "m.py::Foo.append");
    assert_no_edge_any_confidence(&dag, "m.py::Holder.run", "m.py::Foo.append");
    assert_no_edge_any_confidence(&dag, "m.py::unknown", "m.py::Foo.go");
    assert_no_edge_any_confidence(&dag, "m.py::unknown", "m.py::Foo.append");
    assert!(
        dag.edges.iter().all(|edge| {
            !edge.to.starts_with("ext::collections.defaultdict.")
                && !edge.to.starts_with("ext::collections.Counter.")
        }),
        "a container's own id named its element's method: {:?}",
        dag.edges.iter().map(|edge| &edge.to).collect::<Vec<_>>()
    );
    assert_unresolved_call(&dag, "m.py", "made['a'].go()");
    let audit = audit_calls(
        "python_subscript_reads_the_mapping_value_type",
        &registry(),
        &files,
    );
    assert_no_silent_calls(&audit);
}

/// PY3-9: one rule for calls into builtins. `super().__init__()` into a builtin base
/// (`Exception`, `dict`, the implicit `object`), directly or through a workspace base that
/// inherits it, a method of a builtin value and a call through the builtin class itself
/// are all counted as the language's own: no `ext::` id, no unresolved entry. A method the
/// builtin lacks is reported, and a cooperative mixin's `super().handle()` stays untyped.
#[test]
fn python_calls_into_builtins_follow_one_rule() {
    let files = [(
        "e.py",
        "class AppError(Exception):\n    def __init__(self, msg):\n        super().__init__(msg)\n\nclass Quiet(Exception):\n    pass\n\nclass NotFound(Quiet):\n    def __init__(self, msg):\n        super().__init__(msg)\n        super().with_traceback(None)\n\nclass Deep(AppError):\n    def __init__(self, msg):\n        super().__init__(msg)\n\nclass Box(dict):\n    def get(self, k):\n        return super().get(k)\n    def nope(self):\n        return super().nope()\n\nclass Plain:\n    def __init__(self):\n        super().__init__()\n\nclass Mixin:\n    def handle(self):\n        super().handle()\n\nclass Old(Exception):\n    def __init__(self, msg):\n        Exception.__init__(self, msg)\n        object.__setattr__(self, 'a', 1)\n\ndef values(e: ValueError, n: int, s: str):\n    e.with_traceback(None)\n    n.bit_length()\n    s.zfill(3)\n    s.frobnicate()\n",
    )];
    let dag = build_calls_dag("python_calls_into_builtins_follow_one_rule", &files);
    assert_edge(&dag, "e.py::Deep.__init__", "e.py::AppError.__init__");
    assert!(
        dag.edges.iter().all(|edge| !edge.to.starts_with("ext::")),
        "a builtin was named as a library boundary: {:?}",
        dag.edges.iter().map(|edge| &edge.to).collect::<Vec<_>>()
    );
    let unresolved: Vec<(&str, &str)> = dag
        .unresolved_internal
        .iter()
        .map(|entry| (entry.expression.as_str(), entry.reason.as_str()))
        .collect();
    assert_eq!(
        unresolved,
        [
            ("super().nope()", "method not found on receiver type"),
            ("super().handle()", "unknown receiver type"),
            ("s.frobnicate()", "method not found on receiver type"),
        ],
    );
    let audit = audit_calls(
        "python_calls_into_builtins_follow_one_rule",
        &registry(),
        &files,
    );
    assert_no_silent_calls(&audit);
    assert_suppressed(&audit, Suppression::BuiltinOnBuiltinReceiver, 10);
}

/// Sources of [`python_opaque_external_chains_are_not_unresolved`] and
/// [`python_workspace_types_passing_through_external_code_get_possible_edges`].
const OPAQUE_CHAIN_SOURCES: &[(&str, &str)] = &[
    ("pet.py", "class Pet:\n    def feed(self):\n        pass\n"),
    (
        "m.py",
        concat!(
            "import thirdparty\n",
            "from thirdparty import Box, wrap\n",
            "from pet import Pet\n",
            "\n",
            "session = thirdparty.Session()\n",
            "\n",
            "def run(pet: Pet, pets: list[Pet], anything):\n",
            "    thirdparty.make().go().further()\n", // 8
            "    made = thirdparty.make()\n",         // 9
            "    made.items[0].go()\n",               // 10
            "    for item in made.items:\n",          // 11
            "        item.go()\n",                    // 12
            "    session.get(\"u\").json()\n",        // 13
            "    wrap(pet).feed()\n",                 // 14
            "    Box(pet).value.feed()\n",            // 15
            "    thirdparty.first(pets).feed()\n",    // 16
            "    wrap(pet).go().go()\n",              // 17
            "    wrap(anything).first().feed()\n",    // 18
            "    anything.feed()\n",                  // 19
            "\n",
            "\n",
            "@thirdparty.task\n",
            "def decorated(pet: Pet):\n",
            "    thirdparty.current().retry(pet).feed()\n", // 24
        ),
    ),
];

/// A method call on a value third-party code produced is a step of an opaque external chain,
/// whether the value is a call result, a local, a loop variable over it, an element of it or
/// a method result of a module-level variable. An untyped parameter, and an
/// element taken out of an external value it flowed into, stay unresolved calls.
#[test]
fn python_opaque_external_chains_are_not_unresolved() {
    use uhdiff_test_harness::{
        assert_no_opaque_chain, assert_opaque_chain, assert_unresolved_reason,
    };

    let dag = build_calls_dag(
        "python_opaque_external_chains_are_not_unresolved",
        OPAQUE_CHAIN_SOURCES,
    );
    for (expression, head) in [
        (".go().further()", "ext::thirdparty.make"),
        ("made.items[0].go()", "ext::thirdparty.make"),
        ("item.go()", "ext::thirdparty.make"),
        ("session.get(\"u\").json()", "ext::thirdparty.Session.get"),
        ("wrap(pet).go().go()", "ext::thirdparty.wrap"),
    ] {
        assert_opaque_chain(&dag, "m.py", expression, head, ExternalKind::Dependency);
    }
    // `wrap(anything).first()` itself runs third-party code on a third-party value.
    assert!(
        dag.opaque_external_chains
            .iter()
            .any(|chain| chain.expression == "wrap(anything).first()"
                && chain.head == "ext::thirdparty.wrap"),
        "{:?}",
        dag.opaque_external_chains
    );
    for expression in ["wrap(anything).first().feed()", "anything.feed()"] {
        assert_unresolved_reason(&dag, "m.py", expression, "unknown receiver type");
        assert_no_opaque_chain(&dag, "m.py", expression);
    }
    assert_eq!(dag.stats.unresolved, 2, "{:?}", dag.unresolved_internal);
    assert_eq!(
        dag.stats.untyped_stdlib, 0,
        "{:?}",
        dag.opaque_external_chains
    );
    let audit = audit_calls(
        "python_opaque_external_chains_are_not_unresolved",
        &registry(),
        OPAQUE_CHAIN_SOURCES,
    );
    assert_no_silent_calls(&audit);
    assert_eq!(audit.unresolved_total(), 2, "{:?}", audit.unresolved);
    assert!(audit.opaque_external >= 6, "{:?}", audit.opaque_samples);
}

/// A workspace value passed into third-party code (a wrapper function, a container, a
/// decorator's helper) whose method is called on what came back gets a possible
/// `external-passthrough` edge.
#[test]
fn python_workspace_types_passing_through_external_code_get_possible_edges() {
    use uhdiff_test_harness::{PossibleReason, assert_possible_edge};

    let dag = build_calls_dag(
        "python_workspace_types_passing_through_external_code_get_possible_edges",
        OPAQUE_CHAIN_SOURCES,
    );
    for from in ["m.py::run", "m.py::decorated"] {
        assert_possible_edge(
            &dag,
            from,
            "pet.py::Pet.feed",
            PossibleReason::ExternalPassthrough,
        );
        assert_no_certain_edge(&dag, from, "pet.py::Pet.feed");
    }
    let lines = dag
        .edges
        .iter()
        .find(|edge| edge.from.ends_with("m.py::run") && edge.to.ends_with("Pet.feed"))
        .map(|edge| edge.call_lines.clone());
    assert_eq!(lines, Some(vec![14, 15, 16]), "{:?}", dag.edges);
}

/// The dispatch kind, confidence and call lines of the edge `from` -> `to`, if any.
fn edge_of(dag: &Dag, from: &str, to: &str) -> Option<(DispatchKind, Confidence, Vec<u32>)> {
    dag.edges
        .iter()
        .find(|edge| edge.from == from && edge.to == to)
        .map(|edge| (edge.dispatch, edge.confidence, edge.call_lines.clone()))
}

/// The lines of the unresolved calls of `m.py`, sorted.
fn unresolved_lines(dag: &Dag) -> Vec<u32> {
    let mut lines: Vec<u32> = dag
        .unresolved_internal
        .iter()
        .filter(|call| call.file.ends_with("m.py"))
        .map(|call| call.line)
        .collect();
    lines.sort_unstable();
    lines
}

/// PY3-1: what a workspace function returns is typed by its declared element, value, tuple
/// position, optional or awaited type, and an unannotated generator by what it yields. A
/// mapping iterated directly gives keys, and a tuple position keeps its own type.
#[test]
fn python_function_results_are_typed_by_their_declared_elements() {
    let dag = build_calls_dag(
        "python_function_results_are_typed_by_their_declared_elements",
        &[(
            "m.py",
            concat!(
                "from typing import Iterator, Optional\n",
                "class Foo:\n",
                "    def run(self): pass\n",
                "class Bar:\n",
                "    def stop(self): pass\n",
                "def many() -> list[Foo]: return []\n",
                "def gen() -> Iterator[Foo]: yield Foo()\n",
                "def table() -> dict[str, Foo]: return {}\n",
                "def pair() -> tuple[Foo, Bar]: return Foo(), Bar()\n",
                "def maybe() -> Optional[Foo]: return None\n",
                "def plain():\n",
                "    yield Foo()\n",
                "async def coro() -> Foo: return Foo()\n",
                "async def agen():\n",
                "    yield Foo()\n",
                "def use(k):\n",
                "    for a in many():\n",
                "        a.run()\n",
                "    many()[0].run()\n",
                "    next(iter(gen())).run()\n",
                "    [b.run() for b in gen()]\n",
                "    table()[k].run()\n",
                "    for c in table().values():\n",
                "        c.run()\n",
                "    x, y = pair()\n",
                "    x.run()\n",
                "    y.stop()\n",
                "    maybe().run()\n",
                "    for d in plain():\n",
                "        d.run()\n",
                "async def ause():\n",
                "    (await coro()).run()\n",
                "    async for e in agen():\n",
                "        e.run()\n",
                "def neg():\n",
                "    for key in table():\n",
                "        key.run()\n",
                "    x, y = pair()\n",
                "    y.run()\n",
            ),
        )],
    );
    assert_eq!(
        edge_of(&dag, "m.py::use", "m.py::Foo.run"),
        Some((
            DispatchKind::Direct,
            Confidence::Certain,
            vec![18, 19, 20, 21, 22, 24, 26, 28, 30]
        )),
        "{:?}",
        dag.unresolved_internal
    );
    assert_edge(&dag, "m.py::use", "m.py::Bar.stop");
    assert_eq!(
        edge_of(&dag, "m.py::ause", "m.py::Foo.run")
            .map(|(_, confidence, lines)| (confidence, lines)),
        Some((Confidence::Certain, vec![32, 34]))
    );
    // A `dict` iterates its `str` keys, and the second tuple position is a `Bar`.
    assert_no_edge_any_confidence(&dag, "m.py::neg", "m.py::Foo.run");
}

/// PY3-2: a function passed as an argument is referenced, not called: a `function_ref`
/// edge. A call stays `direct`.
#[test]
fn python_callback_arguments_are_function_references() {
    let dag = build_calls_dag(
        "python_callback_arguments_are_function_references",
        &[(
            "m.py",
            concat!(
                "import functools\n",
                "import threading\n",
                "def work(x): pass\n",
                "def keyf(x): return x\n",
                "def direct():\n",
                "    work(1)\n",
                "def passes(items):\n",
                "    sorted(items, key=keyf)\n",
                "    map(work, items)\n",
                "    threading.Thread(target=work)\n",
                "    functools.partial(work, 1)\n",
            ),
        )],
    );
    assert_eq!(
        edge_of(&dag, "m.py::passes", "m.py::work"),
        Some((
            DispatchKind::FunctionRef,
            Confidence::Certain,
            vec![9, 10, 11]
        ))
    );
    assert_eq!(
        edge_of(&dag, "m.py::passes", "m.py::keyf").map(|(dispatch, _, _)| dispatch),
        Some(DispatchKind::FunctionRef)
    );
    assert_eq!(
        edge_of(&dag, "m.py::direct", "m.py::work").map(|(dispatch, _, _)| dispatch),
        Some(DispatchKind::Direct)
    );
}

/// PY3-3: an attribute holds what any assignment gave it (class body, `__init__`, another
/// method): several classes make each call possible. A declared type wins, and a single
/// assignment stays certain.
#[test]
fn python_attribute_type_is_the_union_of_its_assignments() {
    use uhdiff_test_harness::{PossibleReason, assert_possible_edge};

    let dag = build_calls_dag(
        "python_attribute_type_is_the_union_of_its_assignments",
        &[(
            "m.py",
            concat!(
                "class Repo:\n",
                "    def save(self): pass\n",
                "class NullRepo:\n",
                "    def save(self): pass\n",
                "class Svc:\n",
                "    repo = NullRepo()\n",
                "    def __init__(self):\n",
                "        self.repo = Repo()\n",
                "    def run(self):\n",
                "        self.repo.save()\n",
                "class Declared:\n",
                "    repo: Repo = NullRepo()\n",
                "    def run(self):\n",
                "        self.repo.save()\n",
                "class One:\n",
                "    def __init__(self):\n",
                "        self.repo = Repo()\n",
                "    def run(self):\n",
                "        self.repo.save()\n",
            ),
        )],
    );
    for to in ["m.py::Repo.save", "m.py::NullRepo.save"] {
        assert_possible_edge(&dag, "m.py::Svc.run", to, PossibleReason::UnionMember);
        assert_no_certain_edge(&dag, "m.py::Svc.run", to);
    }
    assert_edge_confidence(
        &dag,
        "m.py::Declared.run",
        "m.py::Repo.save",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "m.py::Declared.run", "m.py::NullRepo.save");
    assert_edge_confidence(
        &dag,
        "m.py::One.run",
        "m.py::Repo.save",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "m.py::One.run", "m.py::NullRepo.save");
}

/// PY3-4: a loop's `else` and a `try`'s `else` are arms of their own, and a `match` arm
/// narrows its subject and types its captures. The wildcard arm narrows nothing.
#[test]
fn python_loop_else_try_else_and_match_arms_bind_per_arm() {
    let dag = build_calls_dag(
        "python_loop_else_try_else_and_match_arms_bind_per_arm",
        &[(
            "m.py",
            concat!(
                "class A:\n",
                "    def go(self): pass\n",
                "class B:\n",
                "    def go(self): pass\n",
                "class C:\n",
                "    def go(self): pass\n",
                "def loop_else(items):\n",
                "    x = A()\n",
                "    for i in items:\n",
                "        if i: break\n",
                "    else:\n",
                "        x = B()\n",
                "    x.go()\n",
                "def try_else(f):\n",
                "    try:\n",
                "        x = f()\n",
                "    except ValueError:\n",
                "        x = B()\n",
                "    else:\n",
                "        x = C()\n",
                "    x.go()\n",
                "def matched(shape):\n",
                "    match shape:\n",
                "        case A() as a:\n",
                "            a.go()\n",
                "        case B():\n",
                "            shape.go()\n",
                "        case _:\n",
                "            shape.go()\n",
            ),
        )],
    );
    for to in ["m.py::A.go", "m.py::B.go"] {
        assert_edge_confidence(&dag, "m.py::loop_else", to, Confidence::Possible);
    }
    assert_no_edge_any_confidence(&dag, "m.py::loop_else", "m.py::C.go");
    for to in ["m.py::B.go", "m.py::C.go"] {
        assert_edge_confidence(&dag, "m.py::try_else", to, Confidence::Possible);
    }
    assert_no_edge_any_confidence(&dag, "m.py::try_else", "m.py::A.go");
    assert_eq!(
        edge_of(&dag, "m.py::matched", "m.py::A.go").map(|(_, _, lines)| lines),
        Some(vec![25])
    );
    assert_eq!(
        edge_of(&dag, "m.py::matched", "m.py::B.go").map(|(_, _, lines)| lines),
        Some(vec![27])
    );
    assert_no_edge_any_confidence(&dag, "m.py::matched", "m.py::C.go");
    // Line 16 calls the untyped parameter `f`.
    assert_eq!(
        unresolved_lines(&dag),
        [16, 29],
        "{:?}",
        dag.unresolved_internal
    );
}

/// PY3-5: a name a function binds itself (lambda and nested-function parameters, `*args`,
/// `**kwargs`, `except .. as`, `with .. as`, loop and comprehension targets) hides the
/// module global of that name; a function that binds nothing reads the global.
#[test]
fn python_local_bindings_shadow_module_globals() {
    let dag = build_calls_dag(
        "python_local_bindings_shadow_module_globals",
        &[(
            "m.py",
            concat!(
                "class Repo:\n",
                "    def save(self): pass\n",
                "repo = Repo()\n",
                "def uses_global():\n",
                "    repo.save()\n",
                "def declares_global():\n",
                "    global repo\n",
                "    repo.save()\n",
                "def lam():\n",
                "    return lambda repo: repo.save()\n",
                "def star(*repo):\n",
                "    repo.save()\n",
                "def kw(**repo):\n",
                "    repo.save()\n",
                "def exc():\n",
                "    try:\n",
                "        pass\n",
                "    except ValueError as repo:\n",
                "        repo.save()\n",
                "def nested():\n",
                "    def inner(repo):\n",
                "        repo.save()\n",
                "    return inner\n",
                "def comp(items):\n",
                "    return [repo.save() for repo in items]\n",
                "def withs(cm):\n",
                "    with cm as repo:\n",
                "        repo.save()\n",
                "def loops(items):\n",
                "    for repo in items:\n",
                "        repo.save()\n",
            ),
        )],
    );
    assert_edge(&dag, "m.py::uses_global", "m.py::Repo.save");
    assert_edge(&dag, "m.py::declares_global", "m.py::Repo.save");
    assert!(
        dag.edges
            .iter()
            .filter(|edge| edge.to == "m.py::Repo.save")
            .all(|edge| edge.from == "m.py::uses_global" || edge.from == "m.py::declares_global"),
        "{:?}",
        dag.edges
    );
    assert_eq!(
        unresolved_lines(&dag),
        // Line 27 is the untyped `cm` entered (`__enter__`; duplicate `__exit__` suppressed).
        [10, 12, 14, 19, 22, 25, 27, 28, 31],
        "{:?}",
        dag.unresolved_internal
    );
}

/// PY3-6: a callee chosen at run time (`(a if k else b)()`, `(k or a)()`, a table another
/// statement adds to) reaches each candidate possibly, never one of them certainly; a call
/// nothing names is reported once, as written.
#[test]
fn python_dynamic_callees_are_possible_and_reported_as_written() {
    let dag = build_calls_dag(
        "python_dynamic_callees_are_possible_and_reported_as_written",
        &[(
            "m.py",
            concat!(
                "def on_a(): pass\n",
                "def on_b(): pass\n",
                "HANDLERS = {\"a\": on_a}\n",
                "HANDLERS[\"b\"] = on_b\n",
                "def cond(k):\n",
                "    (on_a if k else on_b)()\n",
                "def fallback(k):\n",
                "    (k or on_a)()\n",
                "def table(k):\n",
                "    HANDLERS[k]()\n",
                "def dyn(self, name, registry):\n",
                "    getattr(self, name)()\n",
                "    registry.get(name)()\n",
            ),
        )],
    );
    for (from, to) in [
        ("m.py::cond", "m.py::on_a"),
        ("m.py::cond", "m.py::on_b"),
        ("m.py::fallback", "m.py::on_a"),
        ("m.py::table", "m.py::on_a"),
        ("m.py::table", "m.py::on_b"),
    ] {
        assert_edge_confidence(&dag, from, to, Confidence::Possible);
        assert_no_certain_edge(&dag, from, to);
    }
    assert_unresolved_call(&dag, "m.py", "getattr(self, name)()");
    assert_unresolved_call(&dag, "m.py", "registry.get(name)()");
    assert!(
        dag.unresolved_internal
            .iter()
            .all(|call| !call.expression.contains("__")),
        "{:?}",
        dag.unresolved_internal
    );
    let dyn_lines: Vec<u32> = unresolved_lines(&dag)
        .into_iter()
        .filter(|line| *line >= 12)
        .collect();
    assert_eq!(dyn_lines, [12, 13], "{:?}", dag.unresolved_internal);
    let audit = audit_calls(
        "python_dynamic_callees_are_possible_and_reported_as_written",
        &registry(),
        &[(
            "m.py",
            "def on_a(): pass\ndef f(k):\n    (k or on_a)()\n    (on_a if k else k)()\n",
        )],
    );
    assert_no_silent_calls(&audit);
}

/// PY3-7 / PY3-R2: a name a package `__init__` binds to one of its modules
/// (`from . import impl as engine`) is that module, through `from pkg import engine` and
/// through `pkg.engine`; never a dependency boundary inside the workspace package.
#[test]
fn python_package_init_module_alias_is_followed() {
    let dag = build_calls_dag(
        "python_package_init_module_alias_is_followed",
        &[
            ("pkg/__init__.py", "from . import impl as engine\n"),
            ("pkg/impl.py", "def other(): pass\n"),
            (
                "app.py",
                concat!(
                    "import pkg\n",
                    "from pkg import engine\n",
                    "def use():\n",
                    "    engine.other()\n",
                    "    pkg.engine.other()\n",
                    "    pkg.missing.other()\n",
                    "    out = pkg.missing(1)(use)\n",
                ),
            ),
        ],
    );
    assert_eq!(
        edge_of(&dag, "app.py::use", "pkg/impl.py::other")
            .map(|(_, confidence, lines)| (confidence, lines)),
        Some((Confidence::Certain, vec![4, 5]))
    );
    assert!(
        dag.edges.iter().all(|edge| !edge.to.starts_with("ext::")),
        "{:?}",
        dag.edges
    );
    // A name the package binds nowhere is unresolved, not a guess.
    assert_unresolved_call(&dag, "app.py", "pkg.missing.other()");
    // Reported as written (PY3-6), never by the alias the extractor names the path with.
    assert_unresolved_call(&dag, "app.py", "pkg.missing(1)()");
    assert!(
        dag.unresolved_internal
            .iter()
            .all(|call| !call.expression.contains("__") && !call.expression.contains("::")),
        "{:?}",
        dag.unresolved_internal
    );
}

/// PY3-8: an annotation names a library type by the module that declares it, whatever the
/// file's import calls it; typing's special forms name what they wrap, and `Any` nothing.
#[test]
fn python_annotations_name_canonical_types() {
    let dag = build_calls_dag(
        "python_annotations_name_canonical_types",
        &[(
            "m.py",
            concat!(
                "import collections.abc\n",
                "import datetime\n",
                "import datetime as dt\n",
                "import typing as t\n",
                "from datetime import datetime as DateTime\n",
                "from typing import Any, Callable, ClassVar, Final, Literal, NewType, Optional, Type\n",
                "class Repo:\n",
                "    def save(self): pass\n",
                "UserRepo = NewType(\"UserRepo\", Repo)\n",
                "LIMIT: Final = Repo()\n",
                "class Holder:\n",
                "    shared: ClassVar[Repo] = Repo()\n",
                "    anything: t.Any = None\n",
                "    def run(self):\n",
                "        self.shared.save()\n",
                "        self.anything.flush()\n",
                "def stamps(a: datetime.datetime, b: dt.datetime, c: DateTime, m: collections.abc.Mapping):\n",
                "    a.isoformat()\n",
                "    b.isoformat()\n",
                "    c.isoformat()\n",
                "    m.keys()\n",
                "def forms(a: Optional[Repo], b: \"Repo\", c: Type[Repo], d: Callable[..., Repo], e: UserRepo):\n",
                "    a.save()\n",
                "    b.save()\n",
                "    c().save()\n",
                "    d().save()\n",
                "    e.save()\n",
                "    LIMIT.save()\n",
                "def tops(f: Any, g: Literal[\"x\"], h: object):\n",
                "    f.save()\n",
                "    g.upper()\n",
                "    h.save()\n",
            ),
        )],
    );
    assert_eq!(
        edge_of(&dag, "m.py::stamps", "ext::datetime.datetime.isoformat")
            .map(|(_, _, lines)| lines),
        Some(vec![18, 19, 20])
    );
    assert_edge(&dag, "m.py::stamps", "ext::collections.abc.Mapping.keys");
    assert_eq!(
        edge_of(&dag, "m.py::forms", "m.py::Repo.save")
            .map(|(_, confidence, lines)| (confidence, lines)),
        Some((Confidence::Certain, vec![23, 24, 25, 26, 27, 28]))
    );
    assert_edge(&dag, "m.py::Holder.run", "m.py::Repo.save");
    // No alias, no special form and no top type is ever an external type.
    for wrong in [
        "ext::dt",
        "DateTime",
        "ext::datetime.isoformat",
        "ext::typing.Any",
        "Literal",
        "ext::builtins.object",
    ] {
        assert!(
            dag.edges
                .iter()
                .all(|edge| !edge.to.contains(wrong) || edge.to == "ext::typing.NewType"),
            "`{wrong}` in {:?}",
            dag.edges
        );
    }
    assert_no_edge_any_confidence(&dag, "m.py::tops", "m.py::Repo.save");
    assert_eq!(
        unresolved_lines(&dag),
        [16, 30, 32],
        "{:?}",
        dag.unresolved_internal
    );
}

/// PY3-11: an operator, a subscript, a builtin protocol call (`len`, `str`, `iter`), an
/// f-string and a `for` loop on a value of a workspace class run the special method that
/// class defines; a class without it, and a builtin operand, give no edge and no report.
#[test]
fn python_operators_call_workspace_dunders() {
    let files = [(
        "m.py",
        concat!(
            "class Vec:\n",
            "    def __add__(self, other) -> \"Vec\": return self\n",
            "    def __radd__(self, other): return self\n",
            "    def __eq__(self, other): return True\n",
            "    def __getitem__(self, i): return i\n",
            "    def __setitem__(self, i, v): pass\n",
            "    def __len__(self): return 0\n",
            "    def __iter__(self): return iter(())\n",
            "    def __str__(self): return \"\"\n",
            "    def __contains__(self, x): return True\n",
            "    def norm(self): pass\n",
            "class Plain:\n",
            "    pass\n",
            "def ops(a: Vec, b: Vec, p: Plain, n: int):\n",
            "    c = a + b\n",
            "    c.norm()\n",
            "    1 + a\n",
            "    a == b\n",
            "    a[0]\n",
            "    a[1] = 2\n",
            "    len(a)\n",
            "    for _ in a: pass\n",
            "    str(a)\n",
            "    f\"{a}\"\n",
            "    3 in a\n",
            "    p + p\n",
            "    n + n\n",
        ),
    )];
    let dag = build_calls_dag("python_operators_call_workspace_dunders", &files);
    for (method, lines) in [
        ("__add__", vec![15]),
        ("norm", vec![16]),
        ("__radd__", vec![17]),
        ("__eq__", vec![18]),
        ("__getitem__", vec![19]),
        ("__setitem__", vec![20]),
        ("__len__", vec![21]),
        ("__iter__", vec![22]),
        ("__str__", vec![23, 24]),
        ("__contains__", vec![25]),
    ] {
        assert_eq!(
            edge_of(&dag, "m.py::ops", &format!("m.py::Vec.{method}"))
                .map(|(_, confidence, at)| (confidence, at)),
            Some((Confidence::Certain, lines)),
            "{method}"
        );
    }
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
    assert!(
        dag.edges.iter().all(|edge| !edge.to.starts_with("ext::")),
        "{:?}",
        dag.edges
    );
    let audit = audit_calls(
        "python_operators_call_workspace_dunders",
        &registry(),
        &files,
    );
    assert_no_silent_calls(&audit);
}

/// A pytest test or fixture names the fixtures it requests as parameters: a `function_ref`
/// to the fixture of its own file, else of the nearest `conftest.py` above it, and the
/// parameter holds what the fixture returns or yields. A plain function's parameters, a
/// fixture pytest or a plugin provides and a parameter with a default request nothing.
#[test]
fn python_pytest_fixtures_are_referenced_and_type_their_parameter() {
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "python_pytest_fixtures_are_referenced_and_type_their_parameter",
        &registry(),
        &[
            (
                "conftest.py",
                concat!(
                    "import pytest\n",
                    "class Db:\n",
                    "    def query(self): pass\n",
                    "@pytest.fixture\n",
                    "def db():\n",
                    "    yield Db()\n",
                    "@pytest.fixture\n",
                    "def client():\n",
                    "    return Db()\n",
                ),
            ),
            (
                "tests/conftest.py",
                concat!(
                    "import pytest\n",
                    "class Client:\n",
                    "    def get(self): pass\n",
                    "@pytest.fixture\n",
                    "def client(db, client):\n",
                    "    return Client()\n",
                ),
            ),
            (
                "tests/test_app.py",
                concat!(
                    "import pytest\n",
                    "class Local:\n",
                    "    def run(self): pass\n",
                    "@pytest.fixture\n",
                    "def local() -> Local:\n",
                    "    return Local()\n",
                    "def test_all(local, client, db, tmp_path):\n",
                    "    local.run()\n",
                    "    client.get()\n",
                    "    db.query()\n",
                    "    tmp_path.mkdir()\n",
                    "def helper(local, db=None):\n",
                    "    local.run()\n",
                    "def test_default(db=None):\n",
                    "    db.query()\n",
                ),
            ),
        ],
    );
    let test = "tests/test_app.py::test_all";
    for fixture in [
        "tests/test_app.py::local",
        "tests/conftest.py::client",
        "conftest.py::db",
    ] {
        assert_eq!(
            edge_of(&dag, test, fixture),
            Some((DispatchKind::FunctionRef, Confidence::Certain, vec![7])),
            "{fixture}"
        );
    }
    assert_edge(&dag, test, "tests/test_app.py::Local.run");
    assert_edge(&dag, test, "tests/conftest.py::Client.get");
    assert_edge(&dag, test, "conftest.py::Db.query");
    // The nearest `client` wins, and it overrides (requests) the one further out.
    assert_eq!(edge_of(&dag, test, "conftest.py::client"), None);
    assert_eq!(
        edge_of(&dag, "tests/conftest.py::client", "conftest.py::client")
            .map(|(dispatch, _, _)| dispatch),
        Some(DispatchKind::FunctionRef)
    );
    assert_edge(&dag, "tests/conftest.py::client", "conftest.py::db");
    for from in [
        "tests/test_app.py::helper",
        "tests/test_app.py::test_default",
    ] {
        assert!(
            dag.edges.iter().all(|edge| edge.from != from),
            "{:?}",
            dag.edges
        );
    }
    let mut unresolved: Vec<(u32, &str)> = dag
        .unresolved_internal
        .iter()
        .map(|call| (call.line, call.expression.as_str()))
        .collect();
    unresolved.sort_unstable();
    assert_eq!(
        unresolved,
        [
            (11, "tmp_path.mkdir()"),
            (13, "local.run()"),
            (15, "db.query()")
        ]
    );
}

/// A decorator is handed the function it decorates: a `function_ref` from the scope that
/// runs the `def` (handlers a framework registers are reachable from the initializer),
/// `functools.singledispatch` implementations included. Marker decorators and plain
/// functions are not referenced.
#[test]
fn python_decorated_functions_are_referenced_where_they_are_defined() {
    let dag = build_calls_dag(
        "python_decorated_functions_are_referenced_where_they_are_defined",
        &[(
            "m.py",
            concat!(
                "import functools\n",
                "from flask import Flask\n",
                "app = Flask(__name__)\n",
                "@app.route(\"/\")\n",
                "def index(): pass\n",
                "def plain(): pass\n",
                "@functools.singledispatch\n",
                "def show(x): pass\n",
                "@show.register\n",
                "def show_int(x: int): pass\n",
                "@show.register(str)\n",
                "def show_str(x): pass\n",
                "class Views:\n",
                "    @app.route(\"/v\")\n",
                "    def view(self): pass\n",
                "    @property\n",
                "    def name(self): pass\n",
                "    @staticmethod\n",
                "    def make(): pass\n",
                "def call_show():\n",
                "    show(1)\n",
            ),
        )],
    );
    let init = "m.py::module-init";
    for (to, line) in [
        ("m.py::index", 4),
        ("m.py::show_int", 9),
        ("m.py::show_str", 11),
        ("m.py::Views.view", 14),
    ] {
        assert_eq!(
            edge_of(&dag, init, to),
            Some((DispatchKind::FunctionRef, Confidence::Certain, vec![line])),
            "{to}"
        );
    }
    for to in [
        "m.py::plain",
        "m.py::show",
        "m.py::Views.name",
        "m.py::Views.make",
    ] {
        assert_no_edge_any_confidence(&dag, init, to);
    }
    // `show.register` is the library's method of the object `singledispatch` made.
    assert_eq!(
        edge_of(&dag, init, "ext::functools.singledispatch.register").map(|(_, _, lines)| lines),
        Some(vec![9, 11])
    );
    assert_edge_confidence(
        &dag,
        "m.py::call_show",
        "m.py::show_int",
        Confidence::Certain,
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// PY3-11 / PY-4: an alias of a parametrized class is that class, a library class reached
/// through a module alias keeps its canonical id, an unannotated function returns the class
/// every `return` constructs, and a name nothing imports never binds a workspace class.
#[test]
fn python_generic_alias_library_instance_and_constructed_return() {
    let dag = build_calls_dag(
        "python_generic_alias_library_instance_and_constructed_return",
        &[
            ("widgets.py", "class Button:\n    def pack(self): pass\n"),
            (
                "m.py",
                concat!(
                    "import tkinter as tk\n",
                    "from typing import Generic, TypeVar\n",
                    "T = TypeVar(\"T\")\n",
                    "class Box(Generic[T]):\n",
                    "    def get(self): pass\n",
                    "IntBox = Box[int]\n",
                    "def make():\n",
                    "    return Box()\n",
                    "def either(k):\n",
                    "    if k:\n",
                    "        return Box()\n",
                    "    return k\n",
                    "def use():\n",
                    "    IntBox().get()\n",
                    "    made = make()\n",
                    "    made.get()\n",
                    "    b = tk.Button()\n",
                    "    b.pack()\n",
                    "    Button().pack()\n",
                    "    either(1).get()\n",
                ),
            ),
        ],
    );
    assert_eq!(
        edge_of(&dag, "m.py::use", "m.py::Box.get")
            .map(|(_, confidence, lines)| (confidence, lines)),
        Some((Confidence::Certain, vec![14, 16]))
    );
    assert_eq!(
        edge_of(&dag, "m.py::use", "ext::tkinter.Button.pack").map(|(_, _, lines)| lines),
        Some(vec![18])
    );
    assert_no_edge_any_confidence(&dag, "m.py::use", "widgets.py::Button.pack");
    assert_unresolved_call(&dag, "m.py", "Button().pack()");
    assert_unresolved_call(&dag, "m.py", "either(1).get()");
}

/// PY3-11: a module-level `def` that rebinds an imported name supersedes the import for the
/// functions of the module; an import the module uses before the `def` stays bound there.
#[test]
fn python_import_superseded_by_a_later_def() {
    let dag = build_calls_dag(
        "python_import_superseded_by_a_later_def",
        &[
            ("lib.py", "def tool(): pass\ndef kept(): pass\n"),
            (
                "m.py",
                concat!(
                    "from lib import tool\n",
                    "def tool(): pass\n",
                    "def use():\n",
                    "    tool()\n",
                ),
            ),
            (
                "n.py",
                concat!(
                    "from lib import kept\n",
                    "FIRST = kept()\n",
                    "def kept(): pass\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(&dag, "m.py::use", "m.py::tool", Confidence::Certain);
    assert_eq!(edge_of(&dag, "m.py::use", "lib.py::tool"), None);
    assert_edge(&dag, "n.py::module-init", "lib.py::kept");
}

/// PY4-R1: a name bound in different branches of a module-level `if` / `try` has
/// alternatives, whatever the condition or the `try` body holds: a call there (which makes
/// the module initializer span the statement) never lets the fallback `def` replace the
/// conditional import.
#[test]
fn python_conditional_import_and_fallback_def_stay_alternatives() {
    let dag = build_calls_dag(
        "python_conditional_import_and_fallback_def_stay_alternatives",
        &[
            (
                "pkg/win.py",
                "def stream(): pass\ndef fast(): pass\ndef plain(): pass\n",
            ),
            (
                "pkg/m.py",
                r#"import sys
if sys.platform.startswith("win"):
    from .win import stream
else:
    def stream():
        return None
try:
    sys.getdefaultencoding()
    from .win import fast
except ImportError:
    def fast():
        return None
if sys.platform == "w":
    from .win import plain
else:
    def plain():
        return None
def use():
    stream()
    fast()
    plain()
"#,
            ),
            (
                "pkg/other.py",
                "from .m import stream\nfrom .two import esc, late\ndef go():\n    stream()\n    esc()\n    late()\n",
            ),
            ("pkg/a.py", "def esc(): pass\ndef late(): pass\n"),
            ("pkg/b.py", "def esc(): pass\ndef late(): pass\n"),
            (
                "pkg/two.py",
                "try:
    from .a import esc
except ImportError:
    from .b import esc
from .a import late
from .b import late
def use():
    esc()
    late()
",
            ),
        ],
    );
    let alternative = PossibleReason::AlternativeDefinition;
    for name in ["stream", "fast", "plain"] {
        assert_possible_edge(
            &dag,
            "pkg/m.py::use",
            &format!("pkg/m.py::{name}"),
            alternative,
        );
        assert_possible_edge(
            &dag,
            "pkg/m.py::use",
            &format!("pkg/win.py::{name}"),
            alternative,
        );
        assert_no_certain_edge(&dag, "pkg/m.py::use", &format!("pkg/m.py::{name}"));
    }
    // An importer of the conditionally bound name gets either definition too.
    assert_possible_edge(&dag, "pkg/other.py::go", "pkg/m.py::stream", alternative);
    assert_possible_edge(&dag, "pkg/other.py::go", "pkg/win.py::stream", alternative);
    // Two imports of one name in the arms of a `try` are alternatives, in the module and
    // for its importers; a straight-line re-import replaces the earlier one.
    for from in ["pkg/two.py::use", "pkg/other.py::go"] {
        assert_possible_edge(&dag, from, "pkg/a.py::esc", alternative);
        assert_possible_edge(&dag, from, "pkg/b.py::esc", alternative);
        assert_edge_confidence(&dag, from, "pkg/b.py::late", Confidence::Certain);
        assert_no_edge_any_confidence(&dag, from, "pkg/a.py::late");
    }
}

/// PY4-1: iterating a value calls its `__iter__`, then `__next__` on what that returned:
/// the iterable's own `__next__` only when `__iter__` returns `self`, another class's when
/// it returns that class, none when it is a generator or returns a builtin iterator. The
/// same holds for `async for`, `in` (after `__contains__`), unpacking, `*x`, `yield from`
/// and comprehensions; `with x as c` binds what `__enter__` returns.
#[test]
fn python_iteration_calls_next_on_what_iter_returns() {
    let dag = build_calls_dag(
        "python_iteration_calls_next_on_what_iter_returns",
        &[(
            "m.py",
            "import typing as t
class Bar:
    def __iter__(self) -> t.Iterator[int]:
        return self.generator()
    def __next__(self) -> int:
        return next(iter(self))
    def generator(self):
        yield 1
class GenIter:
    def __iter__(self):
        yield 1
    def __next__(self):
        return 1
class Cursor:
    def __next__(self):
        return 1
class Table:
    def __iter__(self) -> Cursor:
        return Cursor()
    def __next__(self):
        return 1
class Base:
    def __iter__(self):
        return self
class Sub(Base):
    def __next__(self):
        return 1
class ACursor:
    async def __anext__(self):
        return 1
class AStream:
    def __aiter__(self) -> ACursor:
        return ACursor()
    async def __anext__(self):
        return 2
class Has:
    def __contains__(self, k):
        return True
    def __iter__(self):
        return self
    def __next__(self):
        return 1
class Res:
    def __enter__(self) -> Cursor:
        return Cursor()
    def __exit__(self, *a):
        return None
    def __next__(self):
        return 1
def loops(b: Bar, g: GenIter, t: Table, s: Sub):
    for x in b:
        pass
    for y in g:
        pass
    for z in t:
        pass
    for w in s:
        pass
    next(b)
    return [v for v in t]
async def aloop(a: AStream):
    async for x in a:
        pass
def contains(h: Has, t: Table):
    1 in h
    1 in t
def unpack(t: Table, s: Sub):
    a, b = t
    print(*s)
def gen(t: Table):
    yield from t
def ctx(r: Res):
    with r as c:
        next(c)
",
        )],
    );
    let lines = |from: &str, to: &str| edge_of(&dag, from, to).map(|(_, _, lines)| lines);
    assert_eq!(lines("m.py::loops", "m.py::Bar.__iter__"), Some(vec![51]));
    assert_eq!(lines("m.py::loops", "m.py::Bar.__next__"), Some(vec![59]));
    assert_eq!(
        lines("m.py::loops", "m.py::GenIter.__iter__"),
        Some(vec![53])
    );
    assert_no_edge_any_confidence(&dag, "m.py::loops", "m.py::GenIter.__next__");
    assert_eq!(
        lines("m.py::loops", "m.py::Table.__iter__"),
        Some(vec![55, 60])
    );
    assert_eq!(
        lines("m.py::loops", "m.py::Cursor.__next__"),
        Some(vec![55, 60])
    );
    assert_no_edge_any_confidence(&dag, "m.py::loops", "m.py::Table.__next__");
    assert_eq!(lines("m.py::loops", "m.py::Base.__iter__"), Some(vec![57]));
    assert_eq!(lines("m.py::loops", "m.py::Sub.__next__"), Some(vec![57]));
    assert_edge(&dag, "m.py::aloop", "m.py::AStream.__aiter__");
    assert_edge(&dag, "m.py::aloop", "m.py::ACursor.__anext__");
    assert_no_edge_any_confidence(&dag, "m.py::aloop", "m.py::AStream.__anext__");
    assert_eq!(
        lines("m.py::contains", "m.py::Has.__contains__"),
        Some(vec![65])
    );
    assert_no_edge_any_confidence(&dag, "m.py::contains", "m.py::Has.__iter__");
    assert_no_edge_any_confidence(&dag, "m.py::contains", "m.py::Has.__next__");
    assert_eq!(
        lines("m.py::contains", "m.py::Table.__iter__"),
        Some(vec![66])
    );
    assert_eq!(
        lines("m.py::contains", "m.py::Cursor.__next__"),
        Some(vec![66])
    );
    assert_eq!(
        lines("m.py::unpack", "m.py::Table.__iter__"),
        Some(vec![68])
    );
    assert_eq!(
        lines("m.py::unpack", "m.py::Cursor.__next__"),
        Some(vec![68])
    );
    assert_eq!(lines("m.py::unpack", "m.py::Base.__iter__"), Some(vec![69]));
    assert_eq!(lines("m.py::unpack", "m.py::Sub.__next__"), Some(vec![69]));
    assert_edge(&dag, "m.py::gen", "m.py::Table.__iter__");
    assert_edge(&dag, "m.py::gen", "m.py::Cursor.__next__");
    assert_edge(&dag, "m.py::ctx", "m.py::Res.__enter__");
    assert_eq!(lines("m.py::ctx", "m.py::Cursor.__next__"), Some(vec![74]));
    assert_no_edge_any_confidence(&dag, "m.py::ctx", "m.py::Res.__next__");
    assert_no_silent_calls(&audit_calls(
        "python_iteration_calls_next_on_what_iter_returns_audit",
        &registry(),
        &[(
            "m.py",
            "class A:\n    def __iter__(self):\n        return self\ndef f(a: A, xs: list):\n    for x in a:\n        pass\n    for y in xs:\n        pass\n",
        )],
    ));
}

/// PY4-3: a type alias of an external class (`X = Y`, `Annotated[Y, ...]`, `Y | None`)
/// keeps its type when another module imports it.
#[test]
fn python_imported_alias_of_external_class_keeps_its_type() {
    let dag = build_calls_dag(
        "python_imported_alias_of_external_class_keeps_its_type",
        &[
            ("app/__init__.py", ""),
            ("app/models.py", "class Repo:\n    def save(self): pass\n"),
            (
                "app/deps.py",
                concat!(
                    "from typing import Annotated\n",
                    "from fastapi import Depends\n",
                    "from sqlmodel import Session\n",
                    "from app.models import Repo\n",
                    "def get_db():\n",
                    "    pass\n",
                    "SessionDep = Annotated[Session, Depends(get_db)]\n",
                    "RepoDep = Annotated[Repo, Depends(get_db)]\n",
                    "PlainSess = Session\n",
                    "OptSess = Session | None\n",
                ),
            ),
            (
                "app/routes.py",
                concat!(
                    "from app.deps import SessionDep, RepoDep, PlainSess, OptSess\n",
                    "def route(session: SessionDep, repo: RepoDep):\n",
                    "    session.add(1)\n",
                    "    repo.save()\n",
                    "def route2(a: PlainSess, b: OptSess):\n",
                    "    a.add(1)\n",
                    "    if b:\n",
                    "        b.flush()\n",
                ),
            ),
        ],
    );
    assert_external_edge(&dag, "app/routes.py::route", "ext::sqlmodel.Session.add");
    assert_edge(&dag, "app/routes.py::route", "app/models.py::Repo.save");
    assert_external_edge(&dag, "app/routes.py::route2", "ext::sqlmodel.Session.add");
    assert_external_edge(&dag, "app/routes.py::route2", "ext::sqlmodel.Session.flush");
    assert!(
        !dag.unresolved_internal
            .iter()
            .any(|call| call.file.ends_with("routes.py")),
        "no unresolved call in routes.py: {:?}",
        dag.unresolved_internal
    );
}

/// PY4-2: inline subscripted generic constructors, chained generic method calls, generic loops,
/// module-qualified generic aliases, and generic context manager aliases resolve to the
/// parameterized element or target class.
#[test]
fn python_inline_generic_constructors_and_qualified_aliases() {
    let dag = build_calls_dag(
        "python_inline_generic_constructors_and_qualified_aliases",
        &[
            (
                "generics.py",
                concat!(
                    "from typing import Generic, TypeVar\n",
                    "T = TypeVar('T')\n",
                    "class Box(Generic[T]):\n",
                    "    def get(self) -> T: pass\n",
                ),
            ),
            (
                "m.py",
                concat!(
                    "from collections import OrderedDict, defaultdict\n",
                    "from contextlib import AbstractContextManager\n",
                    "from typing import Generic, TypeVar\n",
                    "import generics\n",
                    "T = TypeVar('T')\n",
                    "class Foo:\n",
                    "    def m(self): pass\n",
                    "class Context(Generic[T], AbstractContextManager):\n",
                    "    def __init__(self, initial): pass\n",
                    "    def __enter__(self): return self\n",
                    "    def __exit__(self, *args): pass\n",
                    "    def ping(self): pass\n",
                    "QualBox = generics.Box[Foo]\n",
                    "NumDictContext = Context[dict[int, int]]\n",
                    "def use():\n",
                    "    list[Foo]()[0].m()\n",
                    "    dict[str, Foo]()['a'].m()\n",
                    "    defaultdict[str, Foo](Foo)['a'].m()\n",
                    "    OrderedDict[str, Foo]()['a'].m()\n",
                    "    generics.Box[Foo]().get().m()\n",
                    "    for x in list[Foo]():\n",
                    "        x.m()\n",
                    "    QualBox().get().m()\n",
                    "    with NumDictContext({}) as ctx:\n",
                    "        ctx.ping()\n",
                ),
            ),
        ],
    );
    assert_eq!(
        edge_of(&dag, "m.py::use", "m.py::Foo.m"),
        Some((
            DispatchKind::Direct,
            Confidence::Certain,
            vec![16, 17, 18, 19, 20, 22, 23]
        ))
    );
    assert_edge(&dag, "m.py::use", "generics.py::Box.get");
    assert_edge(&dag, "m.py::use", "m.py::Context.__init__");
    assert_edge(&dag, "m.py::use", "m.py::Context.__enter__");
    assert_edge(&dag, "m.py::use", "m.py::Context.__exit__");
    assert_edge(&dag, "m.py::use", "m.py::Context.ping");
    assert!(
        !dag.external_boundaries
            .iter()
            .any(|boundary| boundary.id.contains("__call__"))
    );
    assert!(
        !dag.unresolved_internal
            .iter()
            .any(|call| call.file.ends_with("m.py")),
        "no unresolved call in m.py: {:?}",
        dag.unresolved_internal
    );
}

/// PY4-3 (local): inline `Depends(fn)` / `Security(fn)` in defaults and `Annotated` metadata
/// emit `FunctionRef` edges from the route function itself.
#[test]
fn python_param_depends_and_security_emit_route_refs() {
    let dag = build_calls_dag(
        "python_param_depends_and_security_emit_route_refs",
        &[
            (
                "deps.py",
                concat!(
                    "def get_db(): pass\n",
                    "def get_user(): pass\n",
                    "class Checker:\n",
                    "    def __init__(self): pass\n",
                ),
            ),
            (
                "routes.py",
                concat!(
                    "from typing import Annotated\n",
                    "from fastapi import Depends, Security\n",
                    "from deps import Checker, get_db, get_user\n",
                    "def route(db=Depends(get_db), user: Annotated[str, Security(get_user)] = '', chk=Depends(Checker)):\n",
                    "    pass\n",
                ),
            ),
        ],
    );
    assert_eq!(
        edge_of(&dag, "routes.py::route", "deps.py::get_db").map(|(dispatch, _, _)| dispatch),
        Some(DispatchKind::FunctionRef)
    );
    assert_eq!(
        edge_of(&dag, "routes.py::route", "deps.py::get_user").map(|(dispatch, _, _)| dispatch),
        Some(DispatchKind::FunctionRef)
    );
    assert_eq!(
        edge_of(&dag, "routes.py::route", "deps.py::Checker.__init__")
            .map(|(dispatch, _, _)| dispatch),
        Some(DispatchKind::FunctionRef)
    );
}

/// PY4-5: unannotated `@classmethod` returning `cls()` (or `obj = cls(); return obj`) and
/// instance methods returning `self.__class__()` / `type(self)()` infer `Self`.
#[test]
fn python_inferred_self_from_classmethod_and_self_class() {
    let dag = build_calls_dag(
        "python_inferred_self_from_classmethod_and_self_class",
        &[(
            "m.py",
            concat!(
                "class Base:\n",
                "    @classmethod\n",
                "    def create(cls, flag=True):\n",
                "        if not flag:\n",
                "            return None\n",
                "        obj = cls()\n",
                "        return obj\n",
                "    def clone_cls(self, flag=True):\n",
                "        if not flag:\n",
                "            return None\n",
                "        return self.__class__()\n",
                "    def clone_type(self):\n",
                "        return type(self)()\n",
                "class Sub(Base):\n",
                "    def sub_only(self): pass\n",
                "def use():\n",
                "    Sub.create().sub_only()\n",
                "    s = Sub()\n",
                "    s.clone_cls().sub_only()\n",
                "    s.clone_type().sub_only()\n",
            ),
        )],
    );
    assert_eq!(
        edge_of(&dag, "m.py::use", "m.py::Sub.sub_only"),
        Some((DispatchKind::Direct, Confidence::Certain, vec![17, 19, 20]))
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "unexpected unresolved calls: {:?}",
        dag.unresolved_internal
    );
}

/// PY4-6 (local): same-file dispatch table `.get`/`.pop`/`.setdefault` and `functools.partial`
/// unwrapping resolve target callables and constructed class instances.
#[test]
fn python_same_file_table_get_and_functools_partial() {
    let dag = build_calls_dag(
        "python_same_file_table_get_and_functools_partial",
        &[(
            "m.py",
            concat!(
                "import functools\n",
                "def fn_a(): pass\n",
                "def fn_b(): pass\n",
                "def fallback(): pass\n",
                "class Serializer:\n",
                "    def __init__(self, mode): pass\n",
                "    def save(self): pass\n",
                "TABLE = {'a': fn_a, 'b': fn_b}\n",
                "def use_table(name):\n",
                "    op = TABLE.get(name)\n",
                "    op()\n",
                "    TABLE.pop(name, fallback)()\n",
                "def use_partial():\n",
                "    functools.partial(fn_a)()\n",
                "    p = functools.partial(fn_b)\n",
                "    p()\n",
                "    functools.partial(Serializer, 'json')().save()\n",
            ),
        )],
    );
    assert_edge_confidence(&dag, "m.py::use_table", "m.py::fn_a", Confidence::Possible);
    assert_edge_confidence(&dag, "m.py::use_table", "m.py::fn_b", Confidence::Possible);
    assert_edge_confidence(
        &dag,
        "m.py::use_table",
        "m.py::fallback",
        Confidence::Possible,
    );
    assert_edge(&dag, "m.py::use_partial", "m.py::fn_a");
    assert_edge(&dag, "m.py::use_partial", "m.py::fn_b");
    assert_edge(&dag, "m.py::use_partial", "m.py::Serializer.__init__");
    assert_edge(&dag, "m.py::use_partial", "m.py::Serializer.save");
    assert!(
        dag.unresolved_internal.is_empty(),
        "unexpected unresolved calls: {:?}",
        dag.unresolved_internal
    );
}

/// PY4-7 (local): stdlib function aliases (`from gettext import gettext as _`) are not
/// rewritten to submodules, `**kw: Unpack[TD]` types `kw["field"]`, and `@property -> type[T]`
/// constructs the bound class.
#[test]
fn python_gettext_alias_unpack_typed_dict_and_type_property() {
    let dag = build_calls_dag(
        "python_gettext_alias_unpack_typed_dict_and_type_property",
        &[
            (
                "types_mod.py",
                concat!(
                    "from typing import TypedDict\n",
                    "class Target:\n",
                    "    def run(self): pass\n",
                    "class Opts(TypedDict):\n",
                    "    target: Target\n",
                ),
            ),
            (
                "m.py",
                concat!(
                    "from collections.abc import Mapping\n",
                    "from gettext import gettext as _\n",
                    "from typing import Generic, TypeVar, Unpack\n",
                    "from types_mod import Opts\n",
                    "_MappingT = TypeVar('_MappingT', bound=Mapping)\n",
                    "class Item:\n",
                    "    def __init__(self): pass\n",
                    "_ItemT = TypeVar('_ItemT', bound=Item)\n",
                    "class Holder(Generic[_MappingT]):\n",
                    "    @property\n",
                    "    def mapping_cls(self) -> type[_MappingT]:\n",
                    "        return dict\n",
                    "    @property\n",
                    "    def item_cls(self) -> type[_ItemT]:\n",
                    "        return Item\n",
                    "    def build(self, cls: type[_ItemT]):\n",
                    "        self.mapping_cls()\n",
                    "        self.item_cls()\n",
                    "        cls()\n",
                    "def run(**kw: Unpack[Opts]):\n",
                    "    _('hello')\n",
                    "    kw['target'].run()\n",
                    "def dummy():\n",
                    "    return _.something\n",
                ),
            ),
        ],
    );
    assert_external_edge(&dag, "m.py::run", "ext::gettext.gettext");
    assert!(
        !dag.external_boundaries
            .iter()
            .any(|boundary| boundary.id == "ext::gettext.gettext._"),
        "must not emit ext::gettext.gettext._: {:?}",
        dag.external_boundaries
    );
    assert_edge(&dag, "m.py::run", "types_mod.py::Target.run");
    assert_external_edge(&dag, "m.py::Holder.build", "ext::collections.abc.Mapping");
    assert!(
        !dag.external_boundaries
            .iter()
            .any(|boundary| boundary.id == "ext::collections.abc.Mapping.__call__"),
        "must not emit Mapping.__call__: {:?}",
        dag.external_boundaries
    );
    assert_eq!(
        edge_of(&dag, "m.py::Holder.build", "m.py::Item.__init__"),
        Some((DispatchKind::Direct, Confidence::Certain, vec![18, 19]))
    );
}

/// PY4-8 & PY4-9 (local): `@overload` stubs omit decorator/ref calls, `@functools.lru_cache` /
/// `wraps` run normally, class values emit `FunctionRef` outside `in_type_use`, and runtime
/// `else: def s(): pass` is preserved while `if TYPE_CHECKING:` stubs are skipped.
#[test]
fn python_overload_functools_class_value_refs_and_runtime_else_stub() {
    let dag = build_calls_dag(
        "python_overload_functools_class_value_refs_and_runtime_else_stub",
        &[(
            "m.py",
            concat!(
                "import functools\n",
                "from typing import TYPE_CHECKING, Callable, NewType, TypeVar, cast, overload\n",
                "class Handler:\n",
                "    def __init__(self): pass\n",
                "class NotRef:\n",
                "    def __init__(self): pass\n",
                "class MyErr(Exception):\n",
                "    def __init__(self): pass\n",
                "def deco(fn): return fn\n",
                "def work(): pass\n",
                "def register(*a, **kw): pass\n",
                "@deco\n",
                "@overload\n",
                "def api(x: int) -> int: ...\n",
                "def api(x):\n",
                "    return x\n",
                "@functools.lru_cache\n",
                "def cached(): pass\n",
                "@functools.wraps(work)\n",
                "def wrapped(): pass\n",
                "T = TypeVar('T', bound=NotRef)\n",
                "Id = NewType('Id', NotRef)\n",
                "Alias = Callable[[NotRef], int]\n",
                "def use(x, cb=work):\n",
                "    register(Handler)\n",
                "    register(cls=Handler)\n",
                "    xs = [Handler]\n",
                "    mp = {'h': Handler}\n",
                "    tp = (Handler,)\n",
                "    isinstance(x, NotRef)\n",
                "    issubclass(Handler, NotRef)\n",
                "    cast(NotRef, work)\n",
                "    try:\n",
                "        pass\n",
                "    except (MyErr,):\n",
                "        pass\n",
                "    return xs, mp, tp\n",
                "if x := True:\n",
                "    def runtime_choice():\n",
                "        work()\n",
                "else:\n",
                "    def runtime_choice():\n",
                "        pass\n",
                "if TYPE_CHECKING:\n",
                "    def tc_only(x: int) -> int: ...\n",
                "def tc_only(x):\n",
                "    return x\n",
            ),
        )],
    );
    let init = "m.py::module-init";
    assert_no_edge_any_confidence(&dag, init, "m.py::api");
    assert_edge(&dag, init, "m.py::cached");
    assert_edge(&dag, init, "m.py::wrapped");
    assert_eq!(
        edge_of(&dag, init, "m.py::work"),
        Some((DispatchKind::FunctionRef, Confidence::Certain, vec![19, 24]))
    );
    assert_eq!(
        edge_of(&dag, "m.py::use", "m.py::Handler.__init__"),
        Some((
            DispatchKind::FunctionRef,
            Confidence::Certain,
            vec![25, 26, 27, 28, 29]
        ))
    );
    assert_eq!(
        edge_of(&dag, "m.py::use", "m.py::work"),
        Some((DispatchKind::FunctionRef, Confidence::Certain, vec![32]))
    );
    assert_no_edge_any_confidence(&dag, init, "m.py::NotRef.__init__");
    assert_no_edge_any_confidence(&dag, "m.py::use", "m.py::NotRef.__init__");
    assert_no_edge_any_confidence(&dag, "m.py::use", "m.py::MyErr.__init__");
    let runtime_count = dag
        .nodes
        .iter()
        .filter(|node| node.file == "m.py" && node.name == "runtime_choice")
        .count();
    assert_eq!(runtime_count, 2, "both runtime_choice defs kept");
    let tc_count = dag
        .nodes
        .iter()
        .filter(|node| node.file == "m.py" && node.name == "tc_only")
        .count();
    assert_eq!(tc_count, 1, "TYPE_CHECKING stub skipped");
}

/// PY4-4 (crate-local): `@pytest.mark.parametrize` suppresses fixture refs for non-indirect
/// parameters while preserving `indirect=True` / `indirect=["db"]`, module/class `pytestmark`,
/// and no automatic per-test edges for `autouse=True` fixtures.
#[test]
fn python_pytest_parametrize_indirect_and_autouse_policy() {
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "python_pytest_parametrize_indirect_and_autouse_policy",
        &registry(),
        &[
            (
                "conftest.py",
                concat!(
                    "import pytest\n",
                    "class Db:\n",
                    "    def query(self): pass\n",
                    "@pytest.fixture\n",
                    "def db():\n",
                    "    return Db()\n",
                    "@pytest.fixture(autouse=True)\n",
                    "def auto_setup():\n",
                    "    return Db()\n",
                ),
            ),
            (
                "tests/test_param.py",
                concat!(
                    "import pytest\n",
                    "pytestmark = pytest.mark.parametrize('mod_param', [1])\n",
                    "@pytest.mark.parametrize('cls_param', ['a'])\n",
                    "class TestSuite:\n",
                    "    @pytest.mark.parametrize('val, db', [(1, 'x')], indirect=['db'])\n",
                    "    @pytest.mark.parametrize('stacked', [True])\n",
                    "    def test_one(self, db, val, stacked, mod_param, cls_param):\n",
                    "        db.query()\n",
                    "def test_unrequested():\n",
                    "    pass\n",
                ),
            ),
        ],
    );
    let test_one = "tests/test_param.py::TestSuite.test_one";
    assert_edge(&dag, test_one, "conftest.py::db");
    assert_edge(&dag, test_one, "conftest.py::Db.query");
    assert!(
        dag.unresolved_internal.is_empty(),
        "parametrized args must not leak unresolved fixture calls: {:?}",
        dag.unresolved_internal
    );
    assert_no_edge_any_confidence(
        &dag,
        "tests/test_param.py::test_unrequested",
        "conftest.py::auto_setup",
    );
}
