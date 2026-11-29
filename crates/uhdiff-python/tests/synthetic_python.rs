//! Synthetic python end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]
#![expect(clippy::too_many_lines, reason = "synthetic multi-file fixtures")]

use uhdiff_hir::language::Registry;
use uhdiff_python::PythonAdapter;
use uhdiff_report::Dag;
use uhdiff_test_harness::{assert_edge, assert_no_certain_edge};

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
    assert_no_certain_edge(&dag, "run_plugin_call", "ext::contextlib.run_test");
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
    assert_no_certain_edge(
        &dag,
        "src/cli/utils.py::_LazyFile.__init__",
        "ext::typing.close",
    );
    assert_no_certain_edge(
        &dag,
        "src/cli/core.py::Group.to_info_dict",
        "ext::typing.scope",
    );
    assert_no_certain_edge(
        &dag,
        "src/cli/core.py::Option.get_default",
        "src/cli/core.py::Option.flag_activation_value",
    );
    assert_no_certain_edge(
        &dag,
        "src/cli/core.py::Parameter.get_default",
        "ext::abc.ABC.default",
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
    assert_edge(&dag, "_read_file_bytes", "ext::web_fw.datastructures.read");
    assert_edge(&dag, "_read_file_bytes", "ext::web_fw.datastructures.seek");
    assert_edge(&dag, "_validation_failed", "ext::api_fw.exceptions.errors");
    assert_edge(
        &dag,
        "_sse_producer_cm",
        "ext::async_lib.create_task_group.start_soon",
    );
    assert_no_certain_edge(&dag, "main", "ext::web_fw.datastructures.read");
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
    assert_edge(&dag, "views.py::add", "scaffold.py::Scaffold.post");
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
    assert_no_certain_edge(
        &dag,
        "config.py::Config.from_prefixed_env",
        "ext::os.startswith",
    );
    assert_no_certain_edge(&dag, "cli.py::shell_command", "ext::http_lib.test.read");
    assert_no_certain_edge(
        &dag,
        "ctx.py::copy_current_request_context.wrapper",
        "ext::typing_extensions.ensure_sync",
    );
    assert_no_certain_edge(
        &dag,
        "tag.py::TaggedJSONSerializer._untag_scan",
        "ext::typing.items",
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
    assert_no_certain_edge(&dag, "main", "ext::typing.read");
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
    assert_edge(&dag, "create_ssl_context", "ext::ssl.load_cert_chain");
    assert_no_certain_edge(&dag, "create_ssl_context", "ext::ssl.load_cert_chain");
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
    assert_edge(&dag, "Headers.__getitem__", "Headers.encoding#6");
    assert_no_certain_edge(&dag, "Headers.__getitem__", "Headers.encoding#10");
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
    assert_edge(&dag, "models/json.py::isoformat", "ext::datetime.isoformat");
    assert_no_certain_edge(
        &dag,
        "models/datetime_parse.py::parse_date",
        "ext::datetime.date.decode",
    );
    assert_no_certain_edge(
        &dag,
        "models/decorator.py::ValidatedFunction.__init__",
        "models/typing.py::get_all_type_hints",
    );
    assert_no_certain_edge(
        &dag,
        "models/validators.py::anystr_lower",
        "ext::typing.lower",
    );
    assert_no_certain_edge(
        &dag,
        "models/class_validators.py::make_generic_validator",
        "models/class_validators.py::validator",
    );
    assert_no_certain_edge(
        &dag,
        "models/networks.py::MultiHostDsn._build_url",
        "ext::typing.split",
    );
    assert_no_certain_edge(
        &dag,
        "models/validators.py::decimal_validator",
        "ext::decimal.decode",
    );
    assert_no_certain_edge(
        &dag,
        "models/main.py::BaseModel.validate",
        "ext::typing._copy_and_set_values",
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
    assert_edge(&dag, "merge_cookies", "ext::http.cookiejar.set_cookie");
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
    assert_edge(
        &dag,
        "term/console.py::get_windows_console_features",
        "term/_windows.py::get_windows_console_features#1",
    );
    assert_edge(
        &dag,
        "term/console.py::get_windows_console_features",
        "term/_windows.py::get_windows_console_features#4",
    );
    assert_no_certain_edge(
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
    assert_edge(&dag, "model.py::Item.run", "model.py::Item.value#3");
    assert_no_certain_edge(&dag, "model.py::Item.run", "model.py::Item.value#6");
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
    assert_no_certain_edge(&dag, "lib.py::worker", "lib.py::run");
    assert_no_certain_edge(&dag, "lib.py::worker", "ext::re.compile.get");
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
    assert_no_certain_edge(
        &dag,
        "src/alpha.py::helper",
        "ext::typing_extensions.target",
    );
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
    assert_no_certain_edge(&dag, "run", "ext::typing.execute");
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
    assert_edge(&dag, "main.py::Outer.on_event", "main.py::Outer._register");
    assert_edge(&dag, "main.py::Outer.cached", "helpers.py::cache");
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
    assert_edge(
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
    assert_edge(&dag, "main.py::handle_a", "util.py::Registry.on");
    assert_edge(&dag, "main.py::handle_a", "util.py::Registry.lookup");
    assert_edge(&dag, "main.py::Engine.on_ev", "util.py::Registry.on");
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
