//! Synthetic ts end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]
#![expect(clippy::too_many_lines, reason = "synthetic multi-file fixtures")]

use uhdiff_hir::edge::{DispatchKind, ExternalKind};
use uhdiff_hir::language::Registry;
use uhdiff_report::Dag;
use uhdiff_test_harness::{assert_edge, assert_no_certain_edge};
use uhdiff_ts::{TsAdapter, TsxAdapter};

fn registry() -> Registry {
    let mut reg = Registry::new();
    reg.register(TsAdapter::default());
    reg.register(TsxAdapter::default());
    reg.register(TsAdapter::javascript());
    reg.register(TsxAdapter::javascript());
    reg
}

fn build_calls_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_calls_dag(test_name, &registry(), files)
}

fn build_types_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_types_dag(test_name, &registry(), files)
}

/// Synthetic JS/TS edge behaviors covering constructor resolution, method binding, default exports, class static methods, closure functions, type narrowing/aliasing, and module object shorthand property access.
#[test]
fn other_js_edge_behaviors() {
    let dag = build_calls_dag(
        "other_js_edge_behaviors",
        &[
            (
                "lib/adapters/adapters.js",
                "import { ClientError } from '../core/ClientError.js';\n\nexport function getAdapter(config) {\n  return new ClientError('Network Error');\n}\n",
            ),
            (
                "lib/adapters/http.js",
                "const isHttpAdapterSupported = true;\nexport default isHttpAdapterSupported && function httpAdapter(config) {\n  return buildFullPath();\n};\nfunction buildFullPath() {\n  return '';\n}\n",
            ),
            (
                "lib/core/HeaderMap.js",
                "export class HeaderMap {\n  constructor(headers) {}\n  set(name, value) {\n    function setHeader(k, v) {\n      return normalizeHeader(k);\n    }\n    return setHeader(name, value);\n  }\n  static from(thing) {\n    return new this(thing);\n  }\n  static concat(first) {\n    const computed = new this(first);\n    computed.set('a', 'b');\n    return computed;\n  }\n  toJSON() {\n    return {};\n  }\n  normalize() {\n    return this;\n  }\n}\nfunction normalizeHeader(h) {\n  return h;\n}\n",
            ),
            (
                "index.d.cts",
                "export declare class ClientError {\n  constructor(message?: string);\n}\nexport declare class HttpClient {}\nexport declare type InternalClientError<T, D, P> = ClientError<T, D, P>;\nexport declare type AdapterConfig = Adapter | AdapterName;\nexport interface Adapter {}\nexport interface AdapterName {}\nexport interface CancelTokenStatic {\n  source(): void;\n}\nexport interface ClientDefaults {}\nexport interface InternalRequestConfig {}\nexport interface HttpResponse {}\nexport interface ResponseInterceptorUse<V> {}\nexport interface RequestInterceptorUse<V> {}\nexport interface HeaderValue {}\nexport declare class InterceptorManager<V> {\n  use: V extends HttpResponse ? ResponseInterceptorUse<V> : RequestInterceptorUse<V>;\n}\n",
            ),
            (
                "lib/helpers/cookies.js",
                "export default {\n  read(name) {\n    return decodeCookieValue(name);\n  }\n};\nfunction decodeCookieValue(val) {\n  return val;\n}\n",
            ),
            (
                "lib/defaults/index.js",
                "import { toURLEncodedForm } from '../helpers/toURLEncodedForm.js';\nexport const defaults = {\n  transformRequest: [function transformRequest(data, headers) {\n    return toURLEncodedForm(data);\n  }]\n};\n",
            ),
            (
                "lib/helpers/toURLEncodedForm.js",
                "export function toURLEncodedForm(data) {\n  return '';\n}\n",
            ),
            (
                "lib/helpers/validator.js",
                "import { ClientError } from '../core/ClientError.js';\nexport const validators = {\n  transitional: function transitional(val) {\n    return (() => {\n      throw new ClientError('transitional');\n    })();\n  }\n};\n",
            ),
            (
                "lib/core/HttpClient.js",
                "import { mergeConfig } from './mergeConfig.js';\nexport function forEachMethodNoData(method) {\n  mergeConfig(method);\n}\nexport class HttpClient {}\n",
            ),
            (
                "lib/core/dispatchRequest.js",
                "import { getAdapter } from '../adapters/adapters.js';\nexport function dispatchRequest() {\n  return getAdapter({});\n}\n",
            ),
            (
                "lib/utils.js",
                "export default {\n  isPlainObject(val) {\n    return true;\n  }\n};\n",
            ),
            (
                "lib/core/mergeConfig.js",
                "import utils from '../utils.js';\nexport function mergeConfig(config) {}\nexport function getMergedValue(target) {\n  return utils.isPlainObject(target);\n}\n",
            ),
            (
                "lib/platform/node/classes/Buffer.js",
                "export default {\n  isBufferAvailable() {\n    return true;\n  },\n  from(val) {\n    return val;\n  }\n};\n",
            ),
            (
                "lib/helpers/toFormData.js",
                "import PlatformBuffer from '../platform/node/classes/Buffer.js';\nexport function toFormData() {\n  PlatformBuffer.isBufferAvailable();\n  PlatformBuffer.from('test');\n}\n",
            ),
            (
                "lib/cancel/CancelToken.js",
                "export class CancelToken {\n  constructor() {\n    const token = this;\n    token.subscribe();\n    token.unsubscribe();\n  }\n  subscribe() {}\n  unsubscribe() {}\n}\n",
            ),
            (
                "lib/core/ClientError.js",
                "import { HeaderMap } from './HeaderMap.js';\nexport class ClientError {\n  constructor(config) {\n    if (config instanceof HeaderMap) {\n      config = config.toJSON();\n    }\n  }\n}\nexport function redactConfig(source) {\n  return new ClientError(source);\n}\n",
            ),
            (
                "lib/core/transformData.js",
                "import { HeaderMap } from './HeaderMap.js';\nexport function transformData(context) {\n  const headers = HeaderMap.from(context.headers);\n  headers.normalize();\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "lib/adapters/adapters.js::getAdapter",
        "lib/core/ClientError.js::ClientError.constructor",
    );
    assert_edge(
        &dag,
        "lib/adapters/http.js::default",
        "lib/adapters/http.js::buildFullPath",
    );
    assert_edge(
        &dag,
        "lib/core/HeaderMap.js::HeaderMap.set.setHeader",
        "lib/core/HeaderMap.js::normalizeHeader",
    );
    assert_edge(
        &dag,
        "lib/core/HeaderMap.js::HeaderMap.from",
        "lib/core/HeaderMap.js::HeaderMap.constructor",
    );
    assert_edge(
        &dag,
        "lib/core/HeaderMap.js::HeaderMap.concat",
        "lib/core/HeaderMap.js::HeaderMap.set",
    );
    assert_edge(
        &dag,
        "lib/helpers/cookies.js::default.read",
        "lib/helpers/cookies.js::decodeCookieValue",
    );
    assert_edge(
        &dag,
        "lib/defaults/index.js::defaults.transformRequest",
        "lib/helpers/toURLEncodedForm.js::toURLEncodedForm",
    );
    assert_edge(
        &dag,
        "lib/helpers/validator.js::validators.transitional",
        "lib/core/ClientError.js::ClientError.constructor",
    );
    assert_edge(
        &dag,
        "lib/core/HttpClient.js::forEachMethodNoData",
        "lib/core/mergeConfig.js::mergeConfig",
    );
    assert_edge(
        &dag,
        "lib/core/mergeConfig.js::getMergedValue",
        "lib/utils.js::default.isPlainObject",
    );
    assert_edge(
        &dag,
        "lib/core/dispatchRequest.js::dispatchRequest",
        "lib/adapters/adapters.js::getAdapter",
    );
    assert_edge(
        &dag,
        "lib/helpers/toFormData.js::toFormData",
        "lib/platform/node/classes/Buffer.js::default.isBufferAvailable",
    );
    assert_edge(
        &dag,
        "lib/helpers/toFormData.js::toFormData",
        "lib/platform/node/classes/Buffer.js::default.from",
    );
    assert_edge(
        &dag,
        "lib/cancel/CancelToken.js::CancelToken.constructor",
        "lib/cancel/CancelToken.js::CancelToken.subscribe",
    );
    assert_edge(
        &dag,
        "lib/cancel/CancelToken.js::CancelToken.constructor",
        "lib/cancel/CancelToken.js::CancelToken.unsubscribe",
    );
    assert_edge(
        &dag,
        "lib/core/ClientError.js::ClientError.constructor",
        "lib/core/HeaderMap.js::HeaderMap.toJSON",
    );
    assert_edge(
        &dag,
        "lib/core/ClientError.js::redactConfig",
        "lib/core/ClientError.js::ClientError.constructor",
    );
    assert_edge(
        &dag,
        "lib/core/transformData.js::transformData",
        "lib/core/HeaderMap.js::HeaderMap.normalize",
    );
    assert_no_certain_edge(
        &dag,
        "index.d.cts::InternalClientError",
        "index.d.cts::ClientError",
    );
    assert_no_certain_edge(
        &dag,
        "lib/cancel/CancelToken.js::CancelToken",
        "index.d.ts::CancelTokenStatic",
    );
}

/// Nested function call inside method and constructor invocation within nested function body.
#[test]
fn other_ts_nested_function_calls() {
    let dag = build_calls_dag(
        "other_ts_nested_function_calls",
        &[(
            "source/core/Client.ts",
            "export class Client {\n  #getResponseData() {\n    const throwIfTotalTimeoutReached = () => {\n      new TimeoutError();\n    };\n    throwIfTotalTimeoutReached();\n  }\n}\nclass TimeoutError {\n  constructor() {}\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "Client.#getResponseData",
        "Client.#getResponseData.throwIfTotalTimeoutReached",
    );
    assert_edge(
        &dag,
        "Client.#getResponseData.throwIfTotalTimeoutReached",
        "TimeoutError.constructor",
    );
}

/// Parameter default expression execution in method context referencing instance getter via this.
#[test]
fn other_ts_parameter_default_this() {
    let dag = build_calls_dag(
        "other_ts_parameter_default_this",
        &[(
            "source/core/Client.ts",
            "export class Client {\n  get #sentRequest() { return 1; }\n  #throwIfTotalTimeoutExhausted(request = this.#sentRequest) {\n    return request;\n  }\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "Client.#throwIfTotalTimeoutExhausted",
        "Client.#sentRequest",
    );
}

/// Arrow function inside instance factory calling validation/merge helper via nested callback.
#[test]
fn other_ts_factory_nested_callback() {
    let dag = build_calls_dag(
        "other_ts_factory_nested_callback",
        &[
            (
                "source/index.ts",
                "import { validateAndMerge } from \"./utils/merge.ts\";\nexport function createInstance() {\n  const make = (input: any) => createRequest(input, () => validateAndMerge());\n}\nfunction createRequest(_a: any, _b: any) {}\n",
            ),
            (
                "source/utils/merge.ts",
                "export function validateAndMerge() {}\n",
            ),
        ],
    );
    assert_edge(&dag, "createInstance.make", "validateAndMerge");
}

/// Structural types, array element types inside unions, generic type alias bodies, and mapped type domains.
#[test]
fn other_ts_type_alias_and_structural() {
    let dag = build_types_dag(
        "other_ts_type_alias_and_structural",
        &[
            (
                "source/types/hooks.ts",
                "export type InitHook = () => void;\nexport type Hooks = {\n  init?: readonly InitHook[] | undefined;\n};\n",
            ),
            (
                "source/errors/SchemaValidationError.ts",
                "import { StandardSchemaV1Issue } from \"../types/standard-schema.ts\";\nexport type SchemaValidationError = {\n  readonly issues: readonly StandardSchemaV1Issue[];\n};\n",
            ),
            (
                "source/types/standard-schema.ts",
                "export type StandardSchemaV1Issue = { message: string };\n",
            ),
            (
                "source/types/options.ts",
                "export type Options = { retry: number; hooks: any };\nexport type InitOptions = Omit<Options, 'retry'> & { timeout: number };\nexport type ClientOptionsRegistry = {[K in keyof Options]-?: true};\n",
            ),
        ],
    );
    assert_edge(&dag, "Hooks", "InitHook");
    assert_edge(&dag, "SchemaValidationError", "StandardSchemaV1Issue");
    assert_edge(&dag, "InitOptions", "Options");
    assert_edge(&dag, "ClientOptionsRegistry", "Options");
}

/// Parameter shadowing class prevents constructor linking.
#[test]
fn other_parameter_class_shadowing() {
    let dag = build_calls_dag(
        "other_parameter_class_shadowing",
        &[
            (
                "api.ts",
                "import { Class } from \"./util.js\";\nexport function _any(Class: any) {\n    return new Class();\n}\n",
            ),
            ("util.ts", "export class Class {\n    constructor() {}\n}\n"),
        ],
    );
    assert_no_certain_edge(&dag, "_any", "Class.constructor");
}

/// Barrel re-export resolution for calls.
#[test]
fn other_barrel_reexport_calls() {
    let dag = build_calls_dag(
        "other_barrel_reexport_calls",
        &[
            ("v4/core/api.ts", "export function _email() {}\n"),
            ("v4/core/index.ts", "export * from \"./api.js\";\n"),
            (
                "v4/classic/schemas.ts",
                "import * as core from \"../core/index.js\";\nexport function email() {\n    return core._email();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "email", "_email");
}

/// Barrel re-export resolution for types.
#[test]
fn other_barrel_reexport_types() {
    let dag = build_types_dag(
        "other_barrel_reexport_types",
        &[
            (
                "v4/core/schemas.ts",
                "export class $SchemaStringInternals {}\n",
            ),
            ("v4/core/index.ts", "export * from \"./schemas.js\";\n"),
            (
                "v4/classic/schemas.ts",
                "import * as core from \"../core/index.js\";\nexport class SchemaString extends core.$SchemaStringInternals {}\n",
            ),
        ],
    );
    assert_edge(&dag, "SchemaString", "$SchemaStringInternals");
}

/// Inherited superclass constructor call resolution.
#[test]
fn other_constructor_inheritance() {
    let dag = build_calls_dag(
        "other_constructor_inheritance",
        &[(
            "types.ts",
            "export class SchemaType {\n    constructor() {}\n}\nexport class SchemaEffects extends SchemaType {\n    static create() {\n        return new SchemaEffects();\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "SchemaEffects.create", "SchemaType.constructor");
}

/// Object spread namespace members resolution.
#[test]
fn other_namespace_multi_spread() {
    let dag = build_calls_dag(
        "other_namespace_multi_spread",
        &[
            ("v4/classic/iso.ts", "export function datetime() {}\n"),
            (
                "v4/classic/schemas.ts",
                "export function string() {}\nexport function object() {}\n",
            ),
            (
                "v4/classic/from-json-schema.ts",
                "import * as _schemas from \"./schemas.js\";\nimport * as _iso from \"./iso.js\";\nconst z = { ..._schemas, iso: _iso };\nexport function convertBaseSchema() {\n    return z.string() && z.iso.datetime();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "convertBaseSchema", "datetime");
    assert_edge(&dag, "convertBaseSchema", "string");
}

/// Test that constructing a subclass that inherits its constructor from a superclass correctly resolves to the base class constructor in TypeScript.
#[test]
fn other_ts_inherited_ctor() {
    let dag = build_calls_dag(
        "other_ts_inherited_ctor",
        &[(
            "src/main.ts",
            "class Base {\n  constructor() {}\n}\n\nclass Sub extends Base {\n  static create() {\n    return new Sub();\n  }\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "src/main.ts::Sub.create",
        "src/main.ts::Base.constructor",
    );
}

/// Verify that bare export * from statements emit glob re-export imports in TypeScript, enabling call resolution through barrel files.
#[test]
fn other_ts_bare_export_star() {
    let dag = build_calls_dag(
        "other_ts_bare_export_star",
        &[
            (
                "src/api.ts",
                "export function helper() {\n  return 42;\n}\n",
            ),
            ("src/index.ts", "export * from \"./api.ts\";\n"),
            (
                "src/main.ts",
                "import { helper } from \"./index.ts\";\nexport function run() {\n  return helper();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/main.ts::run", "src/api.ts::helper");
}

/// Follows TypeScript barrel re-exports (export * from ...) in calls.
#[test]
fn other_ts_barrel_reexport() {
    let dag = build_calls_dag(
        "other_ts_barrel_reexport",
        &[
            ("src/api.ts", "export function helper() {}\n"),
            ("src/index.ts", "export * from \"./api.js\";\n"),
            (
                "src/main.ts",
                "import { helper } from \"./index.js\";\nexport function run() {\n    helper();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/main.ts::run", "src/api.ts::helper");
}

/// Guards bare constructors against local parameter binding shadowing.
#[test]
fn other_ts_local_binding_shadowing() {
    let dag = build_calls_dag(
        "other_ts_local_binding_shadowing",
        &[
            (
                "src/api.ts",
                "export class Store {\n    constructor() {}\n}\n",
            ),
            (
                "src/main.ts",
                "export function run(Store: any) {\n    return new Store();\n}\n",
            ),
        ],
    );
    assert_no_certain_edge(&dag, "src/main.ts::run", "src/api.ts::Store.constructor");
}

/// Test handling generated/external chain prefixes and method dispatch.
#[test]
fn other_ts_external_chain_prefix() {
    let dag = build_calls_dag(
        "other_ts_external_chain_prefix",
        &[(
            "src/main.ts",
            "class Store {\n  run(): void {}\n}\nfunction helper() {\n  const s = new Store();\n  s.run();\n}\n",
        )],
    );
    assert_edge(&dag, "src/main.ts::helper", "src/main.ts::Store.run");
}

/// Synthetic E2E regression test for keyof/mapped/conditional types, default-export visibility, alias binding, instanceof, and web globals.
#[test]
fn other_ts_mapped_conditional_and_instanceof() {
    let dag = build_calls_dag(
        "other_ts_mapped_conditional_and_instanceof",
        &[(
            "src/regression.ts",
            "export interface Alpha {\n    value: string;\n}\nexport class Beta {\n    helper(): void {}\n}\nexport type MappedAlpha<T> = { [K in keyof T]: boolean };\nexport type ConditionalAlpha<T> = T extends Alpha ? Beta : Alpha;\nexport default function run(alpha: Alpha, beta: Beta): void {\n    const token = alpha;\n    if (token instanceof Object) {\n        beta.helper();\n    }\n    const ws = new WebSocket('ws://localhost');\n    ws.close();\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "src/regression.ts::run",
        "src/regression.ts::Beta.helper",
    );
}

/// `new this()` inside a static method constructs the class and subclasses.
#[test]
fn other_ts_new_this_static_method() {
    let dag = build_calls_dag(
        "other_ts_new_this_static_method",
        &[(
            "alpha.ts",
            "class Alpha {\n  constructor() {}\n  static make() {\n    return new this();\n  }\n}\nclass Beta extends Alpha {\n  constructor() { super(); }\n}\n",
        )],
    );
    assert_edge(&dag, "Alpha.make", "Alpha.constructor");
    assert_edge(&dag, "Alpha.make", "Beta.constructor");
}

/// Tests that a default import reads the members of a default-exported object (e.g. `import utils from './utils.js'; utils.findKey()`) when utils.js ends with `export default { findKey }` and declares no top-level `utils`.
#[test]
fn other_ts_default_export_member_call() {
    let dag = build_calls_dag(
        "other_ts_default_export_member_call",
        &[
            (
                "src/utils.js",
                "export function findKey() {}\nexport default {\n  findKey,\n};\n",
            ),
            (
                "src/use.js",
                "import utils from './utils.js';\nexport function run() {\n  utils.findKey();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/use.js::run", "src/utils.js::findKey");
}

/// A call of a type with no constructor runs its file's same-named free callable (merged interface + function in TypeScript).
#[test]
fn other_ts_type_with_no_constructor_calls_free_callable() {
    let dag = build_calls_dag(
        "other_ts_type_with_no_constructor_calls_free_callable",
        &[
            (
                "src/types.ts",
                "export interface Alpha {}\nexport function Alpha() {}\n",
            ),
            (
                "src/main.ts",
                "import { Alpha } from \"./types.js\";\nexport function run() {\n    Alpha();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "src/main.ts::run", "src/types.ts::Alpha");
}

/// An ES module names another module's type only through an import or global d.ts.
#[test]
fn other_ts_module_type_scope() {
    let dag = build_types_dag(
        "other_ts_module_type_scope",
        &[
            (
                "src/holder.ts",
                "export class Holder {\n  field: AErr;\n  globalField: Global;\n}\n",
            ),
            ("lib/errors.ts", "export class AErr {}\n"),
            ("types/global.d.ts", "declare class Global {}\n"),
            (
                "src/user.ts",
                "import { AErr } from \"./index.ts\";\nexport class Uses {\n  field: AErr;\n}\n",
            ),
            ("src/index.ts", "export * from \"../lib/errors.ts\";\n"),
        ],
    );
    assert_edge(&dag, "src/holder.ts::Holder", "types/global.d.ts::Global");
    assert_edge(&dag, "src/user.ts::Uses", "lib/errors.ts::AErr");
    assert_no_certain_edge(&dag, "src/holder.ts::Holder", "lib/errors.ts::AErr");
}

/// JS class instance method satisfies TS interface.
#[test]
fn other_js_instance_implements_ts_iface() {
    let dag = build_types_dag(
        "other_js_instance_implements_ts_iface",
        &[
            (
                "lib/token.js",
                "class Token {\n  source() {\n    return 42;\n  }\n}\n",
            ),
            (
                "types.d.ts",
                "interface TokenStatic {\n  source(): number;\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "lib/token.js::Token", "types.d.ts::TokenStatic");
}

/// JS class static method does not satisfy TS interface.
#[test]
fn other_js_static_not_implements_ts_iface() {
    let dag = build_types_dag(
        "other_js_static_not_implements_ts_iface",
        &[
            (
                "lib/token.js",
                "class Token {\n  static source() {\n    return 42;\n  }\n}\n",
            ),
            (
                "types.d.ts",
                "interface TokenStatic {\n  source(): number;\n}\n",
            ),
        ],
    );
    assert_no_certain_edge(&dag, "lib/token.js::Token", "types.d.ts::TokenStatic");
}

/// Verify that type references qualified by a declared namespace (ns.Beta) correctly resolve to the namespace member (Beta) rather than staying unresolved as ns.Beta.
#[test]
fn other_ts_namespace_member_type_ref() {
    let dag = build_types_dag(
        "other_ts_namespace_member_type_ref",
        &[(
            "index.ts",
            "declare class Alpha {\n    beta: ns.Beta;\n}\ndeclare namespace ns {\n    interface Beta {\n        id: string;\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "index.ts::Alpha", "index.ts::Beta");
    assert_no_certain_edge(&dag, "index.ts::Alpha", "index.ts::ns.Beta");
}

/// Verifies that module-level object members and named callbacks are correctly recognized as callables and callers in TypeScript.
#[test]
fn other_ts_module_members_and_callbacks() {
    let dag = build_calls_dag(
        "other_ts_module_members_and_callbacks",
        &[(
            "main.ts",
            "function helper() {}\nfunction sub() {}\nconst store = {\n  read() {\n    helper();\n  }\n};\nforEach(items, function callbackName() {\n  sub();\n});\n",
        )],
    );
    assert_edge(&dag, "store.read", "helper");
    assert_edge(&dag, "callbackName", "sub");
}

/// Verifies namespace + type/enum/class declaration merging (including nested namespaces and
/// cross-file imports) and bare sibling calls inside a namespace.
#[test]
fn ts_namespace_declaration_merging_and_nested() {
    let dag = build_calls_dag(
        "ts_namespace_declaration_merging_and_nested",
        &[
            (
                "types.ts",
                concat!(
                    "export type Tag = TagImpl | undefined;\n",
                    "export namespace Tag {\n",
                    "    export function make(): Tag { return undefined; }\n",
                    "    export function wrap(): Tag { return make(); }\n",
                    "}\n",
                    "class TagImpl {}\n",
                    "export const enum Order { Less = -1, Equal = 0, Greater = 1 }\n",
                    "export namespace Order {\n",
                    "    export function isEqual(v: Order): boolean { return v === 0; }\n",
                    "}\n",
                    "export class Palette {\n",
                    "    static parse(s: string): Palette { return Palette.Format.Hex.decode(s); }\n",
                    "}\n",
                    "export namespace Palette {\n",
                    "    export namespace Format {\n",
                    "        export namespace Hex {\n",
                    "            export function decode(s: string): Palette { return new Palette(); }\n",
                    "        }\n",
                    "    }\n",
                    "}\n",
                ),
            ),
            (
                "main.ts",
                concat!(
                    "import { Tag, Order } from './types.js';\n",
                    "export function run(v: Order) {\n",
                    "    Tag.make();\n",
                    "    Order.isEqual(v);\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "types.ts::Tag.wrap", "types.ts::Tag.make");
    assert_edge(
        &dag,
        "types.ts::Palette.parse",
        "types.ts::Palette.Format.Hex.decode",
    );
    assert_edge(&dag, "main.ts::run", "types.ts::Tag.make");
    assert_edge(&dag, "main.ts::run", "types.ts::Order.isEqual");
}

/// Verifies angle-bracket type assertions (`(<Widget>raw).render()`), chained `new` calls
/// (`new Builder().reset().build()`), and omittable generic/void trailing parameters.
#[test]
fn ts_angle_bracket_assertion_new_chain_and_void_param() {
    let dag = build_calls_dag(
        "ts_angle_bracket_assertion_new_chain_and_void_param",
        &[(
            "main.ts",
            concat!(
                "class Widget {\n",
                "    get label(): string { return ''; }\n",
                "    render(): void {}\n",
                "}\n",
                "class Builder {\n",
                "    reset(): this { return this; }\n",
                "    build(): void {}\n",
                "}\n",
                "class Channel<T> {\n",
                "    emit(payload: T): void {}\n",
                "}\n",
                "export function exercise(raw: unknown, ch: Channel<void>) {\n",
                "    const l = (<Widget>raw).label;\n",
                "    (<Widget>raw).render();\n",
                "    const b = new Builder().reset();\n",
                "    b.build();\n",
                "    ch.emit();\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "main.ts::exercise", "main.ts::Widget.label");
    assert_edge(&dag, "main.ts::exercise", "main.ts::Widget.render");
    assert_edge(&dag, "main.ts::exercise", "main.ts::Builder.reset");
    assert_edge(&dag, "main.ts::exercise", "main.ts::Builder.build");
    assert_edge(&dag, "main.ts::exercise", "main.ts::Channel.emit");
}

/// Verifies `Map<K, { svc: Service }>` inline object value types, `.get(k)`, `for...of`
/// destructuring (`[k, v]` and `{ svc }`), tuple arrays `stack[i][1]`, and `[...set]` spread.
#[test]
fn ts_map_inline_object_for_of_tuple_and_spread() {
    let dag = build_calls_dag(
        "ts_map_inline_object_for_of_tuple_and_spread",
        &[(
            "main.ts",
            concat!(
                "class Service {\n",
                "    start(): void {}\n",
                "    stop(): void {}\n",
                "}\n",
                "class Registry {\n",
                "    private readonly entries = new Map<string, { svc: Service; count: number }>();\n",
                "    private readonly active = new Set<Service>();\n",
                "    run(key: string): void {\n",
                "        const entry = this.entries.get(key);\n",
                "        if (entry) { entry.svc.start(); }\n",
                "        for (const [, item] of this.entries) { item.svc.stop(); }\n",
                "        for (const { svc } of this.entries.values()) { svc.start(); }\n",
                "        const list = [...this.active];\n",
                "        list.forEach(s => s.stop());\n",
                "    }\n",
                "    walk(stack: [number, Service][]): void {\n",
                "        const node = stack[0][1];\n",
                "        node.start();\n",
                "    }\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "main.ts::Registry.run", "main.ts::Service.start");
    assert_edge(&dag, "main.ts::Registry.run", "main.ts::Service.stop");
    assert_edge(&dag, "main.ts::Registry.walk", "main.ts::Service.start");
}

/// Verifies `this.field instanceof Sub` narrowing, `let f: typeof helper; f!()`, exported
/// `Object.freeze({ ... })` function namespaces, explicit `this: T` params, and static factory
/// return inference (`new ClassName()`).
#[test]
fn ts_instanceof_member_typeof_alias_frozen_utils_and_explicit_this() {
    let dag = build_calls_dag(
        "ts_instanceof_member_typeof_alias_frozen_utils_and_explicit_this",
        &[(
            "main.ts",
            concat!(
                "class Base { register(): void {} }\n",
                "class Sub extends Base { cancel(): void {} }\n",
                "class Holder {\n",
                "    private item: Base | undefined;\n",
                "    run(): void {\n",
                "        if (this.item instanceof Sub) { this.item.cancel(); }\n",
                "    }\n",
                "}\n",
                "function helper(): void {}\n",
                "let _helper: typeof helper;\n",
                "export function callHelper(): void { _helper!(); }\n",
                "export const Utils = Object.freeze({\n",
                "    step(): void {},\n",
                "    go(): void { Utils.step(); },\n",
                "});\n",
                "class Trace {\n",
                "    static create() { return new Trace(); }\n",
                "    print(): void {}\n",
                "}\n",
                "export function logTrace(): void {\n",
                "    const t = Trace.create();\n",
                "    t.print();\n",
                "}\n",
                "export function decorate<T extends Base>() {\n",
                "    return function (this: T) { this.register(); };\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "main.ts::Holder.run", "main.ts::Sub.cancel");
    assert_edge(&dag, "main.ts::callHelper", "main.ts::helper");
    assert_edge(&dag, "main.ts::Utils.go", "main.ts::Utils.step");
    assert_edge(&dag, "main.ts::logTrace", "main.ts::Trace.print");
    assert_edge(&dag, "main.ts::decorate", "main.ts::Base.register");
}

/// Verifies return-type inference for unannotated functions/methods, factory functions returning
/// object literals of local callables (same-file, cross-file, destructured, and uniform-object
/// indexed), `ReturnType<typeof fn<T>>`, intersection object type aliases, labeled tuple
/// `(typeof arr)[number]` + `entry[0]` indexing, and curried calls.
#[test]
fn ts_return_inference_factory_objects_intersections_tuples_and_curried_calls() {
    let dag = build_calls_dag(
        "ts_return_inference_factory_objects_intersections_tuples_and_curried_calls",
        &[
            (
                "factory.ts",
                concat!(
                    "export function makeBatcher<K, V>() {\n",
                    "    function fetch(key: K): V { return key as unknown as V; }\n",
                    "    return { fetch };\n",
                    "}\n",
                    "export function makeGuard() {\n",
                    "    const dispose = () => {};\n",
                    "    const trigger = () => { dispose(); };\n",
                    "    trigger();\n",
                    "    return { active: true, dispose };\n",
                    "}\n",
                ),
            ),
            (
                "client.ts",
                concat!(
                    "export class Socket {\n",
                    "    open(): void {}\n",
                    "    close(): void {}\n",
                    "}\n",
                    "export class Session {\n",
                    "    private makeSocket() {\n",
                    "        const sock = new Socket();\n",
                    "        return sock;\n",
                    "    }\n",
                    "    reconnect(): void {\n",
                    "        const attempt = async () => {\n",
                    "            const next = this.makeSocket();\n",
                    "            next.open();\n",
                    "            next.close();\n",
                    "        };\n",
                    "        attempt();\n",
                    "    }\n",
                    "    send(): void {}\n",
                    "}\n",
                    "export function createSession() {\n",
                    "    return new Session();\n",
                    "}\n",
                    "export type SessionHandle = ReturnType<typeof createSession>;\n",
                ),
            ),
            (
                "main.ts",
                concat!(
                    "import { makeBatcher, makeGuard } from './factory';\n",
                    "import type { SessionHandle } from './client';\n",
                    "type ExtraOpts = { retries?: number };\n",
                    "type LinkOpts = { session: SessionHandle } & ExtraOpts;\n",
                    "export function useLink(opts: LinkOpts, kind: 'read' | 'write'): void {\n",
                    "    const { session } = opts;\n",
                    "    session.send();\n",
                    "    const read = makeBatcher<string, number>();\n",
                    "    const write = makeBatcher<string, number>();\n",
                    "    const pool = { read, write };\n",
                    "    const chosen = pool[kind];\n",
                    "    chosen.fetch('k');\n",
                    "    const { dispose } = makeGuard();\n",
                    "    dispose();\n",
                    "}\n",
                    "function makeIter<T>() {\n",
                    "    function pull(): T | null { return null; }\n",
                    "    return { pull };\n",
                    "}\n",
                    "type IterHandle<T> = ReturnType<typeof makeIter<T>>;\n",
                    "export function driveIter<T>(): void {\n",
                    "    const buf: Array<[iter: IterHandle<T>, tag: string]> = [];\n",
                    "    let entry: (typeof buf)[number] | null = null;\n",
                    "    const it = makeIter<T>();\n",
                    "    it.pull();\n",
                    "    entry = buf.shift()!;\n",
                    "    entry[0].pull();\n",
                    "}\n",
                    "function makeBuilder(cfg: string) {\n",
                    "    function buildInner(data: string): string { return cfg + data; }\n",
                    "    return buildInner;\n",
                    "}\n",
                    "export function runCurried(): string {\n",
                    "    return makeBuilder('a')('b');\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(
        &dag,
        "client.ts::Session.reconnect.attempt",
        "client.ts::Socket.open",
    );
    assert_edge(
        &dag,
        "client.ts::Session.reconnect.attempt",
        "client.ts::Socket.close",
    );
    assert_edge(&dag, "main.ts::useLink", "client.ts::Session.send");
    assert_edge(
        &dag,
        "main.ts::useLink",
        "factory.ts::__ret_makeBatcher.fetch",
    );
    assert_edge(
        &dag,
        "main.ts::useLink",
        "factory.ts::__ret_makeGuard.dispose",
    );
    assert_edge(
        &dag,
        "factory.ts::makeGuard.trigger",
        "factory.ts::__ret_makeGuard.dispose",
    );
    assert_edge(&dag, "main.ts::driveIter", "main.ts::__ret_makeIter.pull");
    assert_edge(&dag, "main.ts::runCurried", "main.ts::makeBuilder");
    assert_edge(
        &dag,
        "main.ts::runCurried",
        "main.ts::makeBuilder.buildInner",
    );
}

/// RES-3: in an ES module an unimported name is never another module's export. `Response`
/// and `Event` are the DOM globals, not the workspace classes of that name (in another
/// directory or the same one); an imported class and a global from a script file (no
/// `import`/`export`) still bind.
#[test]
fn unimported_type_names_do_not_bind_other_modules() {
    let dag = build_calls_dag(
        "unimported_type_names_do_not_bind_other_modules",
        &[
            (
                "src/http/response.ts",
                "export class Response {\n  json(): object { return {}; }\n}\n",
            ),
            (
                "src/client/fetcher.ts",
                "export async function load(url: string) {\n  const r: Response = await fetch(url);\n  return r.json();\n}\n",
            ),
            ("src/a.ts", "export class Event {\n  stop(): void {}\n}\n"),
            (
                "src/b.ts",
                "export function h(e: Event) {\n  e.stop();\n}\n",
            ),
            (
                "src/c.ts",
                "import { Event } from \"./a\";\nexport function k(e: Event) {\n  e.stop();\n}\n",
            ),
            ("types/globals.ts", "class Widget {\n  draw(): void {}\n}\n"),
            (
                "src/d.ts",
                "export function paint(w: Widget) {\n  w.draw();\n}\n",
            ),
        ],
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "src/client/fetcher.ts::load",
        "src/http/response.ts::Response.json",
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "src/b.ts::h", "src/a.ts::Event.stop");
    assert_edge(&dag, "src/c.ts::k", "src/a.ts::Event.stop");
    assert_edge(&dag, "src/d.ts::paint", "types/globals.ts::Widget.draw");
}

/// RES-7: a call through a local alias of a function (`const h = a; h()`, also of an
/// imported one) is the aliased function's call, never dropped.
#[test]
fn ts_call_through_local_function_alias() {
    let dag = build_calls_dag(
        "ts_call_through_local_function_alias",
        &[
            ("src/store.ts", "export function save() {}\n"),
            (
                "src/m.ts",
                concat!(
                    "import { save } from \"./store\";\n",
                    "function a() {}\n",
                    "export function f() {\n",
                    "  const h = a;\n",
                    "  h();\n",
                    "  const s = save;\n",
                    "  s();\n",
                    "}\n",
                    "export function g() {\n",
                    "  const n = 3;\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "src/m.ts::f", "src/m.ts::a");
    assert_edge(&dag, "src/m.ts::f", "src/store.ts::save");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "src/m.ts::g", "src/m.ts::a");
}

/// TS-7: a builtin-named method (`get`, `post`) on a receiver of unknown type is reported
/// unresolved when the workspace declares a member of that name; on a positively builtin
/// receiver (`[1].map(..)`) it is accounted for as the builtin's and never unresolved.
#[test]
fn ts_builtin_named_method_on_unknown_receiver_is_unresolved() {
    let files = [(
        "a.ts",
        concat!(
            "const api = {\n",
            "  get() { return leaf(); },\n",
            "  post: () => leaf(),\n",
            "};\n",
            "function leaf() { return 1; }\n",
            "export function run(x: any) {\n",
            "  x.api.get();\n",
            "  x.api.post();\n",
            "  [1, 2].map((n) => n);\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag(
        "ts_builtin_named_method_on_unknown_receiver_is_unresolved",
        &files,
    );
    uhdiff_test_harness::assert_unresolved_call(&dag, "a.ts", "get()");
    uhdiff_test_harness::assert_unresolved_call(&dag, "a.ts", "post()");
    assert!(
        !dag.unresolved_internal
            .iter()
            .any(|call| call.expression.contains("map")),
        "{:?}",
        dag.unresolved_internal
    );
    let audit = uhdiff_test_harness::audit_calls(
        "ts_builtin_named_method_on_unknown_receiver_is_unresolved",
        &registry(),
        &files,
    );
    uhdiff_test_harness::assert_no_silent_calls(&audit);
}

/// A builtin-named method (`get`) on a receiver of unknown type that the workspace also
/// declares is unresolved with its own reason, apart from a non-builtin method (`post`) on
/// such a receiver, which stays `unknown receiver type`.
#[test]
fn ts_builtin_named_method_on_unknown_receiver_has_its_own_reason() {
    let files = [(
        "a.ts",
        concat!(
            "const api = {\n",
            "  get() { return 1; },\n",
            "  post: () => 2,\n",
            "};\n",
            "export function run(x: any) {\n",
            "  x.api.get();\n",
            "  x.api.post();\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag(
        "ts_builtin_named_method_on_unknown_receiver_has_its_own_reason",
        &files,
    );
    uhdiff_test_harness::assert_unresolved_reason(
        &dag,
        "a.ts",
        "get()",
        uhdiff_test_harness::BUILTIN_NAME_UNTYPED_RECEIVER,
    );
    uhdiff_test_harness::assert_unresolved_reason(
        &dag,
        "a.ts",
        "post()",
        uhdiff_test_harness::UNKNOWN_RECEIVER_TYPE,
    );
}

/// The dispatch kind of the edge `from -> to` (ids as in [`assert_edge`]), if there is one.
fn edge_dispatch(dag: &Dag, from: &str, to: &str) -> Option<DispatchKind> {
    dag.edges
        .iter()
        .find(|edge| edge.from == from && edge.to == to)
        .map(|edge| edge.dispatch)
}

/// Asserts the edge `from -> to` exists with dispatch `kind`.
fn assert_dispatch(dag: &Dag, from: &str, to: &str, kind: DispatchKind) {
    assert_edge(dag, from, to);
    assert_eq!(edge_dispatch(dag, from, to), Some(kind), "{from} -> {to}");
}

/// Builds `files` and asserts every call site ends as an edge, a boundary, an unresolved
/// entry or a counted suppression.
fn assert_audited(test_name: &str, files: &[(&str, &str)]) {
    let audit = uhdiff_test_harness::audit_calls(test_name, &registry(), files);
    uhdiff_test_harness::assert_no_silent_calls(&audit);
}

/// TS-1 / RES-1: code a module runs when it is evaluated has the file's `module_init` as its
/// caller: top-level calls, the body of a top-level IIFE (whose function declarations are
/// module-level callables), and the bodies of anonymous top-level callbacks (an Express
/// route handler, `describe`/`it` blocks, whose test file's `module_init` is a test node).
#[test]
fn ts_module_level_code_runs_in_module_init() {
    let files = [
        (
            "app.js",
            concat!(
                "(function () {\n",
                "  function render() { return helper(); }\n",
                "  function helper() { return 1; }\n",
                "  document.addEventListener(\"DOMContentLoaded\", () => render());\n",
                "})();\n",
            ),
        ),
        (
            "server.js",
            concat!(
                "function listUsers() { return []; }\n",
                "app.get(\"/users\", (req, res) => { res.json(listUsers()); });\n",
            ),
        ),
        (
            "main.ts",
            "export function boot() {}\nconst cfg = boot();\nif (cfg) { boot(); }\n",
        ),
        (
            "src/math.ts",
            "export function add(a: number, b: number) { return a + b; }\n",
        ),
        (
            "src/math.test.ts",
            concat!(
                "import { add } from \"./math\";\n",
                "describe(\"math\", () => {\n",
                "  it(\"adds\", () => { expect(add(1, 2)).toBe(3); });\n",
                "});\n",
            ),
        ),
    ];
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "ts_module_level_code_runs_in_module_init",
        &registry(),
        &files,
    );
    assert_edge(&dag, "app.js::module-init", "app.js::render");
    assert_edge(&dag, "app.js::render", "app.js::helper");
    assert_edge(&dag, "server.js::module-init", "server.js::listUsers");
    assert_edge(&dag, "main.ts::module-init", "main.ts::boot");
    assert_edge(&dag, "src/math.test.ts::module-init", "src/math.ts::add");
    assert!(uhdiff_test_harness::node(&dag, "src/math.test.ts::module-init").is_test);
    let init = uhdiff_test_harness::node(&dag, "main.ts::module-init");
    assert_eq!((init.start_line, init.end_line), (2, 3));
    // `render` is a module-level function of the IIFE, not nested in `module_init`.
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "app.js::module-init",
        "app.js::helper",
    );
    assert_audited("ts_module_level_code_runs_in_module_init", &files);
}

/// TS-2: `await e` is what the promise `e` resolves to: an annotated `Promise<User>` return
/// is unwrapped for a local, an element, a loop variable and an inline receiver; an
/// unannotated `async` function's inferred return is a promise too.
#[test]
fn ts_await_unwraps_promise_results() {
    let files = [(
        "a.ts",
        concat!(
            "export class User { greet() { return 1; } }\n",
            "export async function getUser(): Promise<User> { return new User(); }\n",
            "export async function getUsers(): Promise<User[]> { return [new User()]; }\n",
            "export async function inferred() { return new User(); }\n",
            "export class Repo { async load(): Promise<User> { return new User(); } }\n",
            "export async function run(r: Repo) {\n",
            "  const u = await getUser();\n",
            "  u.greet();\n",
            "  const us = await getUsers();\n",
            "  us[0].greet();\n",
            "  for (const x of us) { x.greet(); }\n",
            "  (await r.load()).greet();\n",
            "  const i = await inferred();\n",
            "  i.greet();\n",
            "  getUser().then((v) => v);\n",
            "  const s = await text();\n",
            "  s.includes(\"q\");\n",
            "}\n",
            "export const text = async (): Promise<string> => \"x\";\n",
        ),
    )];
    let dag = build_calls_dag("ts_await_unwraps_promise_results", &files);
    let lines = dag
        .edges
        .iter()
        .find(|edge| edge.from == "a.ts::run" && edge.to == "a.ts::User.greet")
        .map_or_else(Vec::new, |edge| edge.call_lines.clone());
    assert_eq!(lines, [8, 10, 11, 12, 14]);
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to == "ext::Promise.greet" || edge.to == "ext::Promise.includes"),
        "{:?}",
        dag.edges
    );
    uhdiff_test_harness::assert_external_edge(&dag, "a.ts::run", "Promise.then");
}

/// TS-3: `import x from "./m"` binds `m`'s default export whatever `x` is called: a named
/// default function, an anonymous one, an arrow, `export default ident`, a default class,
/// never another export that happens to be called `x`. A package's default import is its
/// module object (`path.join` is `ext::path.join`).
#[test]
fn ts_default_import_binds_the_default_export() {
    let files = [
        (
            "logger.ts",
            concat!(
                "export function log(msg: string) { return msg; }\n",
                "export default function createLogger(name: string) { return { name }; }\n",
            ),
        ),
        ("anon.ts", "export default function () { return 1; }\n"),
        ("arrow.ts", "export default () => 6;\n"),
        (
            "ident.ts",
            "function helper() { return 2; }\nexport default helper;\n",
        ),
        (
            "dee.ts",
            "export default class Dee { run() { return 5; } }\n",
        ),
        (
            "main.ts",
            concat!(
                "import log from \"./logger\";\n",
                "import anon from \"./anon\";\n",
                "import arrow from \"./arrow\";\n",
                "import h2 from \"./ident\";\n",
                "import D from \"./dee\";\n",
                "import path from \"path\";\n",
                "export function main() {\n",
                "  log(\"app\"); anon(); arrow(); h2(); new D().run(); path.join(\"a\");\n",
                "}\n",
            ),
        ),
    ];
    let dag = build_calls_dag("ts_default_import_binds_the_default_export", &files);
    assert_edge(&dag, "main.ts::main", "logger.ts::createLogger");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "main.ts::main", "logger.ts::log");
    assert_edge(&dag, "main.ts::main", "anon.ts::default");
    assert_edge(&dag, "main.ts::main", "arrow.ts::default");
    assert_edge(&dag, "main.ts::main", "ident.ts::helper");
    assert_edge(&dag, "main.ts::main", "dee.ts::Dee.run");
    assert_edge(&dag, "main.ts::main", "ext::path.join");
}

/// TS-5: a function named as a value is a `function_ref` edge: a callback argument, a
/// promise handler, a timer, a bound method, a JSX handler; an inline arrow's calls belong
/// to the enclosing function. A parameter or constant passed along is no reference.
#[test]
fn ts_function_values_are_function_refs() {
    let files = [
        (
            "b.ts",
            concat!(
                "export function onErr(e: unknown) { return e; }\n",
                "export class HttpError { constructor() { onErr(1); } }\n",
            ),
        ),
        (
            "a.ts",
            concat!(
                "import { onErr, HttpError } from \"./b\";\n",
                "function isType(e: unknown, k: unknown) { return e === k; }\n",
                "export function isHttp(e: unknown): e is HttpError { return isType(e, HttpError); }\n",
                "function handle(x: number) { return x; }\n",
                "function tick() {}\n",
                "const LIMIT = 3;\n",
                "export class W {\n",
                "  onClick() {}\n",
                "  wire(el: HTMLElement, xs: number[], cb: () => void) {\n",
                "    el.addEventListener(\"click\", this.onClick);\n",
                "    xs.forEach(handle);\n",
                "    setTimeout(tick, LIMIT);\n",
                "    fetch(\"u\").then(handle).catch(onErr);\n",
                "    xs.map((n) => handle(n));\n",
                "    el.addEventListener(\"x\", this.onClick.bind(this));\n",
                "    setTimeout(cb);\n",
                "  }\n",
                "}\n",
            ),
        ),
    ];
    let dag = build_calls_dag("ts_function_values_are_function_refs", &files);
    assert_dispatch(
        &dag,
        "a.ts::W.wire",
        "a.ts::W.onClick",
        DispatchKind::FunctionRef,
    );
    assert_dispatch(
        &dag,
        "a.ts::W.wire",
        "a.ts::tick",
        DispatchKind::FunctionRef,
    );
    assert_dispatch(
        &dag,
        "a.ts::W.wire",
        "b.ts::onErr",
        DispatchKind::FunctionRef,
    );
    // `handle` is both passed (`forEach(handle)`) and called (`handle(n)`).
    assert_edge(&dag, "a.ts::W.wire", "a.ts::handle");
    // A class passed as a value (an `instanceof` check's class) runs no constructor.
    assert_edge(&dag, "a.ts::isHttp", "a.ts::isType");
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "a.ts::isHttp",
        "b.ts::HttpError.constructor",
    );
    assert_audited("ts_function_values_are_function_refs", &files);
}

/// TS-6: a JSX component tag is a `direct` call of the component (function or member path);
/// an intrinsic lowercase tag is none, and a handler attribute is a function reference.
#[test]
fn ts_jsx_component_usage_calls_the_component() {
    let files = [
        (
            "Button.tsx",
            concat!(
                "export function Card() { return <div />; }\n",
                "export function Button(props: { onClick: () => void }) { return <button onClick={props.onClick} />; }\n",
                "export default function Panel() { return <Card />; }\n",
            ),
        ),
        (
            "App.tsx",
            concat!(
                "import Panel, { Button } from \"./Button\";\n",
                "function onSave() {}\n",
                "export function App() {\n",
                "  return (<div><Panel /><Button onClick={onSave}>x</Button></div>);\n",
                "}\n",
            ),
        ),
    ];
    let dag = build_calls_dag("ts_jsx_component_usage_calls_the_component", &files);
    assert_dispatch(
        &dag,
        "App.tsx::App",
        "Button.tsx::Panel",
        DispatchKind::Direct,
    );
    assert_dispatch(
        &dag,
        "App.tsx::App",
        "Button.tsx::Button",
        DispatchKind::Direct,
    );
    assert_dispatch(
        &dag,
        "Button.tsx::Panel",
        "Button.tsx::Card",
        DispatchKind::Direct,
    );
    assert_dispatch(
        &dag,
        "App.tsx::App",
        "App.tsx::onSave",
        DispatchKind::FunctionRef,
    );
    assert_audited("ts_jsx_component_usage_calls_the_component", &files);
}

/// TS-7: the methods of a module-level object literal (exported or not, with data members
/// too) are reached through the object, and `this.m()` in one reaches its sibling.
#[test]
fn ts_object_literal_methods_are_reached_through_the_object() {
    let files = [(
        "a.ts",
        concat!(
            "function leaf() { return 1; }\n",
            "const api = { get() { return leaf(); }, post: () => { leaf(); }, put: function () { return leaf(); } };\n",
            "export const store = { count: 0, inc() { this.log(); }, log() {} };\n",
            "export function run() { api.get(); api.post(); api.put(); store.inc(); }\n",
        ),
    )];
    let dag = build_calls_dag(
        "ts_object_literal_methods_are_reached_through_the_object",
        &files,
    );
    assert_edge(&dag, "a.ts::run", "a.ts::api.get");
    assert_edge(&dag, "a.ts::run", "a.ts::api.post");
    assert_edge(&dag, "a.ts::run", "a.ts::api.put");
    assert_edge(&dag, "a.ts::run", "a.ts::store.inc");
    assert_edge(&dag, "a.ts::store.inc", "a.ts::store.log");
    assert_audited(
        "ts_object_literal_methods_are_reached_through_the_object",
        &files,
    );
}

/// TS-8: `super.m()` in an override of `m` is `non_virtual`: no recursive group of the
/// base and the override.
#[test]
fn ts_super_call_in_override_is_non_virtual() {
    let files = [(
        "a.ts",
        concat!(
            "export class Base { init(): void { console.log(\"base\"); } }\n",
            "export class Child extends Base { init(): void { super.init(); } }\n",
        ),
    )];
    let dag = build_calls_dag("ts_super_call_in_override_is_non_virtual", &files);
    assert_dispatch(
        &dag,
        "a.ts::Child.init",
        "a.ts::Base.init",
        DispatchKind::NonVirtual,
    );
    assert_dispatch(
        &dag,
        "a.ts::Base.init",
        "a.ts::Child.init",
        DispatchKind::Override,
    );
    assert!(
        dag.nodes.iter().all(|node| node.members.len() <= 1),
        "{:?}",
        dag.nodes
    );
}

/// TS-9: interface methods and abstract methods are declaration nodes; a call through the
/// interface binds to the declaration, which reaches the implementations by `override`.
#[test]
fn ts_interface_and_abstract_methods_are_declarations() {
    let files = [(
        "a.ts",
        concat!(
            "export interface Repo { find(id: string): string; }\n",
            "export abstract class Shape { abstract area(): number; }\n",
            "export class Sq extends Shape { area() { return 1; } }\n",
            "export class SqlRepo implements Repo { find(id: string) { return id; } }\n",
            "export function use(r: Repo, s: Shape) { r.find(\"x\"); s.area(); }\n",
        ),
    )];
    let dag = build_calls_dag("ts_interface_and_abstract_methods_are_declarations", &files);
    for id in ["a.ts::Repo.find", "a.ts::Shape.area"] {
        assert_eq!(
            uhdiff_test_harness::node(&dag, id).kind,
            uhdiff_report::DagNodeKind::Declaration,
            "{id}"
        );
    }
    assert_dispatch(&dag, "a.ts::use", "a.ts::Repo.find", DispatchKind::Direct);
    assert_dispatch(
        &dag,
        "a.ts::Repo.find",
        "a.ts::SqlRepo.find",
        DispatchKind::Override,
    );
    assert_dispatch(
        &dag,
        "a.ts::Shape.area",
        "a.ts::Sq.area",
        DispatchKind::Override,
    );
}

/// TS-10: a literal index of an array (`s[0].run()`) reads its element, never an `Array`
/// member called `0`; a heterogeneous tuple's index still reads that position's type.
#[test]
fn ts_literal_index_reads_the_element() {
    let files = [(
        "a.ts",
        concat!(
            "export class Svc { run() { return 1; } }\n",
            "export class Other { go() { return 2; } }\n",
            "export function a(s: Svc[]) { s[0].run(); }\n",
            "export function b(s: Array<Svc>) { s[0].run(); }\n",
            "export function c(t: [Svc, Other]) { t[1].go(); }\n",
        ),
    )];
    let dag = build_calls_dag("ts_literal_index_reads_the_element", &files);
    assert_edge(&dag, "a.ts::a", "a.ts::Svc.run");
    assert_edge(&dag, "a.ts::b", "a.ts::Svc.run");
    assert_edge(&dag, "a.ts::c", "a.ts::Other.go");
    assert!(
        !dag.edges.iter().any(|edge| edge.to.contains("Array.0")),
        "{:?}",
        dag.edges
    );
}

/// TS-12: `CommonJS` `exports.f =`, `module.exports.f =` and `module.exports = function`
/// export under the plain name; `require` of the module reaches them.
#[test]
fn ts_commonjs_exports_are_reached_through_require() {
    let files = [
        (
            "util2.js",
            concat!(
                "exports.slug = function (s) { return s; };\n",
                "exports.trim = (s) => s;\n",
                "module.exports.upper = function upper(s) { return s; };\n",
            ),
        ),
        (
            "single.js",
            "module.exports = function build(x) { return x; };\n",
        ),
        (
            "main.js",
            concat!(
                "const u2 = require(\"./util2.js\");\n",
                "const build = require(\"./single\");\n",
                "function main() { u2.slug(\"c\"); u2.trim(\"d\"); u2.upper(\"e\"); build(1); }\n",
                "module.exports = { main };\n",
            ),
        ),
    ];
    let dag = build_calls_dag("ts_commonjs_exports_are_reached_through_require", &files);
    assert_edge(&dag, "main.js::main", "util2.js::slug");
    assert_edge(&dag, "main.js::main", "util2.js::trim");
    assert_edge(&dag, "main.js::main", "util2.js::upper");
    assert_edge(&dag, "main.js::main", "single.js::build");
    assert!(
        !dag.nodes.iter().any(|node| node.id.contains("exports")),
        "{:?}",
        dag.nodes
    );
}

/// TS-13: a local `export { foo as bar, K as Klass }` exports `foo` and the class `K`
/// under the aliases.
#[test]
fn ts_local_aliased_exports_reach_the_target() {
    let files = [
        (
            "lib.ts",
            concat!(
                "function foo() { return 1; }\n",
                "class K { static make() { return 1; } }\n",
                "export { foo as bar, K as Klass };\n",
            ),
        ),
        (
            "main.ts",
            "import { bar, Klass } from \"./lib\";\nexport function run() { bar(); Klass.make(); }\n",
        ),
    ];
    let dag = build_calls_dag("ts_local_aliased_exports_reach_the_target", &files);
    assert_edge(&dag, "main.ts::run", "lib.ts::foo");
    assert_edge(&dag, "main.ts::run", "lib.ts::K.make");
    assert_audited("ts_local_aliased_exports_reach_the_target", &files);
}

/// TS-14 / PIPE-10: an instance field initializer runs in the constructor (synthesized when
/// the class declares none); static initializers, `static {}` blocks and decorators run when
/// the class is defined (`module_init`); a decorated method's span covers its decorators.
#[test]
fn ts_class_initializers_and_decorators_have_callers() {
    let files = [(
        "a.ts",
        concat!(
            "function makeCache() { return 1; }\n",
            "function defaultName() { return \"n\"; }\n",
            "function deco() { return (t: unknown) => t; }\n",
            "export class Svc {\n",
            "  private cache = makeCache();\n",
            "  static shared = makeCache();\n",
            "  @deco()\n",
            "  handle() { return 1; }\n",
            "  constructor(private name = defaultName()) {}\n",
            "  static { makeCache(); }\n",
            "}\n",
            "export class NoCtor { private cache = makeCache(); }\n",
        ),
    )];
    let dag = build_calls_dag("ts_class_initializers_and_decorators_have_callers", &files);
    assert_edge(&dag, "a.ts::Svc.constructor", "a.ts::makeCache");
    assert_edge(&dag, "a.ts::Svc.constructor", "a.ts::defaultName");
    assert_edge(&dag, "a.ts::NoCtor.constructor", "a.ts::makeCache");
    assert_edge(&dag, "a.ts::module-init", "a.ts::makeCache");
    assert_edge(&dag, "a.ts::module-init", "a.ts::deco");
    let handle = uhdiff_test_harness::node(&dag, "a.ts::Svc.handle");
    assert_eq!((handle.start_line, handle.end_line), (7, 8));
    assert_audited("ts_class_initializers_and_decorators_have_callers", &files);
}

/// TS-15: Node built-ins are the standard library with or without `node:`, under one id.
#[test]
fn ts_node_builtins_are_stdlib() {
    let files = [(
        "main.ts",
        concat!(
            "import fs from \"fs\";\n",
            "import { readFileSync } from \"node:fs\";\n",
            "import * as path from \"path\";\n",
            "import { readFile } from \"fs/promises\";\n",
            "import lodash from \"lodash\";\n",
            "export function main() {\n",
            "  fs.readFileSync(\"a\"); readFileSync(\"b\"); path.join(\"c\"); readFile(\"d\"); lodash.map([]);\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag("ts_node_builtins_are_stdlib", &files);
    let kind = |id: &str| {
        dag.external_boundaries
            .iter()
            .find(|ext| ext.id == id)
            .map(|ext| ext.kind)
    };
    assert_eq!(kind("ext::fs.readFileSync"), Some(ExternalKind::Stdlib));
    assert_eq!(kind("ext::path.join"), Some(ExternalKind::Stdlib));
    assert_eq!(
        kind("ext::fs/promises.readFile"),
        Some(ExternalKind::Stdlib)
    );
    assert_eq!(kind("ext::lodash.map"), Some(ExternalKind::Dependency));
    assert!(
        !dag.external_boundaries
            .iter()
            .any(|ext| ext.id.contains("node:")),
        "{:?}",
        dag.external_boundaries
    );
}

/// TS-16: a string-literal dynamic `import()` binds like a static import: the namespace
/// (`const m = await import(..)`) and destructured names.
#[test]
fn ts_dynamic_import_binds_the_module() {
    let files = [
        (
            "lib.ts",
            "export function lazy() { return 1; }\nexport function beta() { return 2; }\n",
        ),
        (
            "main.ts",
            concat!(
                "export async function main() {\n",
                "  const m = await import(\"./lib\");\n",
                "  m.lazy();\n",
                "  const { lazy } = await import(\"./lib\");\n",
                "  lazy();\n",
                "  const { beta: b } = await import(\"./lib\");\n",
                "  b();\n",
                "}\n",
            ),
        ),
    ];
    let dag = build_calls_dag("ts_dynamic_import_binds_the_module", &files);
    assert_edge(&dag, "main.ts::main", "lib.ts::lazy");
    assert_edge(&dag, "main.ts::main", "lib.ts::beta");
    assert_audited("ts_dynamic_import_binds_the_module", &files);
}

/// TS-11: `m.get(k)` on a `Map<K, V>` is a `V`, typed by that map's own declared type: a
/// field and a module constant of the same name with different value types never mix.
#[test]
fn ts_map_get_is_typed_by_its_own_map() {
    let files = [(
        "a.ts",
        concat!(
            "export class User { close() { return 1; } }\n",
            "export class Conn { close() { return 2; } }\n",
            "const items = new Map<string, User>();\n",
            "export class Pool {\n",
            "  private items: Map<string, Conn> = new Map();\n",
            "  drop(k: string) { this.items.get(k)!.close(); }\n",
            "}\n",
            "export function dropUser(k: string) { items.get(k)!.close(); }\n",
        ),
    )];
    let dag = build_calls_dag("ts_map_get_is_typed_by_its_own_map", &files);
    assert_edge(&dag, "a.ts::Pool.drop", "a.ts::Conn.close");
    assert_edge(&dag, "a.ts::dropUser", "a.ts::User.close");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "a.ts::Pool.drop", "a.ts::User.close");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "a.ts::dropUser", "a.ts::Conn.close");
}

/// TS-1: the locals of sibling top-level callbacks (`test("a", () => { const body = .. })`)
/// are `module_init`'s, each scoped to its own callback, never module globals that one
/// callback's declaration types in another.
#[test]
fn ts_module_level_callback_locals_stay_in_their_callback() {
    let files = [(
        "a.test.ts",
        concat!(
            "export class U { json() { return 1; } }\n",
            "export class V { json() { return 2; } }\n",
            "test(\"one\", () => { const body = new U(); body.json(); });\n",
            "test(\"two\", () => { const body = new V(); body.json(); });\n",
            "export function later() { return body.json(); }\n",
        ),
    )];
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "ts_module_level_callback_locals_stay_in_their_callback",
        &registry(),
        &files,
    );
    let lines = |to: &str| {
        dag.edges
            .iter()
            .find(|edge| edge.from == "a.test.ts::module-init" && edge.to == to)
            .map_or_else(Vec::new, |edge| edge.call_lines.clone())
    };
    assert_eq!(lines("a.test.ts::U.json"), [3]);
    assert_eq!(lines("a.test.ts::V.json"), [4]);
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "a.test.ts::later",
        "a.test.ts::U.json",
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "a.test.ts::later",
        "a.test.ts::V.json",
    );
}

/// Reasons of the unresolved calls of `dag` whose expression is `expression`.
fn unresolved_reasons<'dag>(dag: &'dag Dag, expression: &str) -> Vec<&'dag str> {
    dag.unresolved_internal
        .iter()
        .filter(|call| call.expression == expression)
        .map(|call| call.reason.as_str())
        .collect()
}

/// A parameter of a callback handed to an external call is supplied by that external code:
/// a method call on it is a step of an opaque external chain headed at the call (ava's
/// `t.is(..)`, express's `res.send(..)`), not an unresolved workspace call. A parameter of a
/// callback handed to a workspace function, and one of a library function that hands back an
/// input the walk cannot inspect (`each(untyped, q => ..)`), stay unresolved.
#[test]
fn ts_callback_parameters_of_external_calls_are_opaque() {
    let files = [(
        "a.ts",
        concat!(
            "import test from \"ava\";\n",
            "import express from \"express\";\n",
            "import thirdparty from \"thirdparty\";\n",
            "export class Pet { feed() {} }\n",
            "const app = express();\n",
            "test(\"x\", async (t) => { t.is(1, 1); t.context.server.close(); });\n",
            "app.get(\"/\", (req, res) => res.send(\"x\"));\n",
            "export function flows(untyped) {\n",
            "  thirdparty.run((ctx) => ctx.feed());\n",
            "  thirdparty.each(untyped, (q) => q.feed());\n",
            "  window.addEventListener(\"x\", (e) => e.preventDefault());\n",
            "}\n",
            "export function own(cb) { cb(1); }\n",
            "export function hosts() { own((v) => v.feed()); }\n",
        ),
    )];
    let dag = build_calls_dag(
        "ts_callback_parameters_of_external_calls_are_opaque",
        &files,
    );
    let opaque = |expression: &str, head: &str, kind: ExternalKind| {
        uhdiff_test_harness::assert_opaque_chain(&dag, "a.ts", expression, head, kind);
    };
    opaque("t.is()", "ext::ava.test", ExternalKind::Dependency);
    opaque(
        "t.context.server.close()",
        "ext::ava.test",
        ExternalKind::Dependency,
    );
    opaque(
        "res.send()",
        "ext::express.express",
        ExternalKind::Dependency,
    );
    opaque(
        "ctx.feed()",
        "ext::thirdparty.run",
        ExternalKind::Dependency,
    );
    // The standard library hands most callbacks what it was given (a collection's elements),
    // so a parameter it supplies is no opaque value: the adapter's tables are what type it.
    // A listener of an event target is handed an `Event`.
    uhdiff_test_harness::assert_not_unresolved(&dag, "a.ts", "e.preventDefault()");
    uhdiff_test_harness::assert_no_opaque_chain(&dag, "a.ts", "e.preventDefault()");
    assert!(
        dag.edges
            .iter()
            .any(|edge| edge.from == "a.ts::flows" && edge.to == "ext::Event.preventDefault"),
        "{:?}",
        dag.edges
    );
    // Nothing of the workspace flowed into `thirdparty.run`: no edge by the method's name.
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "a.ts::flows", "a.ts::Pet.feed");
    assert_eq!(
        unresolved_reasons(&dag, "q.feed()"),
        ["unknown receiver type"]
    );
    assert_eq!(
        unresolved_reasons(&dag, "v.feed()"),
        ["unknown receiver type"]
    );
    uhdiff_test_harness::assert_no_opaque_chain(&dag, "a.ts", "q.feed()");
    uhdiff_test_harness::assert_no_opaque_chain(&dag, "a.ts", "v.feed()");
}

/// A bare name nothing declares, binds or imports is a global of the runtime or of a test
/// framework (`describe`, `it`, `expect`, `$`): calling it heads an opaque external chain
/// (no module can be named, so the head is no boundary id), and so does a chain through a
/// property of the global object the workspace does not declare. A property of the global
/// object the workspace declares is a workspace value, never a boundary named by the path.
#[test]
fn ts_undeclared_globals_head_opaque_chains() {
    let files = [
        (
            "a.ts",
            concat!(
                "import { helper } from \"./h\";\n",
                "describe(\"suite\", () => {\n",
                "  it(\"works\", (done) => {\n",
                "    expect(helper()).toBe(2);\n",
                "    done();\n",
                "  });\n",
                "});\n",
                "export function page() {\n",
                "  $.ajax(\"u\");\n",
                "  window.thing.run();\n",
                "  globalThis.helper();\n",
                "  window.addEventListener(\"x\", page);\n",
                "  class Local { run() {} }\n",
                "  new Local().run();\n",
                "  let resolve;\n",
                "  resolve = page;\n",
                "  resolve();\n",
                "  try { page(); } catch (err) { err.report(); }\n",
                "}\n",
            ),
        ),
        ("h.ts", "export function helper() { return 2; }\n"),
    ];
    let dag = build_calls_dag("ts_undeclared_globals_head_opaque_chains", &files);
    let opaque = |expression: &str, head: &str, kind: ExternalKind| {
        uhdiff_test_harness::assert_opaque_chain(&dag, "a.ts", expression, head, kind);
    };
    opaque("describe()", "global `describe`", ExternalKind::Dependency);
    opaque("it()", "global `it`", ExternalKind::Dependency);
    opaque(
        "expect(helper()).toBe()",
        "global `expect`",
        ExternalKind::Dependency,
    );
    opaque("done()", "global `it`", ExternalKind::Dependency);
    opaque(
        "window.thing.run()",
        "global `window.thing`",
        ExternalKind::Stdlib,
    );
    // A name that is only read (`$.ajax(..)`, a `catch` parameter) or assigned somewhere in
    // the file is not taken for a global: it may be a local.
    assert_eq!(
        unresolved_reasons(&dag, "$.ajax()"),
        ["unknown receiver type"]
    );
    assert_eq!(
        unresolved_reasons(&dag, "err.report()"),
        ["unknown receiver type"]
    );
    uhdiff_test_harness::assert_no_opaque_chain(&dag, "a.ts", "resolve()");
    // The argument of the global's call is still the workspace's.
    assert_edge(&dag, "a.ts::module-init", "h.ts::helper");
    assert_eq!(
        unresolved_reasons(&dag, "globalThis.helper()"),
        ["property of the global object the workspace declares"]
    );
    // A member of the global object itself keeps its boundary.
    assert!(
        dag.edges
            .iter()
            .any(|edge| edge.from == "a.ts::page" && edge.to == "ext::window.addEventListener"),
        "{:?}",
        dag.edges
    );
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to.starts_with("ext::window.thing")
                || edge.to.starts_with("ext::globalThis")),
        "{:?}",
        dag.edges
    );
    // A class declared within a function is not indexed: calling it is not known external.
    uhdiff_test_harness::assert_no_opaque_chain(&dag, "a.ts", "Local()");
}

/// ky's shape: the default export is a value a factory returns (`const ky = createInstance();
/// export default ky;`), the factory returning a nested arrow it decorated with members
/// (`ky.create = ..`). Calling the export bare runs the nested arrow, in its own module and
/// through a `.js` specifier naming the `.ts` source from another; what the call returns is
/// what the arrow is declared to return.
#[test]
fn ts_default_export_of_factory_result_is_called_bare() {
    let files = [
        (
            "source/index.ts",
            concat!(
                "export interface RP { json(): number; }\n",
                "export type Inst = { (u: string): RP; create: (d?: number) => Inst };\n",
                "const createRequest = (u: string): RP => ({ json: () => 1 });\n",
                "const createInstance = (defaults?: number): Inst => {\n",
                "  const ky: any = (u: string) => createRequest(u);\n",
                "  ky.create = (d?: number) => createInstance(d);\n",
                "  return ky as Inst;\n",
                "};\n",
                "const ky = createInstance();\n",
                "export default ky;\n",
                "export function helper() { return ky(\"x\"); }\n",
            ),
        ),
        (
            "app/main.ts",
            concat!(
                "import ky from \"../source/index.js\";\n",
                "export function t1() { ky(\"a\"); }\n",
                "export function t2(other: () => void) { other(); }\n",
            ),
        ),
    ];
    let dag = build_calls_dag("ts_default_export_of_factory_result_is_called_bare", &files);
    assert_edge(
        &dag,
        "source/index.ts::helper",
        "source/index.ts::createInstance.ky",
    );
    assert_edge(
        &dag,
        "app/main.ts::t1",
        "source/index.ts::createInstance.ky",
    );
    assert_edge(
        &dag,
        "source/index.ts::createInstance.ky",
        "source/index.ts::createRequest",
    );
    // A parameter called bare is still a call through a function-typed value.
    assert_no_certain_edge(
        &dag,
        "app/main.ts::t2",
        "source/index.ts::createInstance.ky",
    );
}

/// A function stored on a member of a module-level name (`f.create = () => ..`) is a member
/// function of that name: `f.create()` calls it in its module and, when `f` is exported, from
/// a module importing `f`. A member of a name the module does not export is not reachable
/// from elsewhere.
#[test]
fn ts_member_assigned_functions_resolve_across_modules() {
    let files = [
        (
            "a.ts",
            concat!(
                "function g() { return 1; }\n",
                "export function f(x: number) { return x; }\n",
                "f.create = (n: number) => g();\n",
                "f.extend = function (n: number) { return g(); };\n",
                "const hidden = {};\n",
                "hidden.run = () => g();\n",
                "export function use() { f.create(1); f.extend(2); }\n",
            ),
        ),
        (
            "b.ts",
            concat!(
                "import { f } from \"./a\";\n",
                "export function use2() { f.create(1); }\n",
            ),
        ),
    ];
    let dag = build_calls_dag(
        "ts_member_assigned_functions_resolve_across_modules",
        &files,
    );
    assert_edge(&dag, "a.ts::use", "a.ts::f.create");
    assert_edge(&dag, "a.ts::use", "a.ts::f.extend");
    assert_edge(&dag, "b.ts::use2", "a.ts::f.create");
    assert_edge(&dag, "a.ts::f.create", "a.ts::g");
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "b.ts::use2", "a.ts::f.extend");
}

/// An object-literal method's parameters are its own: `request` of `fetch(request: Request)`
/// shadows an outer `request` of another type, so its chain is typed by its own annotation.
#[test]
fn ts_object_literal_method_parameters_shadow_outer_names() {
    let files = [(
        "a.ts",
        concat!(
            "function run(o: any): Promise<string> { return Promise.resolve(\"\"); }\n",
            "export async function t() {\n",
            "  const request = run({\n",
            "    async fetch(request: Request) {\n",
            "      request.signal.addEventListener(\"abort\", () => {});\n",
            "      return new Response(\"ok\");\n",
            "    },\n",
            "  });\n",
            "  await request;\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag(
        "ts_object_literal_method_parameters_shadow_outer_names",
        &files,
    );
    assert!(
        dag.edges
            .iter()
            .any(|edge| edge.to == "ext::AbortSignal.addEventListener"),
        "{:?}",
        dag.edges
    );
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to.starts_with("ext::Promise.signal")),
        "{:?}",
        dag.edges
    );
}

/// What the ECMAScript, DOM and Node.js standard libraries return types the next step of a
/// chain: `document.getElementById(..)` is an `HTMLElement`, `querySelector` an `Element`,
/// `Object.keys` and `Array.from` arrays, `fetch` and `.then` promises, `fs.statSync` an
/// `fs.Stats`, `new URL(..).searchParams` a `URLSearchParams`. A call the table has no row
/// for keeps its opaque chain.
#[test]
fn ts_standard_library_returns_type_chains() {
    let files = [(
        "a.js",
        concat!(
            "import fs from \"fs\";\n",
            "export function f() {\n",
            "  document.getElementById(\"x\").addEventListener(\"click\", () => {});\n",
            "  document.querySelector(\".a\").closest(\"b\");\n",
            "  fetch(\"u\").then(() => 1);\n",
            "  fs.statSync(\"a\").isDirectory();\n",
            "  Array.from([1]).map((x) => x).join(\",\");\n",
            "  Object.keys({}).forEach((k) => k);\n",
            "  const u = new URL(\"http://x\"); u.searchParams.getAll(\"a\");\n",
            "  Promise.withResolvers().promise.then(() => 1);\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag("ts_standard_library_returns_type_chains", &files);
    for to in [
        "ext::HTMLElement.addEventListener",
        "ext::Element.closest",
        "ext::Promise.then",
        "ext::fs.Stats.isDirectory",
        "ext::Array.map",
        "ext::Array.join",
        "ext::Array.forEach",
        "ext::URLSearchParams.getAll",
    ] {
        assert!(
            dag.edges
                .iter()
                .any(|edge| edge.from == "a.js::f" && edge.to == to),
            "missing {to}: {:?}",
            dag.edges
        );
    }
}

/// A lambda passed for a parameter written as a function type gets that type's parameter
/// types, after the call's other arguments fix the callee's type parameters
/// (`each<T>(xs: T[], f: (x: T) => void)` with a `Pet[]`); a listener of a DOM event target
/// gets an `Event`.
#[test]
fn ts_callback_parameters_take_the_callee_signature() {
    let files = [(
        "a.ts",
        concat!(
            "export class Pet { feed() {} }\n",
            "export function own(cb: (p: Pet) => void) { cb(new Pet()); }\n",
            "export function each<T>(xs: T[], f: (x: T) => void) { xs.forEach(f); }\n",
            "export function loose(cb: (p: any) => void) { cb(1); }\n",
            "export function hosts(pets: Pet[]) {\n",
            "  own((v) => v.feed());\n",
            "  each(pets, (p) => p.feed());\n",
            "  loose((q) => q.feed());\n",
            "  window.addEventListener(\"click\", (e) => e.preventDefault());\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag("ts_callback_parameters_take_the_callee_signature", &files);
    uhdiff_test_harness::assert_not_unresolved(&dag, "a.ts", "v.feed()");
    uhdiff_test_harness::assert_not_unresolved(&dag, "a.ts", "p.feed()");
    assert_edge(&dag, "a.ts::hosts", "a.ts::Pet.feed");
    assert_eq!(
        unresolved_reasons(&dag, "q.feed()"),
        ["unknown receiver type"]
    );
    assert!(
        dag.edges
            .iter()
            .any(|edge| edge.to == "ext::Event.preventDefault"),
        "{:?}",
        dag.edges
    );
}

/// A bare specifier a workspace manifest maps (tsconfig `paths` through JSONC, a pnpm
/// workspace package through `exports` conditions and `./*` patterns to the `src/` twin of
/// its build output, a `#` subpath import) binds the workspace file as a relative import
/// does, default import included. A mapping that names no file is unresolved naming the
/// mapping; a package of no workspace stays a library boundary.
#[test]
fn ts_manifest_mapped_specifiers_bind_workspace_files() {
    let files = [
        ("pnpm-workspace.yaml", "packages:\n  - 'packages/*'\n"),
        (
            "package.json",
            "{ \"name\": \"root\", \"private\": true }\n",
        ),
        (
            "tsconfig.json",
            "{\n  // shared\n  \"compilerOptions\": { \"baseUrl\": \".\", \"paths\": { \"@app/*\": [\"packages/app/src/*\"], } },\n}\n",
        ),
        (
            "packages/core/package.json",
            "{ \"name\": \"@x/core\", \"exports\": { \".\": { \"types\": \"./dist/index.d.ts\", \"import\": \"./dist/index.mjs\" }, \"./sub/*\": \"./dist/sub/*.js\" }, \"imports\": { \"#int/*\": \"./src/internal/*.ts\" } }\n",
        ),
        (
            "packages/core/src/index.ts",
            concat!(
                "import { secret } from '#int/hidden'\n",
                "export function core(): number { return secret() }\n",
                "const impl = (n: number) => n\n",
                "export const aliased = impl as unknown as (n: number) => number\n",
                "export default function main() { return 1 }\n",
            ),
        ),
        (
            "packages/core/src/internal/hidden.ts",
            "export function secret(): number { return 2 }\n",
        ),
        (
            "packages/core/src/sub/deep.ts",
            "export function deep(): number { return 3 }\n",
        ),
        ("packages/app/package.json", "{ \"name\": \"@x/app\" }\n"),
        (
            "packages/app/src/helpers.ts",
            "export function help(): number { return 4 }\n",
        ),
        (
            "packages/app/src/main.ts",
            concat!(
                "import main, { core, aliased } from '@x/core'\n",
                "import { deep } from '@x/core/sub/deep'\n",
                "import { help } from '@app/helpers'\n",
                "import { gone } from '@app/missing'\n",
                "import React, { useState } from 'react'\n",
                "main()\n",
                "core()\n",
                "aliased(1)\n",
                "deep()\n",
                "help()\n",
                "gone()\n",
                "useState()\n",
                "React.createElement()\n",
            ),
        ),
    ];
    let dag = build_calls_dag("ts_manifest_mapped_specifiers_bind_workspace_files", &files);
    let init = "packages/app/src/main.ts::module-init";
    assert_edge(&dag, init, "packages/core/src/index.ts::main");
    assert_edge(&dag, init, "packages/core/src/index.ts::core");
    assert_edge(&dag, init, "packages/core/src/index.ts::impl");
    assert_edge(&dag, init, "packages/core/src/sub/deep.ts::deep");
    assert_edge(&dag, init, "packages/app/src/helpers.ts::help");
    assert_edge(
        &dag,
        "packages/core/src/index.ts::core",
        "packages/core/src/internal/hidden.ts::secret",
    );
    assert_eq!(
        unresolved_reasons(&dag, "gone()"),
        ["import mapped by tsconfig.json \"paths\" \"@app/*\" names no workspace file"]
    );
    // Not a workspace package: the library boundary, the default import its module object.
    assert_edge(&dag, init, "ext::react.useState");
    assert_edge(&dag, init, "ext::react.createElement");
    assert!(
        !dag.edges.iter().any(|edge| edge.to.starts_with("ext::@x/")),
        "{:?}",
        dag.edges
    );
}

/// An index read of a library collection is one of its elements (`querySelectorAll(..)[i]`
/// an `Element`), never the collection: an untyped array's element has no type, so no id is
/// made up for it. The value a promise hands `then`, the values a `Map` hands `forEach`
/// and the element `reduce` hands its callback are typed from the receiver.
#[test]
fn ts_collection_reads_and_callbacks_take_element_types() {
    let files = [(
        "a.ts",
        concat!(
            "export class Pet { feed(): void {} }\n",
            "export function load(): Promise<Pet> { return Promise.resolve(new Pet()) }\n",
            "export function run(pets: Pet[], byName: Map<string, Pet>) {\n",
            "  load().then((v) => v.feed());\n",
            "  byName.forEach((w, k) => w.feed());\n",
            "  pets.reduce((acc, q) => { q.feed(); return acc; }, 0);\n",
            "}\n",
            "export function dom() {\n",
            "  const nodes = document.querySelectorAll(\".x\");\n",
            "  for (let i = 0; i < nodes.length; i++) { nodes[i].classList.remove(\"a\"); nodes[i].setAttribute(\"b\", \"c\"); }\n",
            "  document.getElementsByClassName(\"k\")[0].remove();\n",
            "  const els = Array.from(nodes);\n",
            "  els[0].click();\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag(
        "ts_collection_reads_and_callbacks_take_element_types",
        &files,
    );
    for expression in ["v.feed()", "w.feed()", "q.feed()"] {
        uhdiff_test_harness::assert_not_unresolved(&dag, "a.ts", expression);
    }
    assert_edge(&dag, "a.ts::run", "a.ts::Pet.feed");
    assert_edge(&dag, "a.ts::dom", "ext::Element.setAttribute");
    assert_edge(&dag, "a.ts::dom", "ext::Element.remove");
    assert!(
        !dag.edges
            .iter()
            .any(
                |edge| edge.to.starts_with("ext::NodeList.") && edge.to != "ext::NodeList.length"
                    || edge.to.starts_with("ext::HTMLCollection.")
                    || edge.to == "ext::Array.click"
            ),
        "{:?}",
        dag.edges
    );
}

/// A declaration file beside its module (`lib.d.ts` beside `lib.ts`, `util.d.ts` beside
/// `util.js`) only describes it: none of its declarations is a node, and calls reach the
/// module's own functions. A declaration file with no module beside it keeps its own.
#[test]
fn ts_declaration_files_beside_their_module_add_no_nodes() {
    let files = [
        (
            "lib.ts",
            "export function make(n: number): number { return n }\nexport interface Shape { area(): number }\n",
        ),
        (
            "lib.d.ts",
            "export declare function make(n: number): number;\nexport interface Shape { area(): number }\n",
        ),
        ("util.js", "export function helper() { return 1 }\n"),
        (
            "util.d.ts",
            "export function helper(): number;\nexport interface Tool { use(): void }\n",
        ),
        ("alone.d.ts", "export interface Lone { go(): void }\n"),
        (
            "app.ts",
            concat!(
                "import { make } from './lib'\n",
                "import { helper } from './util'\n",
                "import type { Lone } from './alone'\n",
                "export function run(l: Lone) { make(1); helper(); l.go() }\n",
            ),
        ),
    ];
    let dag = build_calls_dag(
        "ts_declaration_files_beside_their_module_add_no_nodes",
        &files,
    );
    assert_edge(&dag, "app.ts::run", "lib.ts::make");
    assert_edge(&dag, "app.ts::run", "util.js::helper");
    assert!(
        !dag.nodes
            .iter()
            .any(|node| node.id.starts_with("lib.d.ts::") || node.id.starts_with("util.d.ts::")),
        "{:?}",
        dag.nodes.iter().map(|node| &node.id).collect::<Vec<_>>()
    );
    assert!(
        dag.nodes
            .iter()
            .any(|node| node.id == "alone.d.ts::Lone.go"),
        "{:?}",
        dag.nodes.iter().map(|node| &node.id).collect::<Vec<_>>()
    );
}

/// What a script publishes on the global object (`window.X =`, `globalThis.X =`, `self.X =`,
/// a UMD wrapper's `root.X = factory()` / `module.exports = factory()`) is the workspace
/// member `window.X.m()`, `globalThis.X.m()` and bare `X.m()` reach. A local of that name
/// shadows the global; a global no script declares is no workspace member.
#[test]
fn ts_workspace_globals_resolve_to_their_definitions() {
    let files = [
        (
            "umd.js",
            concat!(
                "((root, factory) => {\n",
                "  if (typeof module === \"object\" && module.exports) {\n",
                "    module.exports = factory();\n",
                "  } else {\n",
                "    root.UhModel = factory();\n",
                "  }\n",
                "})(typeof self !== \"undefined\" ? self : this, () => {\n",
                "  function build(x) { return helper(x); }\n",
                "  function helper(x) { return x; }\n",
                "  function other() { return 1; }\n",
                "  return { build, renamed: other, inline() { return 2; } };\n",
                "});\n",
            ),
        ),
        (
            "cjs.js",
            "const M = require(\"./umd\");\nfunction main() {\n  M.build(1);\n  M.renamed();\n  M.inline();\n}\n",
        ),
        (
            "web.js",
            concat!(
                "(function () {\n",
                "  const G = window.UhModel;\n",
                "  function go() { G.build(1); G.renamed(); window.UhModel.inline(); UhModel.build(2); }\n",
                "  go();\n",
                "})();\n",
            ),
        ),
        (
            "glob.js",
            concat!(
                "function helper() { return 3; }\n",
                "const store = { get() { return 1; } };\n",
                "window.Glob2 = { helper2() { return helper(); } };\n",
                "globalThis.Store = store;\n",
                "self.track = function track(e) { return e; };\n",
            ),
        ),
        (
            "useglob.js",
            concat!(
                "function run() {\n",
                "  globalThis.Glob2.helper2();\n",
                "  Glob2.helper2();\n",
                "  window.Store.get();\n",
                "  Store.get();\n",
                "  track(\"x\");\n",
                "}\n",
                "function shadowed(Store) {\n",
                "  Store.get();\n",
                "  window.Nobody.go();\n",
                "}\n",
            ),
        ),
    ];
    let dag = build_calls_dag("ts_workspace_globals_resolve_to_their_definitions", &files);
    for from in ["cjs.js::main", "web.js::go"] {
        assert_edge(&dag, from, "umd.js::build");
        assert_edge(&dag, from, "umd.js::other");
        assert_edge(&dag, from, "umd.js::inline");
    }
    assert_edge(&dag, "useglob.js::run", "glob.js::Glob2.helper2");
    assert_edge(&dag, "useglob.js::run", "glob.js::store.get");
    assert_edge(&dag, "useglob.js::run", "glob.js::track");
    assert_no_certain_edge(&dag, "useglob.js::shadowed", "glob.js::store.get");
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.from == "useglob.js::shadowed" && !edge.to.starts_with("ext::")),
        "{:?}",
        dag.edges
    );
}

/// TS4-1: Nested array type arguments (`Box<Todo[]>`, `Box<Item[]>`, `Box<readonly Todo[]>`)
/// and generic `identity<Todo[]>()` classify as `Array`, never inventing `Todo.filter` /
/// `Item.filter`.
#[test]
fn ts_generic_array_type_args_and_returns_classify_as_array() {
    let files = [(
        "a.ts",
        concat!(
            "interface Todo { id: number; }\n",
            "class Item { id = 1; }\n",
            "class Box<T> { value!: T; }\n",
            "function identity<T>(x: T): T { return x; }\n",
            "export function run(b: Box<Todo[]>, bi: Box<Item[]>, br: Box<readonly Todo[]>, ts: Todo[]) {\n",
            "  const xs = b.value;\n",
            "  xs.filter((x) => x.id > 0);\n",
            "  bi.value.filter((i) => i.id > 0);\n",
            "  br.value.filter((r) => r.id > 0);\n",
            "  identity<Todo[]>(ts).filter((x) => x.id > 0);\n",
            "  identity(ts).filter((x) => x.id > 0);\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag(
        "ts_generic_array_type_args_and_returns_classify_as_array",
        &files,
    );
    uhdiff_test_harness::assert_external_edge(&dag, "a.ts::run", "Array.filter");
    uhdiff_test_harness::assert_not_unresolved(&dag, "a.ts", "xs.filter((x) => x.id > 0)");
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to.contains("Todo.filter") || edge.to.contains("Item.filter")),
        "{:?}",
        dag.edges
    );
}

/// TS4-R1: Overloaded call signatures on `as Type` (`type Create = { <T>(init): ...; <T>(): ... }`)
/// widen arity so 0-arg curried and 1-arg direct calls emit zero overload arity errors and link
/// through `create`, `impl`, and the curried `s2()` return callable (`impl.useStore`).
#[test]
fn ts_curried_overloaded_call_signature_aliases_resolve() {
    let files = [(
        "a.ts",
        concat!(
            "type Create = {\n",
            "  <T>(init: () => T): () => T;\n",
            "  <T>(): (init: () => T) => () => T;\n",
            "};\n",
            "const impl = <T>(init: () => T) => {\n",
            "  function useStore() {\n",
            "    return init();\n",
            "  }\n",
            "  return useStore;\n",
            "};\n",
            "export const create = (<T>(init: (() => T) | undefined) =>\n",
            "  init ? impl(init) : impl) as Create;\n",
            "export function runDirect() {\n",
            "  const s1 = create(() => ({ a: 1 }));\n",
            "  s1();\n",
            "}\n",
            "export function runCurried() {\n",
            "  const s2 = create<{ a: number }>()(() => ({ a: 1 }));\n",
            "  s2();\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag(
        "ts_curried_overloaded_call_signature_aliases_resolve",
        &files,
    );
    assert_edge(&dag, "a.ts::runDirect", "a.ts::create");
    assert_edge(&dag, "a.ts::runDirect", "a.ts::impl.useStore");
    assert_edge(&dag, "a.ts::runCurried", "a.ts::create");
    assert_edge(&dag, "a.ts::runCurried", "a.ts::impl");
    assert_edge(&dag, "a.ts::runCurried", "a.ts::impl.useStore");
    uhdiff_test_harness::assert_not_unresolved(&dag, "a.ts", "s2()");
    assert!(
        !dag.unresolved_internal
            .iter()
            .any(|item| item.expression == "s2()" || item.reason.contains("no overload accepts")),
        "{:?}",
        dag.unresolved_internal
    );
}

/// TS4-4: Indexed access on a mapped type (`type EventMap = { [K in keyof Events]: Set<Events[K]> }`
/// and generic `type BoxMap<E> = { [K in keyof E]: Set<E[K]> }`) resolves to `Set` instead of
/// synthesizing `ext::iface::*::EventMap.*` or `ext::iface::*::BoxMap.*`.
#[test]
fn ts_mapped_type_index_access_resolves_collection_value() {
    let files = [(
        "a.ts",
        concat!(
            "interface Events { ready: () => void; }\n",
            "type EventMap = { [K in keyof Events]: Set<Events[K]> };\n",
            "type BoxMap<E> = { [K in keyof E]: Set<E[K]> };\n",
            "export class Bus {\n",
            "  protected listeners: EventMap = {} as EventMap;\n",
            "  emit(ev: keyof Events, fn: () => void) {\n",
            "    const s = this.listeners[ev];\n",
            "    s.add(fn);\n",
            "    s.forEach((cb) => cb);\n",
            "    this.listeners[ev].has(fn);\n",
            "  }\n",
            "}\n",
            "export class GenericBus {\n",
            "  protected listeners: BoxMap<Events> = {} as BoxMap<Events>;\n",
            "  emit(ev: keyof Events, fn: () => void) {\n",
            "    const s = this.listeners[ev];\n",
            "    s.add(fn);\n",
            "    s.forEach((cb) => cb);\n",
            "    this.listeners[ev].has(fn);\n",
            "  }\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag(
        "ts_mapped_type_index_access_resolves_collection_value",
        &files,
    );
    for from in ["a.ts::Bus.emit", "a.ts::GenericBus.emit"] {
        uhdiff_test_harness::assert_external_edge(&dag, from, "Set.add");
        uhdiff_test_harness::assert_external_edge(&dag, from, "Set.forEach");
        uhdiff_test_harness::assert_external_edge(&dag, from, "Set.has");
    }
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to.contains("EventMap.") || edge.to.contains("BoxMap.")),
        "{:?}",
        dag.edges
    );
    assert_audited(
        "ts_mapped_type_index_access_resolves_collection_value",
        &files,
    );
}

/// Known #1 (Section B.3 + C.5): Lone ambient `.d.ts` (`globals.d.ts`) and module global augmentation
/// (`aug.d.ts` with `export {}; declare global { interface Window ... }`) emit no declaration
/// nodes while keeping module `.d.ts` interface declarations (`alone.d.ts`).
#[test]
fn ts_module_global_augmentation_emits_no_declaration_nodes() {
    let files = [
        (
            "globals.d.ts",
            "interface Window {\n  uhTrack(s: string): void;\n}\ndeclare function track(s: string): void;\n",
        ),
        (
            "aug.d.ts",
            "export {};\ndeclare global {\n  interface Window { extraTrack(): void; }\n}\n",
        ),
        ("alone.d.ts", "export interface Lone { go(): void }\n"),
        (
            "app.ts",
            "import type { Lone } from './alone';\nexport function run(l: Lone) { l.go(); }\n",
        ),
    ];
    let dag = build_calls_dag(
        "ts_module_global_augmentation_emits_no_declaration_nodes",
        &files,
    );
    assert!(
        !dag.nodes
            .iter()
            .any(|node| node.id.starts_with("globals.d.ts::") || node.id.starts_with("aug.d.ts::")),
        "{:?}",
        dag.nodes.iter().map(|node| &node.id).collect::<Vec<_>>()
    );
    assert!(
        dag.nodes
            .iter()
            .any(|node| node.id == "alone.d.ts::Lone.go"),
        "{:?}",
        dag.nodes.iter().map(|node| &node.id).collect::<Vec<_>>()
    );
}

/// Known #3: `X.prototype.m = function` attaches `m` to `X` (synthesizing `TypeDecl` for ES5
/// constructor functions), binds `this: X` inside non-arrow functions, and leaves arrow
/// `this` lexical.
#[test]
fn ts_prototype_methods_attach_to_class_and_constructor_function() {
    let files = [(
        "a.ts",
        concat!(
            "function Widget() { this.ready(); }\n",
            "Widget.prototype.ready = function () {};\n",
            "Widget.prototype.render = function () { return this.ready(); };\n",
            "Widget.prototype.arrow = () => 1;\n",
            "class Signal { value() {} }\n",
            "Signal.prototype.peek = function () { return this.value(); };\n",
            "export function main() {\n",
            "  const w = new Widget();\n",
            "  w.render();\n",
            "  w.arrow();\n",
            "  const s = new Signal();\n",
            "  s.peek();\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag(
        "ts_prototype_methods_attach_to_class_and_constructor_function",
        &files,
    );
    assert_edge(&dag, "a.ts::Widget", "a.ts::Widget.ready");
    assert_edge(&dag, "a.ts::Widget.render", "a.ts::Widget.ready");
    assert_edge(&dag, "a.ts::Signal.peek", "a.ts::Signal.value");
    assert_edge(&dag, "a.ts::main", "a.ts::Widget");
    assert_edge(&dag, "a.ts::main", "a.ts::Widget.render");
    assert_edge(&dag, "a.ts::main", "a.ts::Widget.arrow");
    assert_edge(&dag, "a.ts::main", "a.ts::Signal.peek");
    assert!(
        !dag.nodes
            .iter()
            .any(|node| node.id.contains("Widget.prototype.")
                || node.id.contains("Signal.prototype.")),
        "{:?}",
        dag.nodes.iter().map(|node| &node.id).collect::<Vec<_>>()
    );
}

/// Known #2: `Object.values(rec)` and `Object.entries(rec)` type `for..of` loops and
/// `.forEach` callbacks (including `([, p])` array-pattern destructuring) across
/// `Record<string, Pet>`, `{ [k: string]: Pet }`, and `Map<string, Pet>`.
#[test]
fn ts_object_values_and_entries_type_loops_and_callbacks() {
    let files = [(
        "a.ts",
        concat!(
            "export class Pet { feed(): void {} }\n",
            "type IndexMap = { [k: string]: Pet };\n",
            "export function run(idx: IndexMap, map: Map<string, Pet>) {\n",
            "  for (const p of Object.values(idx)) { p.feed(); }\n",
            "  for (const [k, p] of Object.entries(idx)) { p.feed(); }\n",
            "  Object.values(idx).forEach((p) => p.feed());\n",
            "  Object.entries(idx).forEach(([, p]) => p.feed());\n",
            "  for (const p of Object.values(map)) { p.feed(); }\n",
            "  for (const [k, p] of Object.entries(map)) { p.feed(); }\n",
            "  Object.values(map).forEach((p) => p.feed());\n",
            "  Object.entries(map).forEach(([, p]) => p.feed());\n",
            "}\n",
            "export function runRecord(rec: Record<string, Pet>) {\n",
            "  for (const p of Object.values(rec)) { p.feed(); }\n",
            "  for (const [k, p] of Object.entries(rec)) { p.feed(); }\n",
            "  Object.values(rec).forEach((p) => p.feed());\n",
            "  Object.entries(rec).forEach(([, p]) => p.feed());\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag(
        "ts_object_values_and_entries_type_loops_and_callbacks",
        &files,
    );
    assert_edge(&dag, "a.ts::run", "a.ts::Pet.feed");
    assert_edge(&dag, "a.ts::runRecord", "a.ts::Pet.feed");
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
    assert_audited(
        "ts_object_values_and_entries_type_loops_and_callbacks",
        &files,
    );
}

/// TS4-2 + TS4-3: Workspace manifest resolution prefers `src/` over existing `dist/`
/// outputs on disk, and cross-package `tsconfig.json` `paths` pointing to `../core/dist/*`
/// resolve directly to `packages/core/src/*` without double-prefixing.
#[test]
fn ts_manifest_prefers_source_over_existing_dist_and_cross_package_paths() {
    let files = [
        ("pnpm-workspace.yaml", "packages:\n  - 'packages/*'\n"),
        (
            "package.json",
            "{ \"name\": \"root\", \"private\": true }\n",
        ),
        (
            "packages/core/package.json",
            "{ \"name\": \"@x/core\", \"exports\": { \".\": { \"types\": \"./dist/index.d.ts\", \"import\": \"./dist/index.mjs\" } } }\n",
        ),
        (
            "packages/core/dist/index.js",
            "export function core() { return 0; }\n",
        ),
        (
            "packages/core/dist/index.mjs",
            "export function core() { return 0; }\n",
        ),
        (
            "packages/core/dist/index.d.ts",
            "export declare function core(): number;\n",
        ),
        (
            "packages/core/src/index.ts",
            "export function core(): number { return 1; }\n",
        ),
        (
            "packages/core/dist/util.js",
            "export function helper() { return 0; }\n",
        ),
        (
            "packages/core/src/util.ts",
            "export function helper(): number { return 2; }\n",
        ),
        ("packages/app/package.json", "{ \"name\": \"@x/app\" }\n"),
        (
            "packages/app/tsconfig.json",
            "{ \"compilerOptions\": { \"paths\": { \"@core/*\": [\"../core/dist/*\"] } } }\n",
        ),
        (
            "packages/app/src/main.ts",
            concat!(
                "import { core } from '@x/core';\n",
                "import { helper } from '@core/util.js';\n",
                "export function run() {\n",
                "  core();\n",
                "  helper();\n",
                "}\n",
            ),
        ),
    ];
    let dag = build_calls_dag(
        "ts_manifest_prefers_source_over_existing_dist_and_cross_package_paths",
        &files,
    );
    assert_edge(
        &dag,
        "packages/app/src/main.ts::run",
        "packages/core/src/index.ts::core",
    );
    assert_edge(
        &dag,
        "packages/app/src/main.ts::run",
        "packages/core/src/util.ts::helper",
    );
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to.starts_with("packages/core/dist/")),
        "{:?}",
        dag.edges
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
    assert_audited(
        "ts_manifest_prefers_source_over_existing_dist_and_cross_package_paths",
        &files,
    );
}

/// Known #4: Exported object identifiers (`const API = { build, renamed: helper, inline() {} };
/// module.exports = API` and ESM `export const api = { inner, renamed: inner, inline() {} }`)
/// resolve through `require('./api')`, `import D from './api'`, and `import { api, api as aliased }`.
#[test]
fn ts_exported_object_identifiers_work_across_cjs_and_esm() {
    let files = [
        (
            "api.js",
            concat!(
                "function build() { return helper(); }\n",
                "function helper() { return 1; }\n",
                "const API = { build, renamed: helper, inline() { return helper(); } };\n",
                "module.exports = API;\n",
            ),
        ),
        (
            "use_cjs_require.js",
            concat!(
                "const M = require('./api');\n",
                "function useRequire() {\n",
                "  M.build();\n",
                "  M.renamed();\n",
                "  M.inline();\n",
                "}\n",
                "module.exports = { useRequire };\n",
            ),
        ),
        (
            "use_cjs_import.ts",
            concat!(
                "import D from './api';\n",
                "export function useDefault() {\n",
                "  D.build();\n",
                "  D.renamed();\n",
                "  D.inline();\n",
                "}\n",
            ),
        ),
        (
            "esm.ts",
            concat!(
                "function inner() { return 1; }\n",
                "export const api = { inner, renamed: inner, inline() { return 2; } };\n",
            ),
        ),
        (
            "use_esm.ts",
            concat!(
                "import { api, api as aliased } from './esm';\n",
                "export function useEsm() {\n",
                "  api.inner();\n",
                "  api.renamed();\n",
                "  api.inline();\n",
                "  aliased.renamed();\n",
                "}\n",
            ),
        ),
    ];
    let dag = build_calls_dag(
        "ts_exported_object_identifiers_work_across_cjs_and_esm",
        &files,
    );
    assert_edge(&dag, "api.js::build", "api.js::helper");
    assert_edge(&dag, "api.js::API.inline", "api.js::helper");
    for from in [
        "use_cjs_require.js::useRequire",
        "use_cjs_import.ts::useDefault",
    ] {
        assert_edge(&dag, from, "api.js::build");
        assert_edge(&dag, from, "api.js::helper");
        assert_edge(&dag, from, "api.js::API.inline");
    }
    assert_edge(&dag, "use_esm.ts::useEsm", "esm.ts::inner");
    assert_edge(&dag, "use_esm.ts::useEsm", "esm.ts::api.inline");
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
    assert_audited(
        "ts_exported_object_identifiers_work_across_cjs_and_esm",
        &files,
    );
}

/// Known #5 (Section C.8): Inline methods in returned object literals (`() => ({ postMessage() {},
/// getState() { return this.setState(...); }, setState() {} })`) synthesize `__ret_<fn>` methods
/// with `this` bound to `__ret_<fn>`.
#[test]
fn ts_returned_object_literal_inline_methods_resolve_within_file() {
    let files = [(
        "stub.js",
        concat!(
            "let state = {};\n",
            "globalThis.acquireVsCodeApi = () => ({\n",
            "  postMessage(msg) { state = msg; },\n",
            "  getState() { return this.setState(state); },\n",
            "  setState(s) { return s; },\n",
            "});\n",
            "export function main() {\n",
            "  const vscode = acquireVsCodeApi();\n",
            "  vscode.postMessage({ ok: true });\n",
            "  return vscode.getState();\n",
            "}\n",
        ),
    )];
    let dag = build_calls_dag(
        "ts_returned_object_literal_inline_methods_resolve_within_file",
        &files,
    );
    assert_edge(&dag, "stub.js::main", "stub.js::acquireVsCodeApi");
    assert_edge(
        &dag,
        "stub.js::main",
        "stub.js::__ret_acquireVsCodeApi.postMessage",
    );
    assert_edge(
        &dag,
        "stub.js::main",
        "stub.js::__ret_acquireVsCodeApi.getState",
    );
    assert_edge(
        &dag,
        "stub.js::__ret_acquireVsCodeApi.getState",
        "stub.js::__ret_acquireVsCodeApi.setState",
    );
}

/// Known #5 (Section B.4 + C.8): Cross-file bare calls to workspace globals (`globalThis.acquireVsCodeApi`)
/// resolve returned object literal inline methods (`__ret_acquireVsCodeApi.*`) across directories.
#[test]
fn ts_returned_object_literal_inline_methods_resolve_across_globals() {
    let files = [
        (
            "render/stub.js",
            concat!(
                "let state = {};\n",
                "globalThis.acquireVsCodeApi = () => ({\n",
                "  postMessage(msg) { state = msg; },\n",
                "  getState() { return this.setState(state); },\n",
                "  setState(s) { return s; },\n",
                "});\n",
            ),
        ),
        (
            "media/main.js",
            concat!(
                "const vscode = acquireVsCodeApi();\n",
                "vscode.postMessage({ ok: true });\n",
                "const st = vscode.getState();\n",
            ),
        ),
    ];
    let dag = build_calls_dag(
        "ts_returned_object_literal_inline_methods_resolve_across_globals",
        &files,
    );
    assert_edge(
        &dag,
        "media/main.js::module-init",
        "render/stub.js::acquireVsCodeApi",
    );
    assert_edge(
        &dag,
        "media/main.js::module-init",
        "render/stub.js::__ret_acquireVsCodeApi.postMessage",
    );
    assert_edge(
        &dag,
        "media/main.js::module-init",
        "render/stub.js::__ret_acquireVsCodeApi.getState",
    );
    assert_edge(
        &dag,
        "render/stub.js::__ret_acquireVsCodeApi.getState",
        "render/stub.js::__ret_acquireVsCodeApi.setState",
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
    assert_audited(
        "ts_returned_object_literal_inline_methods_resolve_across_globals",
        &files,
    );
}
