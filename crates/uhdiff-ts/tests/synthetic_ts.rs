//! Synthetic ts end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]
#![expect(clippy::too_many_lines, reason = "synthetic multi-file fixtures")]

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
