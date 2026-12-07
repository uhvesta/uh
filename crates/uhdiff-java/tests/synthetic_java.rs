//! Synthetic java end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]
#![expect(clippy::too_many_lines, reason = "synthetic multi-file fixtures")]

use uhdiff_hir::edge::{Confidence, DispatchKind, ExternalKind};
use uhdiff_hir::hir::BindingSource;
use uhdiff_hir::language::{Adapter as _, Registry};
use uhdiff_java::JavaAdapter;
use uhdiff_report::Dag;
use uhdiff_test_harness::{
    assert_edge, assert_edge_confidence, assert_external_edge, assert_no_certain_edge,
    assert_no_edge_any_confidence, assert_unresolved_reason,
};

fn registry() -> Registry {
    let mut reg = Registry::new();
    reg.register(JavaAdapter::default());
    reg
}

fn build_calls_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_calls_dag(test_name, &registry(), files)
}

fn build_types_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_types_dag(test_name, &registry(), files)
}

/// Exercises abstract base stream subclass override dispatch for `close`.
#[test]
fn java_stream_abstract_close_override_dispatch() {
    let dag = build_calls_dag(
        "java_stream_abstract_close_override_dispatch",
        &[
            (
                "src/pkg/StreamBase.java",
                "package pkg;\nimport java.io.OutputStream;\npublic abstract class StreamBase extends OutputStream {}\n",
            ),
            (
                "src/pkg/MemoryStream.java",
                "package pkg;\npublic class MemoryStream extends StreamBase {\n    @Override public void close() {}\n}\n",
            ),
            (
                "src/pkg/StubStream.java",
                "package pkg;\npublic class StubStream extends StreamBase {\n    @Override public void close() {}\n}\n",
            ),
            (
                "src/pkg/Observer.java",
                "package pkg;\npublic class Observer {\n    StreamBase getOutput() { return new MemoryStream(); }\n    void closeStream() throws Exception {\n        getOutput().close();\n    }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "Observer.closeStream", "MemoryStream.close");
    assert_edge(&dag, "Observer.closeStream", "StubStream.close");
}

/// Exercises stream `write` overloads and lambda dispatch.
#[test]
fn java_stream_write_overload_and_lambda() {
    let dag = build_calls_dag(
        "java_stream_write_overload_and_lambda",
        &[
            (
                "src/pkg/OutBase.java",
                "package pkg;\nimport java.io.OutputStream;\npublic abstract class OutBase extends OutputStream {}\n",
            ),
            (
                "src/pkg/ConcreteOut.java",
                "package pkg;\npublic class ConcreteOut extends OutBase {\n    @Override public void write(int b) {}\n    public void write(byte[] b) {}\n}\n",
            ),
            (
                "src/pkg/WriterRunner.java",
                "package pkg;\nimport java.util.function.Consumer;\npublic class WriterRunner {\n    OutBase out = new ConcreteOut();\n    void runWrite(int val) {\n        Consumer<Integer> c = b -> out.write(b);\n        c.accept(val);\n    }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "WriterRunner.runWrite", "ConcreteOut.write#3");
}

/// Exercises generic bounded object pool field method dispatch.
#[test]
fn java_generic_object_pool_field_dispatch() {
    let dag = build_calls_dag(
        "java_generic_object_pool_field_dispatch",
        &[
            (
                "src/pkg/ObjectPool.java",
                "package pkg;\npublic interface ObjectPool<K, W> {\n    W obtain(K key);\n    void release(K key, W value);\n}\n",
            ),
            (
                "src/pkg/Worker.java",
                "package pkg;\npublic class Worker {}\n",
            ),
            (
                "src/pkg/Coordinator.java",
                "package pkg;\npublic class Coordinator<P extends ObjectPool<String, Worker>> {\n    protected final P workerPool;\n    public Coordinator(P pool) { this.workerPool = pool; }\n    public void runRequest(String key) {\n        Worker w = workerPool.obtain(key);\n        workerPool.release(key, w);\n    }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "Coordinator.runRequest", "ObjectPool.obtain");
    assert_edge(&dag, "Coordinator.runRequest", "ObjectPool.release");
}

/// Exercises external import static builder chain.
#[test]
fn java_external_static_builder_chain() {
    let dag = build_calls_dag(
        "java_external_static_builder_chain",
        &[(
            "src/pkg/Client.java",
            "package pkg;\nimport com.example.metrics.Counter;\npublic class Client {\n    public static void static_init() {\n        Counter.build().name(\"metric\");\n    }\n}\n",
        )],
    );
    // `Counter.build()` is a boundary; what it returns is a type nothing states, so the
    // `.name(..)` on it is a step of an opaque chain under that boundary rather than named
    // by the access path `Counter.build.name` (no such type exists).
    assert_edge(
        &dag,
        "Client.static_init",
        "ext::com.example.metrics.Counter.build",
    );
    assert_no_edge_any_confidence(
        &dag,
        "Client.static_init",
        "ext::com.example.metrics.Counter.build.name",
    );
    uhdiff_test_harness::assert_opaque_chain(
        &dag,
        "Client.java",
        "Counter.build().name()",
        "ext::com.example.metrics.Counter.build",
        ExternalKind::Dependency,
    );
}

/// Resolves member type inherited from superclass or enclosing class.
#[test]
fn java_member_type_inheritance() {
    let dag = build_calls_dag(
        "java_member_type_inheritance",
        &[
            (
                "HillClimber.java",
                "public class HillClimber {\n    public static class Adaptation {\n        public void hold() {}\n    }\n}\n",
            ),
            (
                "IndicatorClimber.java",
                "public class IndicatorClimber extends HillClimber {\n    public void adapt() {\n        Adaptation.hold();\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "IndicatorClimber.adapt",
        "HillClimber$Adaptation.hold",
    );
}

/// Enum constant with class body method delegation.
#[test]
fn java_enum_constant_body_call() {
    let dag = build_calls_dag(
        "java_enum_constant_body_call",
        &[(
            "CacheSpec.java",
            "public enum CacheSpec {\n    NEGATIVE {\n        public void load() {}\n    },\n    BULK_NEGATIVE {\n        public void loadAll() {\n            NEGATIVE.load();\n        }\n    },\n    BULK_NULL {\n        public void load() {}\n    };\n    public void load() {}\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "CacheSpec$BULK_NEGATIVE.loadAll",
        "CacheSpec$NEGATIVE.load",
    );
    assert_no_certain_edge(
        &dag,
        "CacheSpec$BULK_NEGATIVE.loadAll",
        "CacheSpec$BULK_NULL.load",
    );
}

/// Lambda remapping parameter in map `compute` resolves correctly.
#[test]
fn java_lambda_remapping_param() {
    let dag = build_calls_dag(
        "java_lambda_remapping_param",
        &[
            (
                "Node.java",
                "public class Node {\n    public int getWeight() { return 1; }\n}\n",
            ),
            (
                "Cache.java",
                "import java.util.Map;\nimport java.util.concurrent.ConcurrentHashMap;\npublic class Cache {\n    Map<Object, Node> data = new ConcurrentHashMap<>();\n    public void doCompute(Object key) {\n        data.compute(key, (k, n) -> {\n            return n.getWeight();\n        });\n    }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "Cache.doCompute", "Node.getWeight");
}

/// Method call on element accessed via multi-dimensional array indexing.
#[test]
fn java_multi_dimensional_array_access() {
    let dag = build_calls_dag(
        "java_multi_dimensional_array_access",
        &[(
            "Policy.java",
            "public class Policy {\n    public static class Sentinel {\n        public boolean isEmpty() { return true; }\n    }\n    Sentinel[][] wheel = new Sentinel[2][2];\n    public void check() {\n        wheel[0][0].isEmpty();\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "Policy.check", "Policy$Sentinel.isEmpty");
}

/// Constant/anonymous class body without spellable name does not shadow imported type.
#[test]
fn java_import_vs_anonymous_class_shadow() {
    let dag = build_calls_dag(
        "java_import_vs_anonymous_class_shadow",
        &[
            (
                "com/example/cache/impl/TieredCache.java",
                "package com.example.cache.impl;\npublic class TieredCache {\n    public TieredCache() {}\n}\n",
            ),
            (
                "CacheType.java",
                "import com.example.cache.impl.TieredCache;\npublic enum CacheType {\n    TieredCache {\n        public Object create() {\n            return new TieredCache();\n        }\n    };\n    public abstract Object create();\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "CacheType$TieredCache.create",
        "TieredCache.TieredCache",
    );
}

/// `computeIfAbsent` chaining method call on returned value.
#[test]
fn java_compute_if_absent_chain() {
    let dag = build_calls_dag(
        "java_compute_if_absent_chain",
        &[
            (
                "src/main/java/org/example/util/ArrayUtils.java",
                "package org.example.util;\nimport org.example.util.mutable.MutableInt;\nimport java.util.Map;\nimport java.util.HashMap;\npublic class ArrayUtils {\n    private static Map<Object, MutableInt> occurrences = new HashMap<>();\n    public static void increment(Object boxed) {\n        occurrences.computeIfAbsent(boxed, k -> new MutableInt()).increment();\n    }\n}\n",
            ),
            (
                "src/main/java/org/example/util/mutable/MutableInt.java",
                "package org.example.util.mutable;\npublic class MutableInt {\n    public void increment() {}\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "ArrayUtils.increment", "MutableInt.increment");
}

/// `Stream.of` array `anyMatch` lambda invoking element method.
#[test]
fn java_stream_any_match_method() {
    let dag = build_calls_dag(
        "java_stream_any_match_method",
        &[(
            "src/main/java/org/example/time/DurationFormatUtils.java",
            "package org.example.time;\nimport java.util.stream.Stream;\npublic class DurationFormatUtils {\n    public static class Token {\n        public Object getValue() { return null; }\n        public static boolean containsTokenWithValue(Token[] tokens, Object value) {\n            return Stream.of(tokens).anyMatch(token -> token.getValue() == value);\n        }\n    }\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "DurationFormatUtils$Token.containsTokenWithValue",
        "DurationFormatUtils$Token.getValue",
    );
}

/// `super.appendDetail` calling inherited superclass overload not overridden in subclass.
#[test]
fn java_superclass_overload_inheritance() {
    let dag = build_calls_dag(
        "java_superclass_overload_inheritance",
        &[
            (
                "src/main/java/org/example/builder/ToStringStyle.java",
                "package org.example.builder;\npublic class ToStringStyle {\n    public void appendDetail(Object buffer, String fieldName, boolean[] array) {}\n}\n",
            ),
            (
                "src/main/java/org/example/builder/MultilineRecursiveToStringStyle.java",
                "package org.example.builder;\npublic class MultilineRecursiveToStringStyle extends ToStringStyle {\n    public void appendDetail(Object buffer, String fieldName, Object value) {\n        boolean[] array = new boolean[0];\n        super.appendDetail(buffer, fieldName, array);\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "MultilineRecursiveToStringStyle.appendDetail",
        "ToStringStyle.appendDetail",
    );
}

/// `NumberRule.appendTo` overload resolution uncertainty.
#[test]
fn java_field_append_to_overload() {
    let dag = build_calls_dag(
        "java_field_append_to_overload",
        &[(
            "src/main/java/org/example/time/FastDatePrinter.java",
            "package org.example.time;\npublic class FastDatePrinter {\n    public interface Rule {\n        void appendTo(Object buffer, int value);\n        void appendTo(Object buffer, Object calendar);\n    }\n    public static class PaddedNumberField implements Rule {\n        public void appendTo(Object buffer, int value) {}\n        public void appendTo(Object buffer, Object calendar) {}\n    }\n    public static class DayInWeekField implements Rule {\n        private Rule numberRule;\n        public void appendTo(Object buffer, int value) {\n            numberRule.appendTo(buffer, value);\n        }\n        public void appendTo(Object buffer, Object calendar) {}\n    }\n}\n",
        )],
    );
    assert_no_certain_edge(
        &dag,
        "DayInWeekField.appendTo",
        "PaddedNumberField.appendTo",
    );
}

/// Stream filter predicate invoking `Pair.getKey`.
#[test]
fn java_superclass_stream_filter_pair_key() {
    let dag = build_calls_dag(
        "java_superclass_stream_filter_pair_key",
        &[
            (
                "src/main/java/org/example/tuple/Pair.java",
                "package org.example.tuple;\npublic class Pair<K, V> {\n    public K getKey() { return null; }\n}\n",
            ),
            (
                "src/main/java/org/example/exception/DefaultExceptionContext.java",
                "package org.example.exception;\nimport org.example.tuple.Pair;\nimport java.util.List;\nimport java.util.stream.Stream;\npublic class DefaultExceptionContext {\n    private List<Pair<String, Object>> contextValues;\n    public Stream<Pair<String, Object>> getContextValues() {\n        return contextValues.stream().filter(pair -> pair.getKey() != null);\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "DefaultExceptionContext.getContextValues",
        "Pair.getKey",
    );
}

/// Verifies that wildcard imports (`import package.*`) correctly resolve type inheritance across packages.
#[test]
fn java_wildcard_import_types() {
    let dag = build_types_dag(
        "java_wildcard_import_types",
        &[
            (
                "src/main/java/org/example/codec/CodecException.java",
                "package org.example.codec;\npublic class CodecException extends Exception {}\n",
            ),
            (
                "src/main/java/org/example/codec/exc/StreamReadException.java",
                "package org.example.codec.exc;\nimport org.example.codec.*;\npublic class StreamReadException extends CodecException {}\n",
            ),
        ],
    );
    assert_edge(&dag, "StreamReadException", "CodecException");
}

/// Verifies that overloads not matched by any call arguments remain uncertain.
#[test]
fn java_overload_method_dispatch() {
    let dag = build_calls_dag(
        "java_overload_method_dispatch",
        &[(
            "src/main/java/org/example/codec/StreamWriter.java",
            "package org.example.codec;\npublic abstract class StreamWriter {\n    public void writeNumber(short v) {}\n    public void writeNumber(float v) {}\n    public void writeNumber(double v) {}\n    public void copyCurrentFloatValue() {\n        writeNumber(1.0f);\n        writeNumber(2.0d);\n    }\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "StreamWriter.copyCurrentFloatValue",
        "StreamWriter.writeNumber#4",
    );
    assert_edge(
        &dag,
        "StreamWriter.copyCurrentFloatValue",
        "StreamWriter.writeNumber#5",
    );
    assert_no_certain_edge(
        &dag,
        "StreamWriter.copyCurrentFloatValue",
        "StreamWriter.writeNumber#3",
    );
}

/// Verifies that calls to methods inherited several levels up in an inheritance hierarchy are resolved correctly.
#[test]
fn java_deep_inherited_method_calls() {
    let dag = build_calls_dag(
        "java_deep_inherited_method_calls",
        &[
            (
                "src/main/java/org/example/codec/base/ParserMinimalBase.java",
                "package org.example.codec.base;\npublic class ParserMinimalBase {\n    public void reportError(String msg) {}\n}\n",
            ),
            (
                "src/main/java/org/example/codec/ParserBase.java",
                "package org.example.codec;\nimport org.example.codec.base.ParserMinimalBase;\npublic class ParserBase extends ParserMinimalBase {}\n",
            ),
            (
                "src/main/java/org/example/codec/json/TextParserBase.java",
                "package org.example.codec.json;\nimport org.example.codec.ParserBase;\npublic class TextParserBase extends ParserBase {}\n",
            ),
            (
                "src/main/java/org/example/codec/json/async/NonBlockingByteArrayParser.java",
                "package org.example.codec.json.async;\nimport org.example.codec.json.TextParserBase;\npublic class NonBlockingByteArrayParser extends TextParserBase {\n    public void feedInput() {\n        reportError(\"error\");\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "NonBlockingByteArrayParser.feedInput",
        "ParserMinimalBase.reportError",
    );
}

/// Verifies that static nested enums inherited through base factory classes resolve to the declaring enum rather than being treated as external members.
#[test]
fn java_nested_enum_feature_inheritance() {
    let dag = build_calls_dag(
        "java_nested_enum_feature_inheritance",
        &[
            (
                "src/main/java/org/example/codec/TokenStreamFactory.java",
                "package org.example.codec;\npublic class TokenStreamFactory {\n    public enum Feature {\n        INTERN_PROPERTY_NAMES;\n        public boolean enabledIn(int flags) { return true; }\n    }\n}\n",
            ),
            (
                "src/main/java/org/example/codec/TextualTSFactory.java",
                "package org.example.codec;\npublic class TextualTSFactory extends TokenStreamFactory {}\n",
            ),
            (
                "src/main/java/org/example/codec/json/TextFactory.java",
                "package org.example.codec.json;\nimport org.example.codec.TextualTSFactory;\npublic class TextFactory extends TextualTSFactory {}\n",
            ),
            (
                "src/main/java/org/example/codec/sym/SymbolTable.java",
                "package org.example.codec.sym;\nimport org.example.codec.json.TextFactory;\npublic class SymbolTable {\n    public void makeChild(int flags) {\n        TextFactory.Feature.INTERN_PROPERTY_NAMES.enabledIn(flags);\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "SymbolTable.makeChild",
        "TokenStreamFactory$Feature.enabledIn",
    );
    assert_no_certain_edge(
        &dag,
        "SymbolTable.makeChild",
        "ext::org.example.codec.json.TextFactory.Feature.enabledIn",
    );
}

/// Exercises multi-file DOM, stream, static-field, and inheritance edge cases in Java.
#[test]
fn java_html_dom_edge_cases() {
    let dag = build_calls_dag(
        "java_html_dom_edge_cases",
        &[
            (
                "src/main/java/org/example/dom/Element.java",
                "package org.example.dom;\n\npublic class Element extends Node {\n    public static class TagSet {\n        public static void valueOf(String tagName, Object namespace, Object settings) {}\n    }\n    public static TagSet tagSet() { return null; }\n    public void tagName(String tagName, Object namespace, Object parserSettings) {\n        tagSet().valueOf(tagName, namespace, parserSettings);\n    }\n    public Element appendElement(String tagName) {\n        return this;\n    }\n    public static String wholeTextOf(Node node) {\n        return node.nameIs(\"p\") ? \"\" : \"x\";\n    }\n}\n",
            ),
            (
                "src/main/java/org/example/dom/Document.java",
                "package org.example.dom;\n\npublic class Document extends Element {\n    public Element createElement(String tagName, Object defaultNamespace, Object... args) {\n        parser.tagSet().valueOf(tagName, defaultNamespace, args);\n        return this;\n    }\n    private DocumentParser parser = new DocumentParser();\n    public static class DocumentParser {\n        public TagSet tagSet() { return null; }\n        public Object defaultNamespace() { return null; }\n    }\n}\n",
            ),
            (
                "src/main/java/org/example/parse/TagSet.java",
                "package org.example.parse;\n\npublic class TagSet {\n    public static void valueOf(String tagName, Object namespace, Object settings) {}\n}\n",
            ),
            (
                "src/main/java/org/example/net/UrlConnectionExecutor.java",
                "package org.example.net;\nimport org.example.dom.Connection;\n\npublic class UrlConnectionExecutor {\n    public void createConnection(Connection req) {\n        req.method().hasBody();\n    }\n}\n",
            ),
            (
                "src/main/java/org/example/dom/Connection.java",
                "package org.example.dom;\n\npublic interface Connection {\n    Method method();\n    public interface Method {\n        boolean hasBody();\n    }\n}\n",
            ),
            (
                "src/main/java/org/example/parse/TreeBuilderState.java",
                "package org.example.parse;\n\npublic class TreeBuilderState {\n    public static class BeforeHead {\n        public void process(Object t, Object tb) {\n            InBody.process(t, tb);\n        }\n    }\n    public static class InBody {\n        public static void process(Object t, Object tb) {}\n    }\n    public static class InTable {\n        public static void process(Object t, Object tb) {}\n    }\n}\n",
            ),
            (
                "src/main/java/org/example/net/HttpConnection.java",
                "package org.example.net;\nimport org.example.dom.Connection;\n\npublic class HttpConnection {\n    public static class Base implements Connection {\n        public Connection.Method method() { return null; }\n        public void cookie(String k, String v) {}\n    }\n    public static class Response extends Base {\n        public void prepareResponse() {\n            cookie(\"a\", \"b\");\n        }\n    }\n    public void cookie(String k, String v) {}\n}\n",
            ),
            (
                "src/main/java/org/example/dom/Node.java",
                "package org.example.dom;\n\npublic class Node {\n    public String attr(String key) { return \"\"; }\n    public String nodeName() { return \"\"; }\n    public boolean nameIs(String name) { return false; }\n}\n",
            ),
            (
                "src/main/java/org/example/parse/TreeBuilder.java",
                "package org.example.parse;\nimport org.example.dom.Element;\n\npublic class TreeBuilder {\n    public void doInsertElement(Element el) {\n        el.attr(\"xmlns\");\n    }\n}\n",
            ),
            (
                "src/main/java/org/example/dom/LeafNode.java",
                "package org.example.dom;\n\npublic abstract class LeafNode extends Node {\n    public void newAttributes() {\n        nodeName();\n    }\n}\n",
            ),
            (
                "src/main/java/org/example/internal/SimpleBufferedInput.java",
                "package org.example.internal;\n\npublic class SimpleBufferedInput {\n    public static final SoftPool BufferPool = new SoftPool();\n}\n",
            ),
            (
                "src/main/java/org/example/internal/ControllableInputStream.java",
                "package org.example.internal;\n\npublic class ControllableInputStream {\n    public void skip() {\n        SimpleBufferedInput.BufferPool.borrow();\n    }\n}\n",
            ),
            (
                "src/main/java/org/example/internal/SoftPool.java",
                "package org.example.internal;\n\npublic class SoftPool {\n    public void borrow() {}\n}\n",
            ),
            (
                "src/main/java/org/example/net/XmlDom.java",
                "package org.example.net;\n\npublic class XmlDom {\n    public static class DomBuilder {\n        public void xmlNamespace() {\n            NamespaceXml.equals(\"http://www.w3.org\");\n        }\n    }\n    public static final String NamespaceXml = \"http://www.w3.org\";\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "Element.tagName", "Element$TagSet.valueOf");
    assert_edge(
        &dag,
        "UrlConnectionExecutor.createConnection",
        "Connection$Method.hasBody",
    );
    assert_edge(
        &dag,
        "TreeBuilderState$BeforeHead.process",
        "TreeBuilderState$InBody.process",
    );
    assert_edge(
        &dag,
        "HttpConnection$Response.prepareResponse",
        "HttpConnection$Base.cookie",
    );
    assert_edge(&dag, "LeafNode.newAttributes", "Node.nodeName");
    assert_edge(&dag, "ControllableInputStream.skip", "SoftPool.borrow");
    assert_edge(
        &dag,
        "XmlDom$DomBuilder.xmlNamespace",
        "ext::java.lang.String.equals",
    );
    assert_edge(&dag, "Element.wholeTextOf", "Node.nameIs");
    assert_edge(&dag, "TreeBuilder.doInsertElement", "Node.attr");
    assert_no_certain_edge(&dag, "Element.tagName", "Cloneable.valueOf");
    assert_no_certain_edge(&dag, "Document.createElement", "Cloneable.valueOf");
    assert_no_certain_edge(&dag, "Element.appendElement", "Cloneable.valueOf");
    assert_no_certain_edge(
        &dag,
        "TreeBuilderState$BeforeHead.process",
        "TreeBuilderState$InTable.process",
    );
    assert_no_certain_edge(
        &dag,
        "HttpConnection$Response.prepareResponse",
        "HttpConnection.cookie",
    );
    assert_no_certain_edge(&dag, "TreeBuilder.doInsertElement", "Node.equals");
    assert_no_certain_edge(
        &dag,
        "ControllableInputStream.skip",
        "SimpleBufferedInput.BufferPool.borrow",
    );
    assert_no_certain_edge(
        &dag,
        "XmlDom$DomBuilder.xmlNamespace",
        "Parser.NamespaceXml.equals",
    );
}

/// Anonymous class field/method initializer referencing final local variable in enclosing method.
#[test]
fn java_anonymous_class_field_initializer() {
    let dag = build_calls_dag(
        "java_anonymous_class_field_initializer",
        &[
            (
                "CommandLine.java",
                "package demo;\npublic class CommandLine {\n    public void getParameterExceptionHandler() {}\n}\n",
            ),
            (
                "Demo.java",
                "package demo;\npublic class Demo {\n    public void run() {\n        final CommandLine commandLine = new CommandLine();\n        Object handler = new Object() {\n            void init() {\n                commandLine.getParameterExceptionHandler();\n            }\n        };\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Demo$1.init",
        "CommandLine.getParameterExceptionHandler",
    );
}

/// Varargs vs fixed-parameter overload resolution ambiguity when call site lacks argument types.
#[test]
fn java_varargs_overload_ambiguity() {
    let dag = build_calls_dag(
        "java_varargs_overload_ambiguity",
        &[
            (
                "OptionSpec.java",
                "package demo;\npublic class OptionSpec {\n    public static void builder(String name, String... names) {}\n    public static void builder(String name, Runnable factory) {}\n}\n",
            ),
            (
                "Main.java",
                "package demo;\npublic class Main {\n    static <T> T nextArg() { return null; }\n    public static void main(String[] args) {\n        OptionSpec.builder(\"-c\", nextArg());\n    }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "Main.main", "OptionSpec.builder#3");
    assert_edge(&dag, "Main.main", "OptionSpec.builder#4");
    assert_no_certain_edge(&dag, "Main.main", "OptionSpec.builder#3");
    assert_no_certain_edge(&dag, "Main.main", "OptionSpec.builder#4");
}

/// Instantiation of member type inherited by anonymous subclass from superclass without explicit import.
#[test]
fn java_inherited_member_type_instantiation() {
    let dag = build_calls_dag(
        "java_inherited_member_type_instantiation",
        &[
            (
                "Help.java",
                "package demo;\npublic class Help {\n    public static class Column {\n        public Column(int width, int span) {}\n    }\n}\n",
            ),
            (
                "CustomParamList.java",
                "package demo;\npublic class CustomParamList extends Help {\n    public void parameterList() {\n        Object h = new Help() {\n            void helper() {\n                new Column(2, 0);\n            }\n        };\n    }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "CustomParamList$1.helper", "Help$Column.Column");
}

/// Java method chaining where `computeIfAbsent` returns map value type (`Failure`) rather than `Map` itself.
#[test]
fn java_method_chain_return_type() {
    let dag = build_calls_dag(
        "java_method_chain_return_type",
        &[(
            "CommandLineSummary.java",
            "package com.example;\nimport java.util.Map;\n\nclass Failure {\n    public Failure setResult(String r) { return this; }\n}\n\npublic class CommandLineSummary {\n    private Map<String, Failure> failures;\n\n    public void executionFinished(String id, String result) {\n        failures.computeIfAbsent(id, ignored -> new Failure()).setResult(result);\n    }\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "CommandLineSummary.executionFinished",
        "Failure.setResult",
    );
    assert_no_certain_edge(
        &dag,
        "CommandLineSummary.executionFinished",
        "Map.setResult",
    );
}

/// Resolves inherited outer fields in inner classes in Java.
#[test]
fn java_inherited_outer_fields() {
    let dag = build_calls_dag(
        "java_inherited_outer_fields",
        &[(
            "Store.java",
            "package p;\nclass Base {\n    void helper() {}\n}\nclass Store extends Base {\n    class Inner {\n        void runInner() {\n            helper();\n        }\n    }\n    void run() {\n        helper();\n    }\n}\nclass Other {\n    void helper() {}\n}\n",
        )],
    );
    assert_edge(&dag, "p/Store.run", "p/Base.helper");
    assert_edge(&dag, "p/Store$Inner.runInner", "p/Base.helper");
    assert_no_certain_edge(&dag, "p/Store$Inner.runInner", "p/Other.helper");
}

/// Resolves generic value holders and multi-catch union types in Java.
#[test]
fn java_value_holder() {
    let dag = build_calls_dag(
        "java_value_holder",
        &[(
            "HolderDemo.java",
            "package p;\nimport java.util.concurrent.CompletableFuture;\nclass Node {\n    void run() {}\n}\nclass HolderDemo {\n    void testHolder(CompletableFuture<Node> cf) {\n        cf.join().run();\n    }\n    void testUnion() {\n        try {\n            int x = 1;\n        } catch (IllegalArgumentException | IllegalStateException e) {\n            e.getMessage();\n        }\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "p/HolderDemo.testHolder", "p/Node.run");
}

/// Test that a field of a bounded class type parameter (`P extends ObjectPool<K, W>`) is typed by its bound, resolving method calls like `workerPool.obtain` to `ObjectPool.obtain`.
#[test]
fn java_bounded_class_type_parameter_field() {
    let dag = build_calls_dag(
        "java_bounded_class_type_parameter_field",
        &[
            (
                "ObjectPool.java",
                "package p;\npublic class ObjectPool<K, W> {\n    public W obtain(K key) { return null; }\n}\n",
            ),
            (
                "Coordinator.java",
                "package p;\npublic abstract class Coordinator<K, W, P extends ObjectPool<K, W>> {\n    protected final P workerPool;\n    public W runRequest(K key) {\n        return workerPool.obtain(key);\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Coordinator.java::p/Coordinator.runRequest",
        "ObjectPool.java::p/ObjectPool.obtain",
    );
}

/// A method inherited from an external base dispatches to workspace overrides.
#[test]
fn java_inherited_external_base_dispatch() {
    let dag = build_calls_dag(
        "java_inherited_external_base_dispatch",
        &[(
            "main.java",
            "package alpha;\nimport java.io.OutputStream;\npublic class Main {\n    public void run(Feedback f) {\n        f.close();\n    }\n}\nclass Feedback extends OutputStream {\n}\nclass Mem extends Feedback {\n    @Override\n    public void close() {}\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "main.java::alpha/Main.run",
        "main.java::alpha/Mem.close",
    );
}

/// Synthetic test verifying that a Java name of the file's own package binds the member type its class inherits via base/super chains (JLS 8.5), and is ambiguous when multiple inherited types supply the same name.
#[test]
fn java_inherited_member_type() {
    let dag = build_calls_dag(
        "java_inherited_member_type",
        &[
            (
                "a/Instance.java",
                "package a;\npublic interface Instance {\n    class Failed extends Exception {\n        public Failed() {}\n    }\n}\n",
            ),
            (
                "a/Other.java",
                "package a;\npublic interface Other {\n    class Failed extends Exception {\n        public Failed() {}\n    }\n}\n",
            ),
            (
                "a/Base.java",
                "package a;\npublic class Base implements Instance {\n}\n",
            ),
            (
                "b/Node.java",
                "package b;\nimport a.Base;\npublic class Node extends Base {\n    public void run() {\n        Failed f = new Failed();\n    }\n}\n",
            ),
            (
                "c/Twice.java",
                "package c;\nimport a.Base;\nimport a.Other;\npublic class Twice extends Base implements Other {\n    public void run() {\n        Failed f = new Failed();\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "b/Node.java::b/Node.run",
        "a/Instance.java::a/Instance$Failed.Failed",
    );
    assert_no_certain_edge(
        &dag,
        "c/Twice.java::c/Twice.run",
        "a/Instance.java::a/Instance$Failed.Failed",
    );
}

/// Lambda parameter typing through `Stream.filter` element-preserving signature.
#[test]
fn java_stream_lambda_param() {
    let dag = build_calls_dag(
        "java_stream_lambda_param",
        &[(
            "Main.java",
            "package p;\nimport java.util.stream.Stream;\nclass Main {\n    void run(Stream<Store> stream) {\n        stream.filter(s -> s.process());\n    }\n}\nclass Store {\n    void process() {}\n}\n",
        )],
    );
    assert_edge(&dag, "Main.run", "Store.process");
}

/// Lambda parameter typing from explicitly declared functional type variable initialization.
#[test]
fn java_declared_functional_type() {
    let dag = build_calls_dag(
        "java_declared_functional_type",
        &[(
            "Service.java",
            "package p;\nimport java.util.function.Function;\nclass Service {\n    void test() {\n        Function<Store, Boolean> f = s -> s.check();\n    }\n}\nclass Store {\n    boolean check() { return true; }\n}\n",
        )],
    );
    assert_edge(&dag, "Service.test", "Store.check");
}

/// Lambda parameter takes its functional interface single abstract method parameter type with wildcard reduction.
#[test]
fn java_lambda_param() {
    let dag = build_calls_dag(
        "java_lambda_param",
        &[(
            "Alpha.java",
            "interface Visitor<T> {\n    void visit(T t);\n}\nclass Node {\n    void accept() {}\n}\nclass Registry {\n    void each(Visitor<? super Node> v) {}\n}\nclass Main {\n    void run() {\n        Registry r = new Registry();\n        r.each(a -> a.accept());\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "Main.run", "Node.accept");
}

/// Overloaded methods that disagree on parameter type yield no certain lambda parameter type.
#[test]
fn java_lambda_overload_disagree() {
    let dag = build_calls_dag(
        "java_lambda_overload_disagree",
        &[(
            "Beta.java",
            "interface Visitor<T> {\n    void visit(T t);\n}\ninterface Sink {\n    void sink(Other o);\n}\nclass Node {\n    void accept() {}\n}\nclass Other {\n    void accept() {}\n}\nclass Registry {\n    void pick(Visitor<Node> v) {}\n    void pick(Sink s) {}\n}\nclass Main {\n    void run() {\n        Registry r = new Registry();\n        r.pick(a -> a.accept());\n    }\n}\n",
        )],
    );
    assert_no_certain_edge(&dag, "Main.run", "Node.accept");
}

/// An import naming a member type inherited from another workspace package binds to the workspace inherited member type.
#[test]
fn java_inherited_member_import() {
    let dag = build_types_dag(
        "java_inherited_member_import",
        &[
            (
                "src/main/java/org/acme/Base.java",
                "package org.acme;\npublic class Base {\n    public static class Feature {}\n}\n",
            ),
            (
                "src/main/java/org/acme/json/Factory.java",
                "package org.acme.json;\nimport org.acme.Base;\npublic class Factory extends Base {}\n",
            ),
            (
                "src/main/java/org/acme/sym/User.java",
                "package org.acme.sym;\nimport org.acme.json.Factory.Feature;\npublic class User {\n    Feature feature;\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/main/java/org/acme/sym/User.java::org/acme/sym/User",
        "src/main/java/org/acme/Base.java::org/acme/Base$Feature",
    );
}

/// Codifies that an enum constant's unspellable body class does not shadow an imported type named like the constant.
#[test]
fn java_enum_constant_body_shadowing() {
    let dag = build_calls_dag(
        "java_enum_constant_body_shadowing",
        &[
            (
                "q/Cache.java",
                "package q;\npublic class Cache {\n    public static class Builder {\n        public Builder() {}\n        public Builder build() { return this; }\n    }\n}\n",
            ),
            (
                "p/Store.java",
                "package p;\nimport q.Cache;\nenum Store {\n    Cache {\n        void run() {\n            new Cache.Builder().build();\n        }\n    };\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "Store$Cache.run", "Cache$Builder.Builder");
    assert_edge(&dag, "Store$Cache.run", "Cache$Builder.build");
}

/// Test that a Java `Type.FIELD` with no nested type correctly resolves to an inherited field rather than an external member or wrong package type.
#[test]
fn java_type_member_resolution() {
    let dag = build_calls_dag(
        "java_type_member_resolution",
        &[
            (
                "src/main/java/a/Target.java",
                "package a;\npublic class Target {\n    public void foo() {}\n}\n",
            ),
            (
                "src/main/java/a/Owner.java",
                "package a;\nclass Base {\n    static final Target Field = new Target();\n}\nclass Owner extends Base {}\nclass User {\n    void use() {\n        Owner.Field.foo();\n    }\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "src/main/java/a/Owner.java::a/User.use",
        "src/main/java/a/Target.java::a/Target.foo",
    );
}

/// An abstract-class receiver calls the declaration and dispatches to overrides when the receiver type does not implement the bodyless method itself.
#[test]
fn java_abstract_receiver_dispatch() {
    let dag = build_calls_dag(
        "java_abstract_receiver_dispatch",
        &[(
            "a/Node.java",
            "abstract class Node {\n    abstract String nodeName();\n}\nabstract class Leaf extends Node {\n}\nclass Text extends Leaf {\n    String nodeName() { return \"text\"; }\n}\nclass Comment extends Leaf {\n    String nodeName() { return \"comment\"; }\n}\nclass Use {\n    void run(Leaf leaf) {\n        leaf.nodeName();\n    }\n    void runText(Text text) {\n        text.nodeName();\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "a/Node.java::Use.run", "a/Node.java::Node.nodeName");
    assert_edge(&dag, "a/Node.java::Use.run", "a/Node.java::Text.nodeName");
    assert_edge(
        &dag,
        "a/Node.java::Use.run",
        "a/Node.java::Comment.nodeName",
    );
    assert_edge(
        &dag,
        "a/Node.java::Use.runText",
        "a/Node.java::Text.nodeName",
    );
    assert_no_certain_edge(
        &dag,
        "a/Node.java::Use.runText",
        "a/Node.java::Comment.nodeName",
    );
}

/// Method inherited five bases up resolves successfully through extended base classes.
#[test]
fn java_method_inherited_five_bases_up_resolves() {
    let dag = build_calls_dag(
        "java_method_inherited_five_bases_up_resolves",
        &[(
            "Main.java",
            "class L5 { void report() {} }\nclass L4 extends L5 {}\nclass L3 extends L4 {}\nclass L2 extends L3 {}\nclass L1 extends L2 {}\nclass L0 extends L1 {}\nclass Main {\n  void feed() {\n    L0 p = new L0();\n    p.report();\n  }\n}\n",
        )],
    );
    assert_edge(&dag, "Main.java::Main.feed", "Main.java::L5.report");
}

/// Multi-dimensional Java array types preserve all dimensions (`T[][]`), ensuring indexed access correctly resolves method calls on element types rather than treating them as calls on arrays.
#[test]
fn java_array_dimensions() {
    let dag = build_calls_dag(
        "java_array_dimensions",
        &[(
            "src/Main.java",
            "package p;\nclass Sentinel {\n    boolean isEmpty() { return true; }\n}\nclass Grid {\n    Sentinel[][] wheel;\n    void check() {\n        if (wheel[0][0].isEmpty()) {}\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "Grid.check", "Sentinel.isEmpty");
}

/// Dispatch fan-out to one owner's differing overloads is possible for dynamic dispatch.
#[test]
fn java_dispatch_overloads() {
    let dag = build_calls_dag(
        "java_dispatch_overloads",
        &[
            (
                "Main.java",
                "package demo;\ninterface Base {\n    void process(int x);\n    void process(String x);\n}\nabstract class SubBase implements Base {}\nclass Main {\n    static Object nextArg() { return null; }\n    void run(SubBase b) {\n        b.process(nextArg());\n    }\n}\n",
            ),
            (
                "Impl.java",
                "package demo;\nclass Impl extends SubBase {\n    public void process(int x) {}\n    public void process(String x) {}\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "Main.java::demo/Main.run",
        "Impl.java::demo/Impl.process#3",
    );
    assert_edge(
        &dag,
        "Main.java::demo/Main.run",
        "Impl.java::demo/Impl.process#4",
    );
    assert_no_certain_edge(
        &dag,
        "Main.java::demo/Main.run",
        "Impl.java::demo/Impl.process#3",
    );
    assert_no_certain_edge(
        &dag,
        "Main.java::demo/Main.run",
        "Impl.java::demo/Impl.process#4",
    );
}

/// Java subclass overload accumulates base class overloads across the class hierarchy (JLS 8.4.9 / 15.12.2.1).
#[test]
fn java_overloads_accumulate() {
    let dag = build_calls_dag(
        "java_overloads_accumulate",
        &[
            (
                "Base.java",
                "package demo;\npublic class Base {\n    public void run(String s) {}\n}\n",
            ),
            (
                "Sub.java",
                "package demo;\npublic class Sub extends Base {\n    public void run(int x) {}\n    public void test() {\n        run(\"hello\");\n        run(1);\n    }\n}\n",
            ),
        ],
    );
    // Each call's argument type leaves one overload applicable, so each binds to it.
    assert_edge_confidence(&dag, "Sub.test", "Base.run", Confidence::Certain);
    assert_edge_confidence(&dag, "Sub.test", "Sub.run", Confidence::Certain);
}

/// A native method in Java has no body but is a declared target calls bind to (JLS 8.4.3.4), ensuring calls resolve to it rather than falling through to external superclasses.
#[test]
fn java_native_method() {
    let dag = build_calls_dag(
        "java_native_method",
        &[(
            "Store.java",
            "package p;\npublic class Store {\n    public static native int size();\n    public void run() {\n        size();\n    }\n}\n",
        )],
    );
    assert_edge(&dag, "Store.run", "Store.size");
}

/// Bare `expr instanceof SomeType` (without a pattern variable name) still records a type
/// reference so `SomeType` is tracked in imports and bindings identically to pattern `instanceof`.
#[test]
fn java_bare_instanceof_emits_type_reference() {
    let source = concat!(
        "package demo;\n",
        "public class Checker {\n",
        "    public boolean isSpecial(Object item) {\n",
        "        if (item instanceof byte[]) {\n",
        "            return false;\n",
        "        }\n",
        "        return item instanceof SpecialRecord;\n",
        "    }\n",
        "}\n",
    );
    let hir = JavaAdapter::default()
        .extract(source)
        .expect("valid Java should extract");
    assert!(
        hir.imports
            .iter()
            .any(|imp| imp.alias.as_deref() == Some("demo/SpecialRecord")),
        "expected synthetic import for demo/SpecialRecord, got {:?}",
        hir.imports
    );
    assert!(
        hir.bindings.iter().any(|binding| {
            matches!(
                &binding.source,
                BindingSource::ExplicitType { type_name } if type_name == "demo/SpecialRecord"
            )
        }),
        "expected ExplicitType binding for demo/SpecialRecord, got {:?}",
        hir.bindings
    );
    assert!(
        !hir.bindings.iter().any(|binding| {
            matches!(
                &binding.source,
                BindingSource::ExplicitType { type_name } if type_name == "byte" || type_name == "byte[]"
            )
        }),
        "primitive array instanceof should not emit a type binding: {:?}",
        hir.bindings
    );
}

/// JAVA-10: a final JDK parameter type (`String`) accepts no other reference type, and a
/// final JDK argument (`Integer`) passes only to its supertypes or by unboxing.
#[test]
fn java_final_jdk_types_narrow_overloads() {
    use uhdiff_hir::edge::Confidence;
    let dag = build_calls_dag(
        "java_final_jdk_types_narrow_overloads",
        &[(
            "src/main/java/com/acme/B.java",
            "package com.acme;\n\nimport java.util.List;\n\npublic class B {\n\
             void put(String k) {}\n    void put(Object k) {}\n    void q(int x) {}\n\
             void q(String x) {}\n    void r(List<String> x) {}\n    void r(Number x) {}\n\
             void use(Integer i, B b) {\n        put(i);\n        put(b);\n        put(this);\n\
             q(i);\n        r(i);\n    }\n}\n",
        )],
    );
    let node = |line: u32| {
        dag.nodes
            .iter()
            .find(|node| node.id.contains("B.java") && node.start_line == line)
            .map_or_else(|| panic!("no node at line {line}"), |node| node.id.clone())
    };
    let from = "src/main/java/com/acme/B.java::com/acme/B.use";
    assert_no_edge_any_confidence(&dag, from, &node(6));
    assert_edge_confidence(&dag, from, &node(7), Confidence::Certain);
    assert_edge(&dag, from, &node(8));
    assert_no_edge_any_confidence(&dag, from, &node(9));
    assert_no_edge_any_confidence(&dag, from, &node(10));
    assert_edge(&dag, from, &node(11));
}

/// JAVA-4: an argument the extractor could not type must not make a convenience overload
/// (`add(Name n) { return add(Spec.of(n)); }`) look self-recursive.
#[test]
fn java_untyped_argument_never_makes_overload_self_recursive() {
    let dag = build_calls_dag(
        "java_untyped_argument_never_makes_overload_self_recursive",
        &[
            (
                "src/main/java/com/acme/Builder.java",
                "package com.acme;\n\npublic class Builder {\n\
                 Builder add(Spec s) { return this; }\n\
                 Builder add(Name n) { return add(Spec.of(n)); }\n\
                 Builder add(Class<?> c) { return add(Name.get(c)); }\n}\n",
            ),
            (
                "src/main/java/com/acme/Name.java",
                "package com.acme;\n\npublic class Name {\n\
                 static Name get(Class<?> c) { return new Name(); }\n}\n",
            ),
            (
                "src/main/java/com/acme/Spec.java",
                "package com.acme;\n\npublic class Spec {\n\
                 static Spec of(Name n) { return new Spec(); }\n}\n",
            ),
        ],
    );
    let node = |line: u32| {
        dag.nodes
            .iter()
            .flat_map(|node| node.members.iter().chain([&node.id]))
            .find(|id| id.contains("Builder.java") && id.ends_with(&format!("add#{line}")))
            .cloned()
            .unwrap_or_else(|| panic!("no add#{line}"))
    };
    for line in [5, 6] {
        assert_no_edge_any_confidence(&dag, &node(line), &node(line));
    }
    assert_edge(&dag, &node(5), &node(4));
}

/// RES-1 (Java): `static_init` / `instance_init` are synthetic initializers. The class's
/// load runs the static one and a constructor runs the instance one; a method calling
/// `static_init()` by name reaches neither and is reported unresolved.
#[test]
fn java_initializers_are_never_reached_by_name() {
    let dag = build_calls_dag(
        "java_initializers_are_never_reached_by_name",
        &[(
            "p/B.java",
            concat!(
                "package p;\n",
                "public class B {\n",
                "    static int X = mk();\n",
                "    int y = mk();\n",
                "    static int mk() { return 1; }\n",
                "    public B() {}\n",
                "    void f() { static_init(); }\n",
                "}\n",
            ),
        )],
    );
    assert!(uhdiff_test_harness::node(&dag, "p/B.java::p/B.static_init").is_initializer);
    assert!(uhdiff_test_harness::node(&dag, "p/B.java::p/B.instance_init").is_initializer);
    assert_edge(&dag, "p/B.java::p/B.static_init", "p/B.java::p/B.mk");
    assert_edge(&dag, "p/B.java::p/B.B", "p/B.java::p/B.instance_init");
    assert_no_edge_any_confidence(&dag, "p/B.java::p/B.f", "p/B.java::p/B.static_init");
    uhdiff_test_harness::assert_unresolved_call(&dag, "p/B.java", "static_init()");
}

/// JAVA-5: a builtin-named method (`getName`, `close`) on a receiver the resolver cannot
/// type is reported unresolved when the workspace declares such a method, never dropped.
#[test]
fn java_builtin_named_method_on_untyped_receiver_is_unresolved() {
    let files = [
        (
            "com/acme/Repo.java",
            "package com.acme;\npublic class Repo {\n    String getName() { return \"\"; }\n    void close() {}\n}\n",
        ),
        (
            "com/acme/Item.java",
            "package com.acme;\npublic class Item {\n    String getName() { return \"\"; }\n    void close() {}\n}\n",
        ),
        // Arms of two unrelated types (JAVA-14 types a conditional whose arms agree).
        (
            "com/acme/Use.java",
            "package com.acme;\npublic class Use {\n    Repo a; Item b;\n    void x(boolean c) {\n        (c ? a : b).getName();\n        (c ? a : b).close();\n    }\n}\n",
        ),
    ];
    let dag = build_calls_dag(
        "java_builtin_named_method_on_untyped_receiver_is_unresolved",
        &files,
    );
    uhdiff_test_harness::assert_unresolved_call(&dag, "com/acme/Use.java", "getName()");
    uhdiff_test_harness::assert_unresolved_call(&dag, "com/acme/Use.java", "close()");
    let audit = uhdiff_test_harness::audit_calls(
        "java_builtin_named_method_on_untyped_receiver_is_unresolved",
        &registry(),
        &files,
    );
    uhdiff_test_harness::assert_no_silent_calls(&audit);
}

/// JAVA-13: each step of a JDK fluent chain on a typed JDK receiver is an external boundary
/// of the type that step runs on (`List.stream` then `Stream.count`), never dropped, and
/// never named by the chain (`List.stream.count`) or the root (`Map.forEach`).
#[test]
fn java_jdk_fluent_chain_steps_are_external() {
    let dag = build_calls_dag(
        "java_jdk_fluent_chain_steps_are_external",
        &[(
            "com/acme/Use.java",
            "package com.acme;\nimport java.util.*;\npublic class Use {\n    void a(List<String> ds) { ds.stream().count(); }\n    void b(Map<String, String> m) { m.values().forEach(System.out::println); }\n    void d(String s) { s.trim().toUpperCase().length(); }\n}\n",
        )],
    );
    let from = |name: &str| format!("com/acme/Use.java::com/acme/Use.{name}");
    for (caller, id) in [
        ("a", "ext::java.util.List.stream"),
        ("a", "ext::java.util.stream.Stream.count"),
        ("b", "ext::java.util.Map.values"),
        ("b", "ext::java.util.Collection.forEach"),
        ("b", "ext::java.io.PrintStream.println"),
        ("d", "ext::java.lang.String.toUpperCase"),
        ("d", "ext::java.lang.String.length"),
    ] {
        assert!(
            dag.edges
                .iter()
                .any(|edge| edge.from == from(caller) && edge.to == id),
            "missing {caller} -> {id}: {:?}",
            dag.edges
        );
    }
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to.contains("stream.count") || edge.to.ends_with("Map.forEach")),
        "{:?}",
        dag.edges
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA-8: a generic identity (`<T> T checkNotNull(T ref, ..)`, `Objects.requireNonNull`)
/// has its argument's type, so a call on its result resolves; a generic method whose `T`
/// comes from no parameter does not take an argument's type.
#[test]
fn java_generic_identity_returns_its_argument_type() {
    let dag = build_calls_dag(
        "java_generic_identity_returns_its_argument_type",
        &[
            (
                "src/main/java/com/acme/Util.java",
                "package com.acme;\n\npublic final class Util {\n    static <T> T checkNotNull(T ref, String msg) { return ref; }\n    static <T> T make(String name) { return null; }\n}\n",
            ),
            (
                "src/main/java/com/acme/Repo.java",
                "package com.acme;\n\npublic class Repo { void save() {} }\n",
            ),
            (
                "src/main/java/com/acme/Use.java",
                "package com.acme;\n\nimport java.util.Objects;\n\npublic class Use {\n    void a(Repo r) { Util.checkNotNull(r, \"r\").save(); }\n    void b(Repo r) { Objects.requireNonNull(r).save(); }\n    void d(Repo r) { var x = Util.checkNotNull(r, \"r\"); x.save(); }\n    void e(Repo r) { Util.make(\"r\").save(); }\n}\n",
            ),
        ],
    );
    for caller in ["Use.a", "Use.b", "Use.d"] {
        assert_edge(&dag, caller, "Repo.save");
    }
    assert_no_edge_any_confidence(&dag, "Use.e", "Repo.save");
}

/// JAVA-9: `valueOf` on a workspace enum returns the enum, and the methods every enum gets
/// are `java.lang.Enum`'s stdlib boundaries, not `provided` dependencies.
#[test]
fn java_enum_value_of_returns_the_enum_and_is_stdlib() {
    let dag = build_calls_dag(
        "java_enum_value_of_returns_the_enum_and_is_stdlib",
        &[
            (
                "src/main/java/com/acme/Color.java",
                "package com.acme;\n\npublic enum Color {\n    RED, GREEN;\n    void paint() {}\n}\n",
            ),
            (
                "src/main/java/com/acme/Use.java",
                "package com.acme;\n\npublic class Use {\n    void a(String s) { Color.valueOf(s).paint(); }\n    void c(Color c) { c.ordinal(); }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "Use.a", "Color.paint");
    assert_edge(&dag, "Use.a", "ext::java.lang.Enum.valueOf");
    assert_edge(&dag, "Use.c", "ext::java.lang.Enum.ordinal");
    assert_no_edge_any_confidence(&dag, "Use.a", "ext::provided.com/acme/Color.valueOf");
    assert!(
        dag.external_boundaries
            .iter()
            .filter(|ext| ext.id.starts_with("ext::java.lang.Enum."))
            .all(|ext| ext.kind == ExternalKind::Stdlib),
        "enum methods are stdlib boundaries"
    );
}

/// JAVA-6: a call on the element of an external collection of a type parameter
/// (`List<T>.get(0).bark()`) is an opaque step under `List.get`, never a boundary named
/// `List.bark`, while a concrete element type (`List<Dog>`) still resolves.
#[test]
fn java_external_collection_element_of_type_param_is_unresolved() {
    let dag = build_calls_dag(
        "java_external_collection_element_of_type_param_is_unresolved",
        &[
            (
                "src/main/java/com/acme/Dog.java",
                "package com.acme;\n\npublic class Dog { void bark() {} }\n",
            ),
            (
                "src/main/java/com/acme/Kennel.java",
                "package com.acme;\n\nimport java.util.*;\n\npublic class Kennel<T> {\n    List<T> items;\n    List<Dog> dogs;\n    void a() { items.get(0).bark(); }\n    void d() { dogs.get(0).bark(); }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "Kennel.d", "Dog.bark");
    for id in ["ext::java.util.List.bark", "ext::java.util.List.get.bark"] {
        assert_no_edge_any_confidence(&dag, "Kennel.a", id);
    }
    uhdiff_test_harness::assert_opaque_chain(
        &dag,
        "Kennel.java",
        "bark()",
        "ext::java.util.List.get",
        ExternalKind::Stdlib,
    );
}

/// JAVA-1: a bare call in a nested class searches the nested class's whole hierarchy before
/// the enclosing class (JLS 15.12.1), even when its supertype is declared in another file;
/// a JDK superclass that declares the name takes the call (its boundary, nothing further
/// out), one whose members are not known makes the enclosing class's method only possible;
/// a workspace hierarchy without the name keeps the enclosing class's method certain.
#[test]
fn java_nested_class_bare_call_searches_cross_file_supertypes_first() {
    let dag = build_calls_dag(
        "java_nested_class_bare_call_searches_cross_file_supertypes_first",
        &[
            (
                "com/acme/Base.java",
                "package com.acme;\npublic class Base { void close() {} }\n",
            ),
            (
                "com/acme/Plain.java",
                "package com.acme;\npublic class Plain { void base() {} }\n",
            ),
            (
                "com/acme/Outer.java",
                "package com.acme;\npublic class Outer {\n    void close() {}\n    boolean cancel() { return true; }\n    void helper() {}\n    class Inner extends Base { void f() { close(); } }\n    class Task extends java.util.TimerTask { public void run() { cancel(); } }\n    class Ctx extends javax.naming.InitialContext { void h() throws Exception { close(); } }\n    class Inner3 extends Plain { void g() { helper(); } }\n    Base make() { return new Base() { void shutdown() { close(); } }; }\n    Runnable task() { return new Runnable() { public void run() { helper(); } }; }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "com/acme/Outer$Inner.f", "com/acme/Base.close");
    assert_no_edge_any_confidence(&dag, "com/acme/Outer$Inner.f", "com/acme/Outer.close");
    assert_edge(&dag, "com/acme/Outer$1.shutdown", "com/acme/Base.close");
    assert_no_edge_any_confidence(&dag, "com/acme/Outer$1.shutdown", "com/acme/Outer.close");
    // `TimerTask` declares `cancel()`: the nested class is the one searched (JLS 15.12.1),
    // so the enclosing class's `cancel()` is never called.
    assert_no_edge_any_confidence(&dag, "com/acme/Outer$Task.run", "com/acme/Outer.cancel");
    assert!(
        dag.edges
            .iter()
            .any(|edge| edge.from.ends_with("Outer$Task.run")
                && edge.to == "ext::java.util.TimerTask.cancel"),
        "{:?}",
        dag.edges
    );
    // A JDK base outside the generated table: its members are unknown, so the enclosing
    // class's method is only possible and no boundary is invented.
    assert_edge_confidence(
        &dag,
        "com/acme/Outer$Ctx.h",
        "com/acme/Outer.close",
        Confidence::Possible,
    );
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to.contains("InitialContext.close")),
        "{:?}",
        dag.edges
    );
    assert_edge_confidence(
        &dag,
        "com/acme/Outer$Inner3.g",
        "com/acme/Outer.helper",
        Confidence::Certain,
    );
    // `Runnable`'s members are known: none is named `helper`.
    assert_edge_confidence(
        &dag,
        "com/acme/Outer$2.run",
        "com/acme/Outer.helper",
        Confidence::Certain,
    );
}

/// JAVA-1: a bare field in a nested class is the nested class's inherited field when a
/// supertype in another file declares it, and the enclosing instance's otherwise (also
/// through a chain on an enclosing method's result).
#[test]
fn java_nested_class_bare_field_prefers_cross_file_inherited_field() {
    let dag = build_calls_dag(
        "java_nested_class_bare_field_prefers_cross_file_inherited_field",
        &[
            (
                "com/acme/Repo.java",
                "package com.acme;\npublic class Repo { void save() {} }\n",
            ),
            (
                "com/acme/Other.java",
                "package com.acme;\npublic class Other { void save() {} }\n",
            ),
            (
                "com/acme/BaseHolder.java",
                "package com.acme;\npublic class BaseHolder { protected Other repo; }\n",
            ),
            (
                "com/acme/Plain.java",
                "package com.acme;\npublic class Plain { void base() {} }\n",
            ),
            (
                "com/acme/Outer.java",
                "package com.acme;\npublic class Outer {\n    Repo repo;\n    Repo getRepo() { return repo; }\n    class Inner2 extends BaseHolder { void f() { repo.save(); } }\n    class Inner3 extends Plain { void g() { repo.save(); } void h() { getRepo().save(); } }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "com/acme/Outer$Inner2.f", "com/acme/Other.save");
    assert_no_edge_any_confidence(&dag, "com/acme/Outer$Inner2.f", "com/acme/Repo.save");
    assert_edge_confidence(
        &dag,
        "com/acme/Outer$Inner3.g",
        "com/acme/Repo.save",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "com/acme/Outer$Inner3.h",
        "com/acme/Repo.save",
        Confidence::Certain,
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA-2: every static import on demand is consulted, also in a class with a superclass:
/// the workspace class declaring the name wins, a single external owner is the boundary,
/// and the superclass's own methods still come first.
#[test]
fn java_static_imports_on_demand_are_all_consulted() {
    let dag = uhdiff_test_harness::build_calls_dag_with_tests(
        "java_static_imports_on_demand_are_all_consulted",
        &registry(),
        &[
            (
                "com/acme/Asserts.java",
                "package com.acme;\npublic class Asserts { public static void assertOk(Object o) {} }\n",
            ),
            (
                "com/acme/Fixtures.java",
                "package com.acme;\npublic class Fixtures { public static Object sample() { return null; } }\n",
            ),
            (
                "com/acme/BaseTest.java",
                "package com.acme;\npublic class BaseTest { protected void setUp() {} }\n",
            ),
            (
                "com/acme/FooTest.java",
                "package com.acme;\nimport static com.acme.Asserts.*;\nimport static com.acme.Fixtures.*;\nimport static org.mockito.Mockito.*;\npublic class FooTest { void t() { assertOk(sample()); verify(null); } }\n",
            ),
            (
                "com/acme/BarTest.java",
                "package com.acme;\nimport static com.acme.Asserts.*;\nimport static org.junit.jupiter.api.Assertions.*;\npublic class BarTest extends BaseTest { void t() { setUp(); assertOk(this); assertEquals(1, 1); } }\n",
            ),
        ],
    );
    assert_edge(&dag, "com/acme/FooTest.t", "com/acme/Asserts.assertOk");
    assert_edge(&dag, "com/acme/FooTest.t", "com/acme/Fixtures.sample");
    assert_edge(&dag, "com/acme/BarTest.t", "com/acme/BaseTest.setUp");
    assert_edge_confidence(
        &dag,
        "com/acme/BarTest.t",
        "com/acme/Asserts.assertOk",
        Confidence::Certain,
    );
    for (from, id) in [
        ("FooTest.t", "ext::org.mockito.Mockito.verify"),
        (
            "BarTest.t",
            "ext::org.junit.jupiter.api.Assertions.assertEquals",
        ),
    ] {
        assert!(
            dag.edges
                .iter()
                .any(|edge| edge.from.ends_with(from) && edge.to == id),
            "missing {from} -> {id}: {:?}",
            dag.edges
        );
    }
    assert!(
        !dag.edges.iter().any(|edge| edge.to.contains("provided")),
        "{:?}",
        dag.edges
    );
}

/// JAVA-3: a type of the file's own package shadows an implicitly imported `java.lang` type
/// and a type of an on-demand JDK import (JLS 6.4.1); without one, the JDK type is used.
#[test]
fn java_same_package_type_shadows_java_lang_and_on_demand_jdk_types() {
    let dag = build_calls_dag(
        "java_same_package_type_shadows_java_lang_and_on_demand_jdk_types",
        &[
            (
                "com/acme/Error.java",
                "package com.acme;\npublic class Error { static void run() {} }\n",
            ),
            (
                "com/acme/Thread.java",
                "package com.acme;\npublic class Thread { static void run() {} }\n",
            ),
            (
                "com/acme/Objects.java",
                "package com.acme;\npublic class Objects { static boolean equals(Object a, Object b) { return false; } }\n",
            ),
            (
                "com/acme/A.java",
                "package com.acme;\nimport java.util.*;\npublic class A { void x() { Error.run(); Thread.run(); Objects.equals(1, 2); Math.abs(1); } }\n",
            ),
            (
                "com/other/B.java",
                "package com.other;\nimport java.util.*;\npublic class B { void x() { Objects.equals(1, 2); Thread.currentThread(); } }\n",
            ),
        ],
    );
    assert_edge(&dag, "com/acme/A.x", "com/acme/Error.run");
    assert_edge(&dag, "com/acme/A.x", "com/acme/Thread.run");
    assert_edge(&dag, "com/acme/A.x", "com/acme/Objects.equals");
    for (from, id) in [
        ("com/acme/A.x", "ext::java.lang.Math.abs"),
        ("com/other/B.x", "ext::java.util.Objects.equals"),
        ("com/other/B.x", "ext::java.lang.Thread.currentThread"),
    ] {
        assert!(
            dag.edges
                .iter()
                .any(|edge| edge.from.ends_with(from) && edge.to == id),
            "missing {from} -> {id}: {:?}",
            dag.edges
        );
    }
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.from.ends_with("com/acme/A.x")
                && edge.to.starts_with("ext::")
                && !edge.to.contains("Math")),
        "{:?}",
        dag.edges
    );
}

/// JAVA-4: an overload is chosen by the type of an argument that is another call's result
/// (`add(Spec.of(n))`), so convenience overloads delegating to each other form no fake
/// recursive group.
#[test]
fn java_overload_narrowed_by_call_result_argument() {
    let dag = build_calls_dag(
        "java_overload_narrowed_by_call_result_argument",
        &[
            (
                "com/acme/Spec.java",
                "package com.acme;\npublic class Spec { static Spec of(Name n) { return new Spec(); } }\n",
            ),
            (
                "com/acme/Name.java",
                "package com.acme;\npublic class Name {\n    static Name get(Class<?> c) { return new Name(); }\n    static Name get(String s) { return new Name(); }\n}\n",
            ),
            (
                "com/acme/Builder.java",
                "package com.acme;\npublic class Builder {\n    Builder add(Spec s) { return this; }\n    Builder add(Name n) { return add(Spec.of(n)); }\n    Builder add(Class<?> c) { return add(Name.get(c)); }\n}\n",
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "com/acme/Builder.add#4",
        "com/acme/Builder.add#3",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "com/acme/Builder.add#5",
        "com/acme/Builder.add#4",
        Confidence::Certain,
    );
    for (from, to) in [
        ("com/acme/Builder.add#4", "com/acme/Builder.add#4"),
        ("com/acme/Builder.add#4", "com/acme/Builder.add#5"),
        ("com/acme/Builder.add#5", "com/acme/Builder.add#5"),
    ] {
        assert_no_edge_any_confidence(&dag, from, to);
    }
    assert!(
        !dag.nodes.iter().any(|node| node.id.starts_with("scc::")),
        "{:?}",
        dag.nodes.iter().map(|node| &node.id).collect::<Vec<_>>()
    );
}

/// JAVA-6: the element of a `List<T>` / `Map<K, T>` with `T extends Shape` is a `Shape`.
#[test]
fn java_collection_element_of_bounded_type_parameter_uses_the_bound() {
    let dag = build_calls_dag(
        "java_collection_element_of_bounded_type_parameter_uses_the_bound",
        &[
            (
                "com/acme/Shape.java",
                "package com.acme;\npublic class Shape { double area() { return 0; } }\n",
            ),
            (
                "com/acme/Box.java",
                "package com.acme;\nimport java.util.List;\nimport java.util.Map;\npublic class Box<T extends Shape> {\n    List<T> all;\n    Map<String, T> byName;\n    void g2() { all.get(0).area(); }\n    void g4(List<T> ps) { ps.get(0).area(); }\n    void g5() { byName.get(\"x\").area(); }\n    <S extends Shape> void g6(List<S> ss) { ss.get(0).area(); }\n}\n",
            ),
        ],
    );
    for caller in ["g2", "g4", "g5", "g6"] {
        assert_edge(
            &dag,
            &format!("com/acme/Box.{caller}"),
            "com/acme/Shape.area",
        );
    }
    assert!(
        !dag.edges.iter().any(|edge| edge.to.ends_with("List.area")),
        "{:?}",
        dag.edges
    );
}

/// JAVA-7: two local classes of one name in different methods are distinct types
/// (javac's `Outer$1Local`, `Outer$2Local`); each method calls its own.
#[test]
fn java_same_named_local_classes_stay_apart() {
    let dag = build_calls_dag(
        "java_same_named_local_classes_stay_apart",
        &[(
            "com/acme/Outer.java",
            "package com.acme;\npublic class Outer {\n    void m1() { class Local { void go() { a(); } } new Local().go(); }\n    void m2() { class Local { void go() { b(); } } new Local().go(); }\n    void a() {}\n    void b() {}\n}\n",
        )],
    );
    assert_edge_confidence(
        &dag,
        "com/acme/Outer.m1",
        "com/acme/Outer$1Local.go",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "com/acme/Outer.m2",
        "com/acme/Outer$2Local.go",
        Confidence::Certain,
    );
    assert_no_edge_any_confidence(&dag, "com/acme/Outer.m1", "com/acme/Outer$2Local.go");
    assert_no_edge_any_confidence(&dag, "com/acme/Outer.m2", "com/acme/Outer$1Local.go");
    assert_edge(&dag, "com/acme/Outer$1Local.go", "com/acme/Outer.a");
    assert!(
        !dag.edges.iter().any(|edge| edge.to.starts_with("ext::")),
        "{:?}",
        dag.edges
    );
}

/// JAVA-14: a conditional receiver whose arms have one type is that type, and a
/// try-with-resources statement calls each resource's `close()`.
#[test]
fn java_conditional_receiver_and_try_with_resources_close() {
    let dag = build_calls_dag(
        "java_conditional_receiver_and_try_with_resources_close",
        &[
            (
                "com/acme/Res.java",
                "package com.acme;\npublic class Res implements AutoCloseable {\n    static Res open() { return new Res(); }\n    void read() {}\n    public void close() {}\n}\n",
            ),
            (
                "com/acme/Use.java",
                "package com.acme;\npublic class Use {\n    Res held;\n    void a() { try (var r = Res.open(); Res r2 = Res.open()) { r.read(); } }\n    void b() { try (held) { } }\n    void c(boolean f) { (f ? held : new Res()).read(); }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "com/acme/Use.a", "com/acme/Res.close");
    assert_edge(&dag, "com/acme/Use.b", "com/acme/Res.close");
    assert_edge(&dag, "com/acme/Use.c", "com/acme/Res.read");
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// A class named by one capital letter (`B.mk()`) is a type, not a field of `this`, in a
/// method and in initializers; static blocks and static field initializers run in one
/// `static_init`.
#[test]
fn java_single_letter_class_and_static_blocks_in_one_initializer() {
    let dag = build_calls_dag(
        "java_single_letter_class_and_static_blocks_in_one_initializer",
        &[
            (
                "com/acme/B.java",
                "package com.acme;\npublic class B { static B mk() { return new B(); } void go() {} }\n",
            ),
            (
                "com/acme/A.java",
                "package com.acme;\npublic class A {\n    static final B X = B.mk();\n    static { B.mk().go(); }\n    B y = B.mk();\n    void f() { B.mk(); }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "com/acme/A.f", "com/acme/B.mk");
    assert_edge(&dag, "com/acme/A.static_init", "com/acme/B.mk");
    assert_edge(&dag, "com/acme/A.static_init", "com/acme/B.go");
    assert_edge(&dag, "com/acme/A.instance_init", "com/acme/B.mk");
    assert_eq!(
        dag.nodes
            .iter()
            .filter(|node| node.id.contains("A.static_init"))
            .count(),
        1,
        "{:?}",
        dag.nodes.iter().map(|node| &node.id).collect::<Vec<_>>()
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA-2 / JAVA-8: a chain on a statically imported generic identity in a class whose
/// superclass is in another file (`checkNotNull(raw, "raw").annotated()`) is retried on the
/// imported class and takes the argument's type.
#[test]
fn java_chain_on_static_imported_identity_in_subclass() {
    let dag = build_calls_dag(
        "java_chain_on_static_imported_identity_in_subclass",
        &[
            (
                "com/acme/Util.java",
                "package com.acme;\npublic class Util { static <T> T checkNotNull(T r, String m) { return r; } }\n",
            ),
            (
                "com/acme/Name.java",
                "package com.acme;\npublic class Name { Name annotated() { return this; } }\n",
            ),
            (
                "com/acme/Base.java",
                "package com.acme;\npublic class Base { }\n",
            ),
            (
                "com/acme/P.java",
                "package com.acme;\nimport static com.acme.Util.checkNotNull;\npublic class P extends Base { Name n; P(Name raw) { this.n = checkNotNull(raw, \"x\").annotated(); } }\n",
            ),
        ],
    );
    assert_edge(&dag, "com/acme/P.P", "com/acme/Util.checkNotNull");
    assert_edge(&dag, "com/acme/P.P", "com/acme/Name.annotated");
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA-1 / JAVA-2: a JDK interface with a known method set (`Comparable`) among the bases
/// of a class whose superclass is in another file hides no statically imported method: the
/// call is the imported one, certain, and never a boundary of `Comparable`.
#[test]
fn java_known_jdk_base_does_not_hide_static_import() {
    let dag = build_calls_dag(
        "java_known_jdk_base_does_not_hide_static_import",
        &[
            (
                "com/acme/Util.java",
                "package com.acme;\npublic class Util { static void checkArgument(boolean b) {} }\n",
            ),
            (
                "com/acme/TypeName.java",
                "package com.acme;\npublic class TypeName { }\n",
            ),
            (
                "com/acme/ClassName.java",
                "package com.acme;\nimport static com.acme.Util.checkArgument;\npublic class ClassName extends TypeName implements Comparable<ClassName> {\n    void f() { checkArgument(true); }\n    public int compareTo(ClassName o) { return 0; }\n}\n",
            ),
            (
                "com/acme/Task.java",
                "package com.acme;\nimport static com.acme.Util.checkArgument;\npublic class Task extends TypeName implements java.util.concurrent.Callable<String> {\n    void f() { checkArgument(true); }\n    public String call() { return \"\"; }\n}\n",
            ),
        ],
    );
    for caller in ["com/acme/ClassName.f", "com/acme/Task.f"] {
        assert_edge_confidence(
            &dag,
            caller,
            "com/acme/Util.checkArgument",
            Confidence::Certain,
        );
    }
    assert!(
        !dag.edges.iter().any(|edge| edge.to.starts_with("ext::")),
        "{:?}",
        dag.edges
    );
}

/// The dispatch kind of the edge `from -> to` (ids ending in `.from` / `.to`), if any.
fn edge_dispatch(dag: &Dag, from: &str, to: &str) -> Option<DispatchKind> {
    let names = |id: &str, name: &str| id.ends_with(&format!("/{name}"));
    dag.edges
        .iter()
        .chain(&dag.intra_scc_edges)
        .find(|edge| {
            names(edge.from_member.as_deref().unwrap_or(&edge.from), from)
                && names(edge.to_member.as_deref().unwrap_or(&edge.to), to)
        })
        .map(|edge| edge.dispatch)
}

/// Whether some edge targets an `ext::` id containing `part`.
fn has_external(dag: &Dag, part: &str) -> bool {
    dag.edges
        .iter()
        .any(|edge| edge.to.starts_with("ext::") && edge.to.contains(part))
}

/// R1 (JLS 15.12.1): an anonymous `Thread` or `Runnable` body calling a name its JDK base
/// does not declare reaches the enclosing class's method, certainly, with no invented
/// `ext::java.lang.Thread.helper`.
#[test]
fn java_outer_member_beats_jdk_base_without_it() {
    let dag = build_calls_dag(
        "java_outer_member_beats_jdk_base_without_it",
        &[(
            "com/acme/Outer.java",
            "package com.acme;\npublic class Outer {\n    void helper() {}\n    void go() {\n        new Thread() { public void run() { helper(); } }.start();\n        Runnable r = new Runnable() { public void run() { helper(); } };\n    }\n}\n",
        )],
    );
    assert_edge_confidence(&dag, "Outer$1.run", "Outer.helper", Confidence::Certain);
    assert_edge_confidence(&dag, "Outer$2.run", "Outer.helper", Confidence::Certain);
    assert!(!has_external(&dag, ".helper"), "{:?}", dag.edges);
}

/// R1: with a third-party base whose members are unknown, a statically imported name may be
/// the base's: the import's target is possible, never a slash-form or invented base id.
#[test]
fn java_static_import_under_third_party_base_is_possible() {
    let dag = build_calls_dag(
        "java_static_import_under_third_party_base_is_possible",
        &[(
            "Foo.java",
            "import static java.util.Objects.requireNonNull;\nimport org.junit.rules.ExternalResource;\npublic class Foo extends ExternalResource {\n    void a(Object o) { requireNonNull(o); }\n}\n",
        )],
    );
    assert_edge_confidence(
        &dag,
        "Foo.a",
        "ext::java.util.Objects.requireNonNull",
        Confidence::Possible,
    );
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.to.starts_with("ext::") && edge.to.contains('/')),
        "{:?}",
        dag.edges
    );
}

/// R1 / JAVA3-3: `java.lang.Object` methods a class does not declare are
/// `ext::java.lang.Object.<m>`, typed onward (`toString().trim()`), never `ext::provided`.
#[test]
fn java_object_methods_are_java_lang_object() {
    let dag = build_calls_dag(
        "java_object_methods_are_java_lang_object",
        &[(
            "com/acme/P.java",
            "package com.acme;\npublic class P {\n    int b() { return hashCode(); }\n    String f(P o) { return o.toString().trim(); }\n}\n",
        )],
    );
    assert_external_edge(&dag, "P.b", "ext::java.lang.Object.hashCode");
    assert_external_edge(&dag, "P.f", "ext::java.lang.Object.toString");
    assert_external_edge(&dag, "P.f", "ext::java.lang.String.trim");
    assert!(!has_external(&dag, "provided"), "{:?}", dag.edges);
}

/// R2: an argument typed through the JDK return table (`getEnclosingClass()` is a `Class`)
/// picks the `Class` overload of a recursive call, certainly.
#[test]
fn java_jdk_typed_argument_picks_self_overload() {
    let dag = build_calls_dag(
        "java_jdk_typed_argument_picks_self_overload",
        &[(
            "com/acme/Name.java",
            "package com.acme;\npublic class Name {\n    static Name get(Class<?> c) { return get(c.getEnclosingClass()); }\n    static Name get(java.lang.reflect.Type t) { return null; }\n    static Name get(String s) { return null; }\n}\n",
        )],
    );
    assert_edge_confidence(&dag, "Name.get#3", "Name.get#3", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Name.get#3", "Name.get#5");
}

/// R3: a private method of a base class is not inherited, so an inner class's bare call
/// reaches the enclosing class's method of that name.
#[test]
fn java_private_base_method_is_not_inherited() {
    let dag = build_calls_dag(
        "java_private_base_method_is_not_inherited",
        &[
            (
                "com/acme/Base.java",
                "package com.acme;\npublic class Base {\n    private void secret() {}\n}\n",
            ),
            (
                "com/acme/Outer.java",
                "package com.acme;\npublic class Outer {\n    void secret() {}\n    class A extends Base { void f() { secret(); } }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "Outer$A.f", "Outer.secret");
    assert_no_edge_any_confidence(&dag, "Outer$A.f", "Base.secret");
}

/// JAVA3-1 / JAVA3-6: a collection's element type survives a getter chain, a local holding
/// it, `var` with `new ArrayList<Pet>()` and `Optional.of(pet)`.
#[test]
fn java_generic_element_types_through_chains() {
    let dag = build_calls_dag(
        "java_generic_element_types_through_chains",
        &[
            (
                "com/acme/Pet.java",
                "package com.acme;\npublic class Pet {\n    public void feed() {}\n    public String getType() { return \"\"; }\n}\n",
            ),
            (
                "com/acme/Owner.java",
                "package com.acme;\nimport java.util.List;\npublic class Owner {\n    public List<Pet> getPets() { return null; }\n}\n",
            ),
            (
                "com/acme/Use.java",
                "package com.acme;\nimport java.util.*;\npublic class Use {\n    void a(Owner o) { o.getPets().get(0).feed(); }\n    void b(Owner o) { o.getPets().get(0).getType().trim(); }\n    void c() { var ps = new ArrayList<Pet>(); ps.get(0).feed(); }\n    void d(Pet pet) { var op = Optional.of(pet); op.get().feed(); }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "Use.a", "Pet.feed");
    assert_edge(&dag, "Use.b", "Pet.getType");
    assert_external_edge(&dag, "Use.b", "ext::java.lang.String.trim");
    assert_edge(&dag, "Use.c", "Pet.feed");
    assert_edge(&dag, "Use.d", "Pet.feed");
}

/// JAVA3-2: a field declared as a bounded type parameter holds the subclass's type argument;
/// a call through a bound interface no type declares the method of is not fanned out.
#[test]
fn java_inherited_generic_field_is_substituted() {
    let dag = build_calls_dag(
        "java_inherited_generic_field_is_substituted",
        &[
            (
                "com/acme/Entity.java",
                "package com.acme;\npublic interface Entity { int id(); }\n",
            ),
            (
                "com/acme/User.java",
                "package com.acme;\npublic class User implements Entity {\n    public int id() { return 1; }\n    public void greet() {}\n}\n",
            ),
            (
                "com/acme/Order.java",
                "package com.acme;\npublic class Order implements Entity {\n    public int id() { return 2; }\n    public void greet() {}\n}\n",
            ),
            (
                "com/acme/Base.java",
                "package com.acme;\npublic class Base<T extends Entity> {\n    protected T cur;\n}\n",
            ),
            (
                "com/acme/Repo.java",
                "package com.acme;\npublic class Repo extends Base<User> {\n    void a() { cur.greet(); }\n    int k() { return cur.id(); }\n}\n",
            ),
        ],
    );
    assert_edge_confidence(&dag, "Repo.a", "User.greet", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Repo.a", "Order.greet");
    assert_edge(&dag, "Repo.k", "User.id");
}

/// JAVA3-4: `Iface.super.m()` runs that interface's default, never an override.
#[test]
fn java_interface_super_call_is_non_virtual() {
    let dag = build_calls_dag(
        "java_interface_super_call_is_non_virtual",
        &[
            (
                "com/acme/A.java",
                "package com.acme;\npublic interface A { default void hi() {} }\n",
            ),
            (
                "com/acme/B.java",
                "package com.acme;\npublic class B implements A {\n    public void hi() { A.super.hi(); }\n}\n",
            ),
        ],
    );
    assert_eq!(
        edge_dispatch(&dag, "B.hi", "A.hi"),
        Some(DispatchKind::NonVirtual),
        "{:?}",
        (&dag.edges, &dag.intra_scc_edges, &dag.unresolved_internal)
    );
}

/// JAVA3-5: a method reference names a method without calling it: a `function_ref` edge,
/// and a JDK method it names is still its boundary.
#[test]
fn java_method_references_are_function_refs() {
    let dag = build_calls_dag(
        "java_method_references_are_function_refs",
        &[(
            "com/acme/M.java",
            "package com.acme;\nimport java.util.List;\npublic class M {\n    void work(String s) {}\n    void a(List<String> xs) { xs.forEach(this::work); xs.forEach(System.out::println); }\n}\n",
        )],
    );
    assert_eq!(
        edge_dispatch(&dag, "M.a", "M.work"),
        Some(DispatchKind::FunctionRef),
        "{:?}",
        dag.edges
    );
    assert_external_edge(&dag, "M.a", "ext::java.io.PrintStream.println");
}

/// JAVA3-7: `split` returns a `String[]`, so its indexed element is a `String`.
#[test]
fn java_indexed_jdk_array_result_is_its_element() {
    let dag = build_calls_dag(
        "java_indexed_jdk_array_result_is_its_element",
        &[(
            "com/acme/A.java",
            "package com.acme;\npublic class A {\n    void c(String s) { s.split(\",\")[0].trim(); }\n}\n",
        )],
    );
    assert_external_edge(&dag, "A.c", "ext::java.lang.String.trim");
    assert!(!has_external(&dag, "split.trim"), "{:?}", dag.edges);
}

/// JAVA3-8: a lambda or method reference never passes to a `String` parameter, `null` binds
/// to the most specific overload, and a single applicable overload is certain.
#[test]
fn java_overloads_narrow_by_lambda_and_null() {
    let dag = build_calls_dag(
        "java_overloads_narrow_by_lambda_and_null",
        &[
            (
                "com/acme/Base.java",
                "package com.acme;\npublic class Base {\n    void put(Object o) {}\n}\n",
            ),
            (
                "com/acme/Ov.java",
                "package com.acme;\nimport java.util.function.Function;\npublic class Ov extends Base {\n    void put(String s) {}\n    void map(Function<String, Integer> f) {}\n    void map(String s) {}\n    void c13() { map(String::length); }\n    void c14() { map(s -> 1); }\n    void c16() { put(null); }\n    void c01() { put(\"a\"); }\n}\n",
            ),
        ],
    );
    assert_edge_confidence(&dag, "Ov.c13", "Ov.map#5", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Ov.c13", "Ov.map#6");
    assert_edge_confidence(&dag, "Ov.c14", "Ov.map#5", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Ov.c14", "Ov.map#6");
    assert_edge_confidence(&dag, "Ov.c16", "Ov.put", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Ov.c16", "Base.put");
    assert_edge_confidence(&dag, "Ov.c01", "Ov.put", Confidence::Certain);
}

/// JAVA3-9: Lombok's constructor annotations, and `@Value`'s implied one, are constructors.
#[test]
fn java_lombok_constructors_are_callables() {
    let dag = build_calls_dag(
        "java_lombok_constructors_are_callables",
        &[
            (
                "com/acme/Dep.java",
                "package com.acme;\nimport lombok.AllArgsConstructor;\n@AllArgsConstructor\npublic class Dep {\n    private final String name;\n}\n",
            ),
            (
                "com/acme/Val.java",
                "package com.acme;\nimport lombok.Value;\n@Value\npublic class Val {\n    String name;\n}\n",
            ),
            (
                "com/acme/Use.java",
                "package com.acme;\npublic class Use {\n    void c() { new Dep(\"x\"); new Val(\"y\"); }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "Use.c", "Dep.Dep");
    assert_edge(&dag, "Use.c", "Val.Val");
}

/// R1: a method no workspace type declares, on a class whose only base is a JDK type
/// without it, is unresolved rather than an invented `ext::provided` id.
#[test]
fn java_undeclared_method_on_workspace_type_is_unresolved() {
    let dag = build_calls_dag(
        "java_undeclared_method_on_workspace_type_is_unresolved",
        &[(
            "com/acme/Plain.java",
            "package com.acme;\npublic class Plain {\n    Plain cur;\n    void p() { cur.greet(); }\n}\n",
        )],
    );
    assert_unresolved_reason(
        &dag,
        "Plain.java",
        "greet",
        "method not found on receiver type",
    );
    assert!(!has_external(&dag, "greet"), "{:?}", dag.edges);
}

/// Sources of [`java_opaque_external_chains_are_not_unresolved`] and
/// [`java_workspace_types_passing_through_external_code_get_possible_edges`].
const OPAQUE_CHAIN_SOURCES: &[(&str, &str)] = &[
    (
        "src/main/java/com/acme/Pet.java",
        "package com.acme;\n\npublic class Pet {\n    public void feed() {}\n    public Pet andExpect(Object o) { return this; }\n}\n",
    ),
    (
        "src/main/java/com/acme/PetRepo.java",
        "package com.acme;\n\nimport org.springframework.data.repository.CrudRepository;\n\npublic interface PetRepo extends CrudRepository<Pet, Integer> {\n    Pet findByName(String name);\n}\n",
    ),
    (
        "src/main/java/com/acme/Use.java",
        concat!(
            "package com.acme;\n\n",
            "import static org.assertj.core.api.Assertions.assertThat;\n",
            "import static org.mockito.Mockito.mock;\n",
            "import static org.mockito.Mockito.verify;\n\n",
            "import org.springframework.data.domain.Page;\n",
            "import org.springframework.http.ResponseEntity;\n",
            "import org.springframework.test.web.servlet.MockMvc;\n",
            "import org.springframework.web.client.RestClient;\n\n",
            "public class Use {\n",
            "    private PetRepo repo;\n",
            "    private RestClient restClient;\n",
            "    private MockMvc mockMvc;\n\n",
            "    void byId(Integer id) {\n",
            "        repo.findById(id).orElseThrow().feed();\n", // 18
            "    }\n\n",
            "    void mocks() {\n",
            "        verify(repo).findByName(\"a\");\n", // 22
            "        mock(PetRepo.class).findByName(\"b\");\n", // 23
            "    }\n\n",
            "    void page(Page<Pet> p) {\n",
            "        p.getContent().get(0).feed();\n", // 27
            "    }\n\n",
            "    void entity(ResponseEntity<Pet> r) {\n",
            "        r.getBody().feed();\n", // 31
            "    }\n\n",
            "    void coincidence(Pet pet, Pet other) {\n",
            "        assertThat(pet).isEqualTo(other);\n", // 35
            "        assertThat(pet).isNotNull().isEqualTo(other);\n", // 36
            "    }\n\n",
            "    void rest(Object dyn) {\n",
            "        restClient.get().uri(\"/x\").retrieve();\n", // 40
            "        mockMvc.perform(null).andExpect(null).andExpect(null);\n", // 41
            "        var made = restClient.post();\n",            // 42
            "        made.body(dyn).retrieve();\n",               // 43
            "    }\n",
            "}\n",
        ),
    ),
];

/// A method call on a value third-party code produced, whose type no source in the
/// workspace declares, is a step of an opaque external chain: one entry per chain under the
/// boundary it starts at, counted apart from unresolved calls, with one reason along the
/// whole chain (an element accessor such as `get()` and a local holding the value included).
#[test]
fn java_opaque_external_chains_are_not_unresolved() {
    use uhdiff_test_harness::assert_opaque_chain;

    let dag = build_calls_dag(
        "java_opaque_external_chains_are_not_unresolved",
        OPAQUE_CHAIN_SOURCES,
    );
    for (expression, head) in [
        (
            "this.restClient.get().uri().retrieve()",
            "ext::org.springframework.web.client.RestClient.get",
        ),
        (
            "this.mockMvc.perform().andExpect().andExpect()",
            "ext::org.springframework.test.web.servlet.MockMvc.perform",
        ),
        (
            "made.body().retrieve()",
            "ext::org.springframework.web.client.RestClient.post",
        ),
        (
            "org/assertj/core/api/Assertions.assertThat().isEqualTo()",
            "ext::org.assertj.core.api.Assertions.assertThat",
        ),
        (
            "org/assertj/core/api/Assertions.assertThat().isNotNull().isEqualTo()",
            "ext::org.assertj.core.api.Assertions.assertThat",
        ),
    ] {
        assert_opaque_chain(&dag, "Use.java", expression, head, ExternalKind::Dependency);
    }
    // One entry per chain: `get().uri().retrieve()` is two opaque calls after its head.
    let rest_chain = dag
        .opaque_external_chains
        .iter()
        .find(|chain| chain.line == 40)
        .map(|chain| (chain.expression.as_str(), chain.calls));
    assert_eq!(
        rest_chain,
        Some(("this.restClient.get().uri().retrieve()", 2)),
        "{:?}",
        dag.opaque_external_chains
    );
    // The head keeps its boundary edge.
    assert_edge(
        &dag,
        "Use.rest",
        "ext::org.springframework.web.client.RestClient.get",
    );
    assert_eq!(dag.stats.unresolved, 0, "{:?}", dag.unresolved_internal);
    assert_eq!(
        dag.stats.untyped_stdlib, 0,
        "{:?}",
        dag.opaque_external_chains
    );
}

/// A workspace type that flowed into external code (an argument, a class literal, a type
/// argument of the receiver's declared type or of a foreign base) and declares the method
/// called on what came back gets a possible `external-passthrough` edge: never a certain
/// one, and none for a fluent method of the external API named like a workspace method.
#[test]
fn java_workspace_types_passing_through_external_code_get_possible_edges() {
    use uhdiff_test_harness::{PossibleReason, assert_possible_edge};

    let dag = build_calls_dag(
        "java_workspace_types_passing_through_external_code_get_possible_edges",
        OPAQUE_CHAIN_SOURCES,
    );
    for (from, to) in [
        ("Use.byId", "Pet.feed"),
        ("Use.mocks", "PetRepo.findByName"),
        ("Use.page", "Pet.feed"),
        ("Use.entity", "Pet.feed"),
    ] {
        assert_possible_edge(&dag, from, to, PossibleReason::ExternalPassthrough);
        assert_no_certain_edge(&dag, from, to);
    }
    let mock_lines = dag
        .edges
        .iter()
        .find(|edge| edge.from.ends_with("Use.mocks") && edge.to.ends_with("PetRepo.findByName"))
        .map(|edge| edge.call_lines.clone());
    assert_eq!(mock_lines, Some(vec![22, 23]), "{:?}", dag.edges);
    // `assertThat(pet).isEqualTo(other)` runs AssertJ's method: `Pet` declares none of
    // that name, so no edge leaves `coincidence` for a workspace method.
    assert!(
        !dag.edges
            .iter()
            .any(|edge| edge.from.ends_with("Use.coincidence") && !edge.to.starts_with("ext::")),
        "{:?}",
        dag.edges
    );
    // Nothing of type `Pet` flowed into `mockMvc.perform(null)`: `Pet.andExpect` is not
    // what `andExpect` runs there.
    assert_no_edge_any_confidence(&dag, "Use.rest", "Pet.andExpect");
}

/// JAVA4-R2 (JLS 15.12.2): an argument converts to a parameter only by declared subtyping.
/// A class that declares no `List` supertype is no `List`, so `m(Spec...)` takes it; one
/// that extends `ArrayList` is a `List` and no `Spec`; one whose supertype is a library
/// type nothing is known of may be either, so both overloads stay possible.
#[test]
fn java_overloads_follow_declared_subtyping() {
    let dag = build_calls_dag(
        "java_overloads_follow_declared_subtyping",
        &[(
            "com/acme/K.java",
            "package com.acme;\nimport java.util.List;\npublic class K {\n  void m(List<Spec> l) {}\n  void m(Spec... s) {}\n  void a(Spec s) { m(s); }\n  void c(Spec s) { m(s, s); }\n  void d(List<Spec> l) { m(l); }\n  void e(Specs i) { m(i); }\n  void f(Ext x) { m(x); }\n  void o(Object o) {}\n  void o(Number n) {}\n  void g() { o(Integer.valueOf(1)); }\n  void h() { o(\"s\"); }\n}\nclass Spec {}\nclass Specs extends java.util.ArrayList<Spec> {}\nclass Ext extends org.lib.Thing {}\n",
        )],
    );
    assert_edge_confidence(&dag, "K.a", "K.m#5", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "K.a", "K.m#4");
    assert_edge_confidence(&dag, "K.c", "K.m#5", Confidence::Certain);
    assert_edge_confidence(&dag, "K.d", "K.m#4", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "K.d", "K.m#5");
    assert_edge_confidence(&dag, "K.e", "K.m#4", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "K.e", "K.m#5");
    for target in ["K.m#4", "K.m#5"] {
        assert_edge_confidence(&dag, "K.f", target, Confidence::Possible);
        assert_no_certain_edge(&dag, "K.f", target);
    }
    // The most specific applicable overload (JLS 15.12.2.5).
    assert_edge_confidence(&dag, "K.g", "K.o#12", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "K.g", "K.o#11");
    assert_edge_confidence(&dag, "K.h", "K.o#11", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "K.h", "K.o#12");
}

/// JAVA4-R2: an inherited generic overload stays a candidate beside a subclass method of
/// the name that does not override it: `g(String)` is no override of
/// `<T extends Number> g(T)`, nor `put(String)` of `Box<Integer>`'s `put(T)`.
#[test]
fn java_inherited_generic_overload_stays_a_candidate() {
    let dag = build_calls_dag(
        "java_inherited_generic_overload_stays_a_candidate",
        &[(
            "com/acme/G.java",
            "package com.acme;\npublic class G {\n  void g(String s) {}\n  <T extends Number> void g(T t) {}\n}\nclass Sub extends G {\n  void g(String s) {}\n  void b() { g(Integer.valueOf(1)); }\n  void c(Sub s) { s.g(\"x\"); }\n}\nclass Box<T> { void put(T t) {} }\nclass IntBox extends Box<Integer> {\n  void put(String s) {}\n  void u(IntBox b) { b.put(Integer.valueOf(1)); }\n  void v(IntBox b) { b.put(\"x\"); }\n}\nclass StrBox extends Box<String> {\n  void put(String s) {}\n  void w(StrBox b) { b.put(\"x\"); }\n}\n",
        )],
    );
    assert_edge_confidence(&dag, "Sub.b", "G.g#4", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Sub.b", "Sub.g");
    assert_edge_confidence(&dag, "Sub.c", "Sub.g", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Sub.c", "G.g#4");
    assert_edge_confidence(&dag, "IntBox.u", "Box.put", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "IntBox.u", "IntBox.put");
    assert_edge_confidence(&dag, "IntBox.v", "IntBox.put", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "IntBox.v", "Box.put");
    // `put(String)` overrides `Box<String>`'s `put(T)`: one method, not two overloads.
    assert_edge_confidence(&dag, "StrBox.w", "StrBox.put", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "StrBox.w", "Box.put");
}

/// JAVA4-4 (JLS 7.5.2): a JDK type imported on demand is that JDK type, not a type of the
/// current package: a bare call its subclass inherits is the JDK type's method.
#[test]
fn java_on_demand_jdk_base_is_the_jdk_type() {
    let dag = build_calls_dag(
        "java_on_demand_jdk_base_is_the_jdk_type",
        &[(
            "com/acme/Ui.java",
            "package com.acme;\nimport javax.swing.*;\nimport java.util.concurrent.*;\npublic class Ui extends JPanel {\n  void build() { add(new JLabel(\"x\")); repaint(); }\n}\nclass Job extends RecursiveTask<Integer> {\n  protected Integer compute() { fork(); return join(); }\n}\n",
        )],
    );
    for id in [
        "ext::javax.swing.JPanel.add",
        "ext::javax.swing.JPanel.repaint",
        "ext::javax.swing.JLabel.JLabel",
    ] {
        assert!(
            dag.edges
                .iter()
                .any(|edge| edge.from.ends_with("Ui.build") && edge.to == id),
            "{id}: {:?}",
            dag.edges
        );
    }
    assert_external_edge(
        &dag,
        "Job.compute",
        "java.util.concurrent.RecursiveTask.fork",
    );
    assert!(!has_external(&dag, "com.acme"), "{:?}", dag.edges);
}

/// JAVA4-5: `@RequiredArgsConstructor` takes the uninitialised `@NonNull` fields as well as
/// the final ones, and no others.
#[test]
fn java_lombok_required_args_include_non_null_fields() {
    let dag = build_calls_dag(
        "java_lombok_required_args_include_non_null_fields",
        &[
            (
                "com/acme/Svc.java",
                "package com.acme;\nimport lombok.NonNull;\nimport lombok.RequiredArgsConstructor;\n@RequiredArgsConstructor\npublic class Svc {\n    private final Repo repo;\n    @NonNull private String tag;\n    private int count;\n    @NonNull private String preset = \"p\";\n}\n",
            ),
            (
                "com/acme/Repo.java",
                "package com.acme;\npublic class Repo {}\n",
            ),
            (
                "com/acme/Use.java",
                "package com.acme;\npublic class Use {\n    void c(Repo r) { new Svc(r, \"t\"); }\n    void d(Repo r) { new Svc(r); }\n}\n",
            ),
        ],
    );
    assert_edge_confidence(&dag, "Use.c", "Svc.Svc", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.d", "Svc.Svc");
    assert_unresolved_reason(
        &dag,
        "Use.java",
        "Svc",
        "no overload accepts the argument count",
    );
}

/// JAVA4-R2: two types of one simple name are two types (`javax.lang.model.type.TypeVariable`
/// is no `java.lang.reflect.TypeVariable`), and a declaration that names no supertype is
/// still what its kind makes it: an annotation type is an `Annotation`, an enum an `Enum`.
#[test]
fn java_overloads_tell_same_named_types_and_implicit_supertypes() {
    let dag = build_calls_dag(
        "java_overloads_tell_same_named_types_and_implicit_supertypes",
        &[
            (
                "com/acme/Names.java",
                "package com.acme;\nimport java.lang.annotation.Annotation;\nimport javax.lang.model.type.TypeMirror;\nimport javax.lang.model.type.TypeVariable;\npublic class Names {\n  static void get(TypeMirror m) {}\n  static void get(TypeVariable v) {}\n  static void get(java.lang.reflect.TypeVariable<?> v) {}\n  static void of(Annotation a, boolean b) {}\n  static void of(String s, boolean b) {}\n  static void en(Enum<?> e) {}\n  static void en(Names n) {}\n}\n",
            ),
            (
                "com/acme/Use.java",
                "package com.acme;\nimport javax.lang.model.type.TypeVariable;\npublic class Use {\n  void a(TypeVariable v) { Names.get(v); }\n  void b(Mark m) { Names.of(m, true); }\n  void c(Color c) { Names.en(c); }\n}\n@interface Mark {}\nenum Color { RED }\n",
            ),
        ],
    );
    assert_edge_confidence(&dag, "Use.a", "Names.get#7", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.a", "Names.get#8");
    assert_no_edge_any_confidence(&dag, "Use.a", "Names.get#6");
    assert_edge_confidence(&dag, "Use.b", "Names.of#9", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.b", "Names.of#10");
    assert_edge_confidence(&dag, "Use.c", "Names.en#11", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.c", "Names.en#12");
}

/// JAVA4-1: a method a workspace interface has only from a library interface is that
/// library interface's (a `dependency` boundary), never an `interface` boundary named after
/// the workspace type; a method the workspace interface declares stays the workspace's.
#[test]
fn java_library_superinterface_method_is_the_librarys() {
    let dag = build_calls_dag(
        "java_library_superinterface_method_is_the_librarys",
        &[
            (
                "com/acme/PetRepo.java",
                "package com.acme;\nimport java.util.Optional;\nimport org.springframework.data.repository.CrudRepository;\npublic interface PetRepo extends CrudRepository<Pet, Integer> {\n  Optional<Pet> findByName(String n);\n}\n",
            ),
            (
                "com/acme/Pet.java",
                "package com.acme;\npublic class Pet { void feed() {} }\n",
            ),
            (
                "com/acme/Use.java",
                "package com.acme;\npublic class Use {\n  PetRepo repo;\n  void a(Pet p) { repo.save(p); }\n  void b() { repo.findByName(\"x\").get().feed(); }\n  void c(Local l) { l.run(); }\n}\ninterface Local extends Runnable {}\n",
            ),
        ],
    );
    let save = "ext::org.springframework.data.repository.CrudRepository.save";
    assert_edge(&dag, "Use.a", save);
    assert!(
        dag.external_boundaries
            .iter()
            .any(|boundary| boundary.id == save && boundary.kind == ExternalKind::Dependency),
        "{:?}",
        dag.external_boundaries
    );
    assert!(!has_external(&dag, "iface::"), "{:?}", dag.edges);
    assert_edge_confidence(&dag, "Use.b", "Pet.feed", Confidence::Certain);
    // `Runnable` is the JDK's, and `run` its method.
    assert_external_edge(&dag, "Use.c", "java.lang.Runnable.run");
}

/// JAVA4-2, JAVA4-3, JAVA3-1: a chain through JDK values keeps their type arguments
/// (`Optional.of(p).get()`, `stream().filter(..).findFirst().get()`, a map entry's value),
/// a JDK method a workspace class inherits returns what the JDK declares
/// (`getMessage().trim()`, the element of a class extending `ArrayList<Pet>`), and a method
/// inherited from a generic workspace base is typed by the `extends` clause's arguments.
#[test]
fn java_jdk_values_keep_their_type_arguments_along_a_chain() {
    let dag = build_calls_dag(
        "java_jdk_values_keep_their_type_arguments_along_a_chain",
        &[
            (
                "com/acme/Pet.java",
                "package com.acme;\npublic class Pet { void feed() {} Owner getOwner() { return null; } }\nclass Owner { void greet() {} }\nclass AppEx extends RuntimeException {}\nclass Bag extends java.util.ArrayList<Pet> {}\nclass Base<T> { java.util.List<T> all() { return null; } }\nclass Pets extends Base<Pet> {}\n",
            ),
            (
                "com/acme/Use.java",
                "package com.acme;\nimport java.util.*;\npublic class Use {\n  List<Pet> ps;\n  Map<String, Pet> byName;\n  void a(Pet p) { Optional.of(p).get().feed(); }\n  void b(Pet p) { Arrays.asList(p).get(0).feed(); }\n  void c() { ps.stream().filter(x -> true).findFirst().get().getOwner().greet(); }\n  void d() { for (Map.Entry<String, Pet> e : byName.entrySet()) { e.getValue().feed(); } }\n  void e(AppEx x) { x.getMessage().trim(); x.getCause().getMessage(); }\n  void f(Bag g) { g.get(0).feed(); g.iterator().next().feed(); }\n  void g(Pets r) { r.all().get(0).feed(); }\n  void h(List<? extends Pet> some) { some.get(0).feed(); }\n  void i() { ps.stream().map(p -> p.getOwner()).findFirst().get().greet(); }\n}\n",
            ),
        ],
    );
    for from in ["Use.a", "Use.b", "Use.d", "Use.f", "Use.g", "Use.h"] {
        assert_edge_confidence(&dag, from, "Pet.feed", Confidence::Certain);
    }
    assert_edge_confidence(&dag, "Use.c", "Pet.getOwner", Confidence::Certain);
    assert_edge_confidence(&dag, "Use.c", "Owner.greet", Confidence::Certain);
    for (from, id) in [
        ("Use.c", "java.util.stream.Stream.findFirst"),
        ("Use.c", "java.util.Optional.get"),
        ("Use.d", "java.util.Map.Entry.getValue"),
        ("Use.e", "java.lang.String.trim"),
        ("Use.e", "java.lang.Throwable.getMessage"),
        ("Use.f", "java.util.Iterator.next"),
    ] {
        assert_external_edge(&dag, from, id);
    }
    // What a lambda maps to is the type of the expression it returns: `p.getOwner()`.
    assert_edge(&dag, "Use.i", "Owner.greet");
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
    assert!(
        dag.edges
            .iter()
            .all(|edge| !edge.to.contains('/') || !edge.to.starts_with("ext::")),
        "an external id names its type by its dotted path: {:?}",
        dag.edges
    );
}

/// JAVA4-8: `new Plain()` on a class with only the implicit default constructor runs no
/// workspace code: it leaves no edge, and is counted as an implicit constructor, not lost.
#[test]
fn java_implicit_default_constructor_is_accounted_for() {
    use uhdiff_test_harness::{
        Suppression, assert_no_silent_calls, assert_suppressed, audit_calls,
    };

    let files = [(
        "com/acme/Use.java",
        "package com.acme;\nimport java.util.ArrayList;\nimport java.util.concurrent.RecursiveTask;\npublic class Use {\n  void a() { new Plain(); new Plain().go(); new Made(); new Sum(); new L(); }\n}\nclass Plain { void go() {} }\nclass Made { Made() {} }\nclass Sum extends RecursiveTask<Integer> { protected Integer compute() { return 0; } }\nclass L extends ArrayList<String> {}\n",
    )];
    let audit = audit_calls(
        "java_implicit_default_constructor_is_accounted_for",
        &registry(),
        &files,
    );
    assert_no_silent_calls(&audit);
    assert_suppressed(&audit, Suppression::ImplicitConstructor, 4);
    let dag = build_calls_dag("java_implicit_default_constructor_is_accounted_for", &files);
    assert_edge_confidence(&dag, "Use.a", "Made.Made", Confidence::Certain);
    assert_edge_confidence(&dag, "Use.a", "Plain.go", Confidence::Certain);
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// The model the generic-inference tests call into (`com.acme`), with `uses` as the body of
/// `com.acme.Use`.
fn inference_dag(test_name: &str, uses: &str) -> Dag {
    let use_file = format!(
        "package com.acme;\nimport java.util.*;\nimport java.util.concurrent.CompletableFuture;\nimport java.util.function.Function;\nimport java.util.function.Supplier;\nimport java.util.stream.Collectors;\nimport java.util.stream.Stream;\nimport org.lib.Lib;\npublic class Use {{\n  private List<Pet> pets = new ArrayList<>();\n  private Supplier<Owner> ownerSupplier;\n  private Pet one;\n  private boolean flag;\n  <T> T deadlined(Supplier<T> s) {{ return s.get(); }}\n  <T> T same(T t) {{ return t; }}\n  <A, R> R apply(A a, Function<A, R> f) {{ return f.apply(a); }}\n  <T> T fromJson(String json, Class<T> type) {{ return null; }}\n  <T> T fromJson(java.io.Reader json, Class<T> type) {{ return null; }}\n  <T> T pick(Object key, T fallback) {{ return fallback; }}\n  Pet convert(String s) {{ return new Pet(); }}\n{uses}}}\n"
    );
    build_calls_dag(
        test_name,
        &[
            (
                "com/acme/Pet.java",
                "package com.acme;\nimport java.util.List;\npublic class Pet {\n  public String getName() { return \"n\"; }\n  public Owner getOwner() { return new Owner(); }\n  public void feed() {}\n  public boolean isOk() { return true; }\n  public int age() { return 1; }\n  public List<Toy> items() { return null; }\n  public static Pet parse(String s) { return new Pet(); }\n}\n",
            ),
            (
                "com/acme/Owner.java",
                "package com.acme;\npublic class Owner {\n  public Address getAddress() { return new Address(); }\n  public void notifyOwner() {}\n}\n",
            ),
            (
                "com/acme/Address.java",
                "package com.acme;\npublic class Address {\n  public String format() { return \"\"; }\n  public void check() {}\n}\n",
            ),
            (
                "com/acme/Toy.java",
                "package com.acme;\npublic class Toy { public void squeak() {} }\n",
            ),
            (
                "com/acme/Animal.java",
                "package com.acme;\npublic abstract class Animal { public abstract void speak(); }\nclass Dog extends Animal { public void speak() {} }\nclass Cat extends Animal { public void speak() {} }\nclass Runner { public void run() {} }\n",
            ),
            ("com/acme/Use.java", &use_file),
        ],
    )
}

/// Round 3b item 1: the type parameters of a workspace generic method are inferred from
/// its arguments (a value, a lambda's result, a method reference's, a declared functional
/// type, a class literal for `Class<T>`), so the chain on its result is typed; what the
/// arguments do not fix stays unknown, never a guess.
#[test]
fn java_generic_method_type_arguments_are_inferred_from_arguments() {
    let dag = inference_dag(
        "java_generic_method_type_arguments_are_inferred_from_arguments",
        "  void a01() { deadlined(() -> one).feed(); }\n  void a02() { deadlined(ownerSupplier).notifyOwner(); }\n  void a03() { deadlined(() -> { if (one == null) { return new Pet(); } return one; }).feed(); }\n  void a04() { same(one).feed(); }\n  void a05() { apply(one, p -> p.getOwner()).notifyOwner(); }\n  void a06() { apply(one, Pet::getOwner).notifyOwner(); }\n  void a07() { deadlined(Pet::new).feed(); }\n  void a08() { apply(\"x\", this::convert).feed(); }\n  void a09() { apply(\"x\", Pet::parse).feed(); }\n  void a10() { fromJson(\"{}\", Pet.class).feed(); }\n  void a11(Owner owner) { pick(Pet.class, owner).notifyOwner(); }\n  void n01(Lib lib) { deadlined(() -> lib.make()).run(); }\n  void n02() { deadlined(() -> { if (flag) { return new Dog(); } return new Cat(); }).speak(); }\n",
    );
    for (from, to) in [
        ("Use.a01", "Pet.feed"),
        ("Use.a02", "Owner.notifyOwner"),
        ("Use.a03", "Pet.feed"),
        ("Use.a04", "Pet.feed"),
        ("Use.a05", "Owner.notifyOwner"),
        ("Use.a05", "Pet.getOwner"),
        ("Use.a06", "Owner.notifyOwner"),
        ("Use.a07", "Pet.feed"),
        ("Use.a08", "Pet.feed"),
        ("Use.a09", "Pet.feed"),
        // The overload the arguments pick (`String`, not `Reader`) gives `T` from `Pet.class`.
        ("Use.a10", "Pet.feed"),
        // A class literal binds only a `Class<T>` parameter: `T` is `Owner` here (JLS 15.8.2).
        ("Use.a11", "Owner.notifyOwner"),
    ] {
        assert_edge_confidence(&dag, from, to, Confidence::Certain);
    }
    assert_no_edge_any_confidence(&dag, "Use.a11", "Pet.feed");
    // A lambda that returns a library value of unknown type fixes nothing.
    assert_no_edge_any_confidence(&dag, "Use.n01", "Runner.run");
    assert_unresolved_reason(
        &dag,
        "Use.java",
        "deadlined().run()",
        "unknown receiver type",
    );
    // Results that disagree (`Dog`, `Cat`) are not reduced to either.
    assert_no_edge_any_confidence(&dag, "Use.n02", "Dog.speak");
    assert_no_edge_any_confidence(&dag, "Use.n02", "Cat.speak");
}

/// Round 3b item 1: a stream pipeline is typed end to end through its lambdas, method
/// references and collectors, each step a boundary on the JDK type that declares it.
#[test]
fn java_stream_pipelines_are_typed_end_to_end() {
    let dag = inference_dag(
        "java_stream_pipelines_are_typed_end_to_end",
        "  void c01() { pets.stream().filter(p -> p.isOk()).map(Pet::getOwner).map(o -> o.getAddress()).findFirst().orElseThrow().format(); }\n  void c02() { pets.stream().map(Pet::getOwner).collect(Collectors.toList()).get(0).notifyOwner(); }\n  void c03() { pets.stream().map(Pet::getOwner).collect(Collectors.toSet()).iterator().next().notifyOwner(); }\n  void c04() { pets.stream().collect(Collectors.toMap(p -> p.getName(), p -> p.getOwner())).get(\"x\").notifyOwner(); }\n  void c05() { pets.stream().collect(Collectors.groupingBy(Pet::getName)).get(\"x\").get(0).feed(); }\n  void c06() { pets.stream().map(Pet::getName).collect(Collectors.joining(\",\")).trim(); }\n  void c07() { pets.stream().toArray(Pet[]::new)[0].feed(); }\n  void c08() { pets.stream().anyMatch(p -> p.isOk()); }\n  void c09() { pets.stream().mapToInt(p -> p.age()).sum(); }\n  void c10() { pets.stream().flatMap(x -> x.items().stream()).forEach(t -> t.squeak()); }\n  void c11() { pets.stream().sorted(Comparator.comparing(Pet::getName)).findFirst().get().feed(); }\n  void c12() { pets.stream().map(p -> { Owner o = p.getOwner(); return o; }).findFirst().get().notifyOwner(); }\n  void c13(Map<String, Pet> m) { m.entrySet().stream().map(e -> e.getValue()).forEach(p -> p.feed()); }\n  void c14() { Stream.of(one, one).map(p -> p.getOwner()).findAny().get().notifyOwner(); }\n  void n01(Object unknown) { pets.stream().map(p -> unknown).findFirst().get().toString(); }\n  void n02() { List.of(new Dog(), new Cat()).get(0).speak(); }\n",
    );
    for (from, to) in [
        ("Use.c01", "Pet.isOk"),
        ("Use.c01", "Owner.getAddress"),
        ("Use.c01", "Address.format"),
        ("Use.c02", "Owner.notifyOwner"),
        ("Use.c03", "Owner.notifyOwner"),
        ("Use.c04", "Owner.notifyOwner"),
        ("Use.c05", "Pet.feed"),
        ("Use.c07", "Pet.feed"),
        ("Use.c08", "Pet.isOk"),
        ("Use.c09", "Pet.age"),
        ("Use.c10", "Pet.items"),
        ("Use.c10", "Toy.squeak"),
        ("Use.c11", "Pet.feed"),
        ("Use.c12", "Owner.notifyOwner"),
        ("Use.c13", "Pet.feed"),
        ("Use.c14", "Owner.notifyOwner"),
    ] {
        assert_edge_confidence(&dag, from, to, Confidence::Certain);
    }
    for (from, boundary) in [
        ("Use.c01", "java.util.stream.Stream.findFirst"),
        ("Use.c01", "java.util.Optional.orElseThrow"),
        ("Use.c02", "java.util.stream.Collectors.toList"),
        ("Use.c02", "java.util.List.get"),
        ("Use.c03", "java.util.Iterator.next"),
        ("Use.c04", "java.util.Map.get"),
        ("Use.c06", "java.lang.String.trim"),
        ("Use.c09", "java.util.stream.IntStream.sum"),
        ("Use.c11", "java.util.Comparator.comparing"),
        // A nested JDK type is named by its dotted path, never by its key.
        ("Use.c13", "java.util.Map.Entry.getValue"),
        ("Use.n01", "java.lang.Object.toString"),
    ] {
        assert_external_edge(&dag, from, boundary);
    }
    assert!(
        dag.edges
            .iter()
            .all(|edge| !edge.to.starts_with("ext::") || !edge.to.contains(['/', '$'])),
        "an external id names its type by its dotted path: {:?}",
        dag.edges
    );
    // Elements of two classes are neither's for certain.
    assert_no_certain_edge(&dag, "Use.n02", "Dog.speak");
    assert_no_certain_edge(&dag, "Use.n02", "Cat.speak");
    assert!(
        dag.unresolved_internal.is_empty() && dag.opaque_external_chains.is_empty(),
        "{:?} {:?}",
        dag.unresolved_internal,
        dag.opaque_external_chains
    );
}

/// Round 3b item 1: `Optional` and `CompletableFuture` chains carry what their lambdas
/// return (`map`, `flatMap`, `thenApply`, `thenCompose`), and hand their value to the
/// lambdas that consume it (`ifPresent`, `thenAccept`, `orElseGet`).
#[test]
fn java_optional_and_future_chains_are_typed_through_lambdas() {
    let dag = inference_dag(
        "java_optional_and_future_chains_are_typed_through_lambdas",
        "  void d01(Optional<Pet> op) { op.map(p -> p.getOwner()).get().notifyOwner(); }\n  void d02(Optional<Pet> op) { op.flatMap(p -> Optional.of(p.getOwner())).get().notifyOwner(); }\n  void d03(Optional<Pet> op) { op.filter(p -> p.isOk()).ifPresent(p -> p.feed()); }\n  void d04(Optional<Pet> op) { op.orElseGet(() -> new Pet()).feed(); }\n  void d05(Optional<Pet> op) { op.map(Pet::getOwner).map(Owner::getAddress).orElse(null).check(); }\n  void e01() { CompletableFuture.supplyAsync(() -> one).thenApply(p -> p.getOwner()).join().notifyOwner(); }\n  void e02() { CompletableFuture.supplyAsync(() -> one).thenAccept(p -> p.feed()); }\n  void e03() { CompletableFuture.completedFuture(one).thenCompose(p -> CompletableFuture.completedFuture(p.getOwner())).join().notifyOwner(); }\n  void n01(Lib lib) { Optional.of(lib.make()).map(x -> x.owner()).get().notifyOwner(); }\n",
    );
    for (from, to) in [
        ("Use.d01", "Owner.notifyOwner"),
        ("Use.d02", "Owner.notifyOwner"),
        ("Use.d03", "Pet.isOk"),
        ("Use.d03", "Pet.feed"),
        ("Use.d04", "Pet.feed"),
        ("Use.d05", "Address.check"),
        ("Use.e01", "Owner.notifyOwner"),
        ("Use.e02", "Pet.feed"),
        ("Use.e03", "Owner.notifyOwner"),
    ] {
        assert_edge_confidence(&dag, from, to, Confidence::Certain);
    }
    assert_external_edge(
        &dag,
        "Use.e01",
        "java.util.concurrent.CompletableFuture.join",
    );
    assert_external_edge(&dag, "Use.d02", "java.util.Optional.flatMap");
    // What a library value's own method returns is unknown: no workspace method is guessed.
    assert_no_edge_any_confidence(&dag, "Use.n01", "Owner.notifyOwner");
}

/// JAVA-3: a type of the file's own package shadows a JDK type of its name that reaches the
/// file through `import java.util.*;` or the implicit `java.lang.*` (JLS 6.4.1), wherever
/// the name is written: declared types, fields, type arguments, `new`, static calls, casts
/// and `instanceof`. A single-type import of the JDK type, and a file of another package,
/// still mean the JDK's.
#[test]
fn java_package_type_shadows_on_demand_jdk_name() {
    let dag = build_calls_dag(
        "java_package_type_shadows_on_demand_jdk_name",
        &[
            (
                "com/acme/Optional.java",
                "package com.acme;\npublic class Optional<T> {\n  public static <T> Optional<T> of(T value) { return new Optional<>(); }\n  public Optional() {}\n  public void own() {}\n  public T get() { return null; }\n}\n",
            ),
            (
                "com/acme/List.java",
                "package com.acme;\npublic class List { public void own() {} }\n",
            ),
            (
                "com/acme/String.java",
                "package com.acme;\npublic class String {\n  public void own() {}\n  public static String valueOf(Object o) { return null; }\n}\n",
            ),
            (
                "com/acme/Pet.java",
                "package com.acme;\npublic class Pet { public void feed() {} }\n",
            ),
            (
                "com/acme/Use.java",
                "package com.acme;\nimport java.util.*;\npublic class Use {\n  Optional<Pet> field;\n  List items;\n  void declared(Optional<Pet> o, List l, String s) { o.own(); o.get().feed(); l.own(); s.own(); }\n  void fields() { field.own(); items.own(); this.field.get().feed(); }\n  void statics() { Optional.of(new Pet()).own(); String.valueOf(1).own(); }\n  void news() { new Optional<Pet>().own(); new List().own(); new String().own(); }\n  void casts(Object x) { ((List) x).own(); if (x instanceof List l) { l.own(); } }\n  void generics(Map<String, List> m, ArrayList<Optional<Pet>> a) { m.get(null).own(); a.get(0).get().feed(); }\n}\n",
            ),
            (
                "com/other/Explicit.java",
                "package com.other;\nimport java.util.Optional;\nimport java.util.List;\npublic class Explicit {\n  void jdk(Optional<String> o, List<String> l, String s) { o.get().trim(); l.get(0).trim(); s.trim(); Optional.of(\"x\").get(); }\n}\n",
            ),
            (
                "com/other/Imported.java",
                "package com.other;\nimport com.acme.Optional;\nimport com.acme.Pet;\nimport java.util.*;\npublic class Imported {\n  void ws(Optional<Pet> o, List<Pet> l) { o.own(); o.get().feed(); l.get(0).feed(); }\n}\n",
            ),
        ],
    );
    for (from, to) in [
        ("Use.declared", "Optional.own"),
        ("Use.declared", "Optional.get"),
        ("Use.declared", "Pet.feed"),
        ("Use.declared", "List.own"),
        ("Use.declared", "String.own"),
        ("Use.fields", "Optional.own"),
        ("Use.fields", "List.own"),
        ("Use.fields", "Pet.feed"),
        ("Use.statics", "Optional.of"),
        ("Use.statics", "Optional.own"),
        ("Use.statics", "String.valueOf"),
        ("Use.statics", "String.own"),
        ("Use.news", "Optional.Optional"),
        ("Use.news", "Optional.own"),
        ("Use.news", "List.own"),
        ("Use.news", "String.own"),
        ("Use.casts", "List.own"),
        ("Use.generics", "List.own"),
        ("Use.generics", "Optional.get"),
        ("Use.generics", "Pet.feed"),
        // A single-type import of the workspace type, with `java.util.*` beside it.
        ("Imported.ws", "Optional.own"),
        ("Imported.ws", "Pet.feed"),
    ] {
        assert_edge_confidence(&dag, from, to, Confidence::Certain);
    }
    // The JDK types the shadowed ones are held in keep their own boundaries.
    assert_external_edge(&dag, "Use.generics", "java.util.Map.get");
    assert_external_edge(&dag, "Use.generics", "java.util.ArrayList.get");
    assert!(
        dag.edges.iter().all(|edge| {
            !edge.from.contains("Use.")
                || ![
                    "java.util.Optional.",
                    "java.util.List.",
                    "java.lang.String.",
                ]
                .iter()
                .any(|jdk| edge.to.contains(jdk))
        }),
        "a shadowed JDK name is no boundary: {:?}",
        dag.edges
    );
    // Negative: the single-type import binds the JDK type, and another package sees it too.
    assert_external_edge(&dag, "Explicit.jdk", "java.util.Optional.get");
    assert_external_edge(&dag, "Explicit.jdk", "java.util.Optional.of");
    assert_external_edge(&dag, "Explicit.jdk", "java.util.List.get");
    assert_external_edge(&dag, "Explicit.jdk", "java.lang.String.trim");
    assert_external_edge(&dag, "Imported.ws", "java.util.List.get");
    assert_no_edge_any_confidence(&dag, "Explicit.jdk", "Optional.get");
    assert_no_edge_any_confidence(&dag, "Explicit.jdk", "Optional.of");
}

/// JAVA-3: with no type of that name in the package, the on-demand JDK name is the JDK
/// type, typed as before (the import only yields, it does not unbind).
#[test]
fn java_on_demand_jdk_name_without_a_package_type_is_the_jdk_type() {
    let dag = build_calls_dag(
        "java_on_demand_jdk_name_without_a_package_type_is_the_jdk_type",
        &[
            (
                "com/acme/Pet.java",
                "package com.acme;\npublic class Pet { public void feed() {} }\n",
            ),
            (
                "com/acme/Use.java",
                "package com.acme;\nimport java.util.*;\npublic class Use {\n  void a(Optional<Pet> o, List<Pet> l, String s) { o.get().feed(); l.get(0).feed(); s.trim(); \"abc\".length(); }\n}\n",
            ),
            // A type of that name in another package shadows nothing here.
            (
                "com/other/Optional.java",
                "package com.other;\npublic class Optional<T> { public T get() { return null; } }\n",
            ),
        ],
    );
    assert_edge_confidence(&dag, "Use.a", "Pet.feed", Confidence::Certain);
    assert_external_edge(&dag, "Use.a", "java.util.Optional.get");
    assert_external_edge(&dag, "Use.a", "java.util.List.get");
    assert_external_edge(&dag, "Use.a", "java.lang.String.trim");
    assert_external_edge(&dag, "Use.a", "java.lang.String.length");
    assert_no_edge_any_confidence(&dag, "Use.a", "Optional.get");
}

/// JAVA5-3 (updated from Round 3b item 4c): a method the JDK's API table shows a JDK type
/// neither declares nor inherits routes to a `Stdlib` opaque external chain (`ext::<JDK>.<m>`)
/// rather than failing with `"method not found on receiver type"` (handling JDK version gaps),
/// without inventing a boundary edge and condensing chains like `s.missing().more()` to one
/// entry. Members the type has, inherited ones and enum `values()` stay boundaries.
#[test]
fn java_member_absent_from_jdk_type_is_not_a_boundary() {
    use uhdiff_test_harness::assert_opaque_chain;

    let dag = build_calls_dag(
        "java_member_absent_from_jdk_type_is_not_a_boundary",
        &[(
            "com/acme/Use.java",
            "package com.acme;\nimport java.util.List;\nimport java.util.concurrent.TimeUnit;\npublic class Use {\n  enum Mode { ON, OFF }\n  void a(Runnable r) { r.missing(); }\n  void b(List<String> l) { l.missing(); }\n  void c(String s) { s.missing().more(); }\n  void ok(Runnable r, List<String> l, String s) { r.run(); r.toString(); l.size(); l.stream(); s.trim(); new StringBuilder().append(s); Mode.values(); TimeUnit.values(); Mode.ON.ordinal(); }\n}\n",
        )],
    );
    for (expression, head) in [
        ("r.missing()", "ext::java.lang.Runnable.missing"),
        ("l.missing()", "ext::java.util.List.missing"),
        ("s.missing()", "ext::java.lang.String.missing"),
    ] {
        assert_opaque_chain(&dag, "Use.java", expression, head, ExternalKind::Stdlib);
    }
    assert!(
        dag.edges.iter().all(|edge| !edge.to.contains("missing")),
        "no boundary is invented for an absent member: {:?}",
        dag.edges
    );
    assert_eq!(
        dag.opaque_external_chains.len(),
        3,
        "{:?}",
        dag.opaque_external_chains
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
    for boundary in [
        "java.lang.Runnable.run",
        "toString",
        "java.util.List.size",
        "java.util.List.stream",
        "java.lang.String.trim",
        "java.lang.StringBuilder.append",
        "java.lang.Enum.values",
        "TimeUnit.values",
        "java.lang.Enum.ordinal",
    ] {
        assert_external_edge(&dag, "Use.ok", boundary);
    }
}

/// Round 3b item 4b: a subclass method overrides an inherited one only when its signature
/// is override-equivalent (JLS 8.4.2), with the superclass's type parameters replaced by
/// the arguments the `extends` clause gives them: `Sub.g(String)` of `Sub extends
/// G<Integer>` is an overload beside `G<T>.g(T)`. A type argument that is the subclass's
/// own type parameter also stands as its erasure (`DD<T extends Date>.write(Date)`).
#[test]
fn java_override_needs_an_override_equivalent_signature() {
    let dag = build_calls_dag(
        "java_override_needs_an_override_equivalent_signature",
        &[
            (
                "com/acme/G.java",
                "package com.acme;\npublic class G<T extends Number> {\n  void g(T t) {}\n  void k(Object o) {}\n  <U> void m(U u) {}\n  void p(T[] arr) {}\n  void run(T t) { g(t); k(t); m(t); p(null); }\n}\n",
            ),
            (
                "com/acme/Sub.java",
                "package com.acme;\npublic class Sub extends G<Integer> {\n  void g(String s) {}\n  void k(String s) {}\n  <V> void m(V v) {}\n  void p(Integer[] arr) {}\n}\n",
            ),
            (
                "com/acme/Sub2.java",
                "package com.acme;\npublic class Sub2 extends G<Integer> {\n  void g(Integer i) {}\n  void k(Object o) {}\n}\n",
            ),
            (
                "com/acme/Mid.java",
                "package com.acme;\npublic class Mid<X extends Number> extends G<X> {}\nclass Far extends Mid<Long> {\n  void g(Long l) {}\n}\nclass Off extends Mid<Long> {\n  void g(Integer i) {}\n}\n",
            ),
            (
                "com/acme/TA.java",
                "package com.acme;\nimport java.util.Date;\npublic abstract class TA<T> {\n  public abstract void write(StringBuilder out, T value);\n  public void go(T v) { write(null, v); }\n}\nfinal class DD<T extends Date> extends TA<T> {\n  @Override public void write(StringBuilder out, Date value) {}\n}\nfinal class EE<E> extends TA<E> {\n  @Override public void write(StringBuilder out, E value) {}\n}\n",
            ),
        ],
    );
    let overrides = |from: &str, to: &str| {
        dag.edges.iter().any(|edge| {
            edge.dispatch == DispatchKind::Override
                && edge.from.ends_with(from)
                && edge.to.ends_with(to)
        })
    };
    for (from, to) in [
        ("G.g", "Sub2.g"),
        ("G.k", "Sub2.k"),
        ("G.m", "Sub.m"),
        ("G.p", "Sub.p"),
        // Through `Mid<X> extends G<X>`: `T` is `Long` in `Far`.
        ("G.g", "Far.g"),
        ("TA.write", "DD.write"),
        ("TA.write", "EE.write"),
    ] {
        assert!(
            overrides(from, to),
            "{from} -> {to} [override] is missing: {:?}",
            dag.edges
        );
    }
    for (from, to) in [("G.g", "Sub.g"), ("G.k", "Sub.k"), ("G.g", "Off.g")] {
        assert!(
            !overrides(from, to),
            "{from} -> {to} is an overload: {:?}",
            dag.edges
        );
    }
}

/// JAVA4-7: a method reference names its target without calling it, whether the target is
/// workspace code or a JDK method: `String::valueOf` and `System.out::println` are
/// `function_ref` edges to their boundaries, while a call of the same method stays `direct`.
#[test]
fn java_method_reference_to_external_method_is_a_function_ref() {
    let dag = build_calls_dag(
        "java_method_reference_to_external_method_is_a_function_ref",
        &[(
            "com/acme/Use.java",
            "package com.acme;\nimport java.util.List;\nimport java.util.function.Function;\npublic class Use {\n  void work() {}\n  void a(List<Integer> xs) { xs.stream().map(String::valueOf).forEach(System.out::println); }\n  void b() { Runnable r = this::work; Function<Object, String> f = Object::toString; r.run(); }\n  void c() { String.valueOf(1); System.out.println(\"x\"); }\n}\n",
        )],
    );
    let dispatch_of = |from: &str, to: &str| -> Vec<DispatchKind> {
        dag.edges
            .iter()
            .filter(|edge| edge.from.ends_with(from) && edge.to.ends_with(to))
            .map(|edge| edge.dispatch)
            .collect()
    };
    for (from, to) in [
        ("Use.a", "ext::java.lang.String.valueOf"),
        ("Use.a", "ext::java.io.PrintStream.println"),
        ("Use.b", "ext::java.lang.Object.toString"),
        ("Use.b", "Use.work"),
    ] {
        assert_eq!(
            dispatch_of(from, to),
            [DispatchKind::FunctionRef],
            "{from} -> {to}"
        );
    }
    // Negative: calls, the ones that take the references included, are direct.
    for (from, to) in [
        ("Use.a", "ext::java.util.stream.Stream.map"),
        ("Use.a", "ext::java.util.stream.Stream.forEach"),
        ("Use.b", "ext::java.lang.Runnable.run"),
        ("Use.c", "ext::java.lang.String.valueOf"),
        ("Use.c", "ext::java.io.PrintStream.println"),
    ] {
        assert_eq!(
            dispatch_of(from, to),
            [DispatchKind::Direct],
            "{from} -> {to}"
        );
    }
}

/// Round 3b item 4d: Lombok's generated constructors are identified like declared overloads,
/// by the line of the annotation that generates each (`Dto.Dto#6`, `Dto.Dto#7`, never
/// `Dto.Dto#8#5`); `@With` generates a typed `withX(x)` per field; `@Builder` chains type
/// back to the class; a boolean getter is `isX`; `@Slf4j`'s `log` is the external logger.
/// What no annotation generates is not found.
#[test]
fn java_lombok_generated_members_and_constructor_ids() {
    let dag = build_calls_dag(
        "java_lombok_generated_members_and_constructor_ids",
        &[
            (
                "com/acme/Dto.java",
                "package com.acme;\nimport lombok.*;\n@Data\n@Builder\n@With\n@NoArgsConstructor\n@AllArgsConstructor\npublic class Dto {\n  private String name;\n  private boolean active;\n  private Pet pet;\n}\n",
            ),
            (
                "com/acme/Val.java",
                "package com.acme;\nimport lombok.Value;\nimport lombok.extern.slf4j.Slf4j;\n@Value\n@Slf4j\npublic class Val {\n  String label;\n  Pet pet;\n  void go() { log.info(\"x\"); }\n}\n",
            ),
            (
                "com/acme/Pet.java",
                "package com.acme;\npublic class Pet { public void feed() {} }\n",
            ),
            (
                "com/acme/Use.java",
                "package com.acme;\npublic class Use {\n  void ctor(Pet p) { new Dto(); new Dto(\"n\", true, p); new Val(\"l\", p); }\n  void builder(Pet p) { Dto.builder().name(\"n\").pet(p).build().getPet().feed(); }\n  void accessors(Dto d, Val v) { d.isActive(); d.setActive(false); v.getPet().feed(); }\n  void with(Dto d, Pet p) { d.withPet(p).getPet().feed(); d.withActive(true).isActive(); }\n  void neg(Dto d, Val v) { d.getActive(); v.setLabel(\"x\"); v.withLabel(\"x\"); }\n}\n",
            ),
        ],
    );
    for (from, to) in [
        ("Use.ctor", "Dto.Dto#6"),
        ("Use.ctor", "Dto.Dto#7"),
        ("Use.ctor", "Val.Val"),
        ("Use.builder", "Dto.builder"),
        ("Use.builder", "Dto$DtoBuilder.name"),
        ("Use.builder", "Dto$DtoBuilder.pet"),
        ("Use.builder", "Dto$DtoBuilder.build"),
        ("Use.builder", "Dto.getPet"),
        ("Use.builder", "Pet.feed"),
        ("Use.accessors", "Dto.isActive"),
        ("Use.accessors", "Dto.setActive"),
        ("Use.accessors", "Val.getPet"),
        ("Use.accessors", "Pet.feed"),
        ("Use.with", "Dto.withPet"),
        ("Use.with", "Dto.withActive"),
        ("Use.with", "Dto.getPet"),
        ("Use.with", "Dto.isActive"),
        ("Use.with", "Pet.feed"),
    ] {
        assert_edge_confidence(&dag, from, to, Confidence::Certain);
    }
    assert_external_edge(&dag, "Val.go", "org.slf4j.Logger.info");
    assert!(
        dag.nodes
            .iter()
            .all(|node| node.id.matches('#').count() <= 1),
        "a generated constructor is told apart by one line: {:?}",
        dag.nodes.iter().map(|node| &node.id).collect::<Vec<_>>()
    );
    // Negative: a boolean has no `getX`, `@Value` no setter, and no `@With` no `withX`.
    for expression in ["d.getActive()", "v.setLabel()", "v.withLabel()"] {
        assert_unresolved_reason(
            &dag,
            "Use.java",
            expression,
            "method not found on receiver type",
        );
    }
}

/// JAVA5-R1: a workspace value whose type is lost inside a JDK chain is typed where javac
/// types it (the lub of a ternary with `null`, `Map.Entry::getValue`, `flatMap(List::stream)`)
/// and, where the type layer still loses it, is no opaque external chain: the tail call is
/// unresolved naming the lost step, or a `possible` passthrough edge to a flowed-in type's
/// method. A pure JDK gap (`Constructor<?>.newInstance()`, `Optional<?>.get()`) stays one.
#[test]
fn java5_r1_workspace_values_lost_in_jdk_chains_are_not_opaque() {
    use uhdiff_hir::edge::PossibleReason;
    use uhdiff_test_harness::{assert_no_opaque_chain, assert_opaque_chain};
    let dag = build_calls_dag(
        "java5_r1_workspace_values_lost_in_jdk_chains_are_not_opaque",
        &[(
            "com/acme/H.java",
            "package com.acme;\nimport java.util.*;\nimport java.util.stream.*;\nclass Owner { void pay() {} }\nclass Pet { Owner getOwner() { return null; } void feed() {} }\nclass H {\n  void a(List<Pet> ps) { ps.stream().map(p -> p == null ? null : p.getOwner()).findFirst().get().pay(); }\n  void b(Map<Pet, Owner> m) { m.entrySet().stream().map(Map.Entry::getValue).findFirst().get().pay(); }\n  void c(Map<String, List<Pet>> m) { m.values().stream().flatMap(List::stream).findFirst().get().feed(); }\n  void u(List<Pet> ps) { ps.stream().map(p -> mystery(p)).findFirst().get().pay(); }\n  void v(List<Pet> ps) { ps.stream().map(p -> mystery(p)).findFirst().get().feed(); }\n  void k(Class<?> c) throws Exception { c.getConstructor().newInstance().run(); }\n  void o(Optional<?> o) { o.get().feed(); }\n}\n",
        )],
    );
    for (from, to) in [
        ("H.a", "Owner.pay"),
        ("H.b", "Owner.pay"),
        ("H.c", "Pet.feed"),
    ] {
        assert_edge_confidence(&dag, from, to, Confidence::Certain);
    }
    for expression in ["findFirst().get().pay()", "findFirst().get().feed()"] {
        assert_no_opaque_chain(&dag, "H.java", expression);
    }
    assert_unresolved_reason(
        &dag,
        "H.java",
        "ps.stream().map().findFirst().get().pay()",
        "receiver type lost in standard-library call `java.util.Optional.get`",
    );
    assert_no_certain_edge(&dag, "H.u", "Owner.pay");
    assert!(
        dag.edges.iter().any(|edge| edge.from.ends_with("H.v")
            && edge.to.ends_with("Pet.feed")
            && edge.confidence == Confidence::Possible
            && edge.reason == Some(PossibleReason::ExternalPassthrough)),
        "a flowed-in type's method is a possible passthrough target: {:?}",
        dag.edges
    );
    // Negative: nothing of the workspace flowed into these, so they stay JDK gaps.
    assert_opaque_chain(
        &dag,
        "H.java",
        "newInstance().run()",
        "ext::java.lang.reflect.Constructor.newInstance",
        ExternalKind::Stdlib,
    );
    assert_opaque_chain(
        &dag,
        "H.java",
        "o.get().feed()",
        "ext::java.util.Optional.get",
        ExternalKind::Stdlib,
    );
    assert_no_edge_any_confidence(&dag, "H.o", "Pet.feed");
}

/// JAVA5-R2 & JAVA5-6: JDK static constants (`Float.NaN`, `Double.NaN`, `Integer.MAX_VALUE`)
/// and primitive-returning JDK calls (`s.length()`, `l.size()`, `d.toMillis()`, `Math.max`)
/// type their values accurately for overload selection instead of treating `Float.NaN` as a
/// nested class `Float$NaN` (`Number`) or dropping primitive return types.
#[test]
fn java5_r2_jdk_constants_keep_field_type_over_nested_class() {
    let dag = build_calls_dag(
        "java5_r2_jdk_constants_keep_field_type_over_nested_class",
        &[(
            "com/acme/Use.java",
            concat!(
                "package com.acme;\n",
                "import java.time.Duration;\n",
                "import java.util.List;\n",
                "class Outer { static class Inner { void ping() {} } }\n",
                "class Writer {\n",
                "  void value(float f) {}\n",
                "  void value(double d) {}\n",
                "  void value(long l) {}\n",
                "  void value(int i) {}\n",
                "  void value(Number n) {}\n",
                "  void value(boolean b) {}\n",
                "  void value(String s) {}\n",
                "}\n",
                "public class Use {\n",
                "  void a(Writer w) { w.value(Float.NaN); }\n",
                "  void b(Writer w) { w.value(Double.NaN); }\n",
                "  void c(Writer w) { w.value(Integer.MAX_VALUE); }\n",
                "  void d(Writer w, String s) { w.value(s.length()); }\n",
                "  void e(Writer w, List<String> l) { w.value(l.size()); }\n",
                "  void f(Writer w, Duration d) { w.value(d.toMillis()); }\n",
                "  void g(Writer w) { w.value(Math.max(1, 2)); }\n",
                "  void neg() { new Outer.Inner().ping(); }\n",
                "}\n",
            ),
        )],
    );
    assert_edge_confidence(&dag, "Use.a", "Writer.value#6", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.a", "Writer.value#10");
    assert_no_edge_any_confidence(&dag, "Use.a", "Writer.value#12");

    assert_edge_confidence(&dag, "Use.b", "Writer.value#7", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.b", "Writer.value#10");

    assert_edge_confidence(&dag, "Use.c", "Writer.value#9", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.c", "Writer.value#11");
    assert_no_edge_any_confidence(&dag, "Use.c", "Writer.value#12");

    assert_edge_confidence(&dag, "Use.d", "Writer.value#9", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.d", "Writer.value#11");
    assert_no_edge_any_confidence(&dag, "Use.d", "Writer.value#12");

    assert_edge_confidence(&dag, "Use.e", "Writer.value#9", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.e", "Writer.value#11");

    assert_edge_confidence(&dag, "Use.f", "Writer.value#8", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.f", "Writer.value#9");
    assert_no_edge_any_confidence(&dag, "Use.f", "Writer.value#11");

    assert_edge_confidence(&dag, "Use.g", "Writer.value#9", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.g", "Writer.value#11");
    assert_no_edge_any_confidence(&dag, "Use.g", "Writer.value#12");

    // Negative: real nested workspace class `Outer.Inner` still resolves as a class.
    assert_edge_confidence(&dag, "Use.neg", "Outer$Inner.ping", Confidence::Certain);
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA5-1: multiple single-static imports of the same method name are all preserved (not
/// overwritten by the last import), allowing overload disambiguation across workspace classes
/// and shadowing static wildcard imports (JLS 6.4.1).
#[test]
fn java5_1_multiple_single_static_imports_overload_and_disambiguate() {
    let dag = build_calls_dag(
        "java5_1_multiple_single_static_imports_overload_and_disambiguate",
        &[
            (
                "com/acme/A.java",
                "package com.acme;\npublic class A { public static void check(String s) {} }\n",
            ),
            (
                "com/acme/B.java",
                "package com.acme;\npublic class B { public static void check(Integer n) {} }\n",
            ),
            (
                "com/acme/C.java",
                "package com.acme;\npublic class C { public static void check(String s) {} public static void wild(int x) {} }\n",
            ),
            (
                "com/acme/Use.java",
                concat!(
                    "package com.acme;\n",
                    "import static com.acme.A.check;\n",
                    "import static com.acme.B.check;\n",
                    "import static com.acme.C.*;\n",
                    "public class Use {\n",
                    "  void a() { check(\"s\"); }\n",
                    "  void b() { check(Integer.valueOf(1)); }\n",
                    "  void c() { wild(1); }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(&dag, "Use.a", "A.check", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.a", "B.check");
    assert_no_edge_any_confidence(&dag, "Use.a", "C.check");
    // Note: `check(Integer.valueOf(1))` -> `B.check` Certain (and external static import
    // shadowing `Truth.assertThat` vs `CompilationSubject.assertThat`) waits on shared
    // `uhdiff-resolve/src/calls.rs::emit_outer_member` to continue past incompatible `A.check`.
    assert_edge_confidence(&dag, "Use.c", "C.wild", Confidence::Certain);
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA5-4: intersection bounds (`<M extends AccessibleObject & Member>`) resolve calls on
/// every bound (not only the first erasure), while unknown methods remain unresolved.
#[test]
fn java5_4_intersection_bounds_resolve_all_bounds() {
    let dag = build_calls_dag(
        "java5_4_intersection_bounds_resolve_all_bounds",
        &[(
            "com/acme/Use.java",
            concat!(
                "package com.acme;\n",
                "import java.lang.reflect.AccessibleObject;\n",
                "import java.lang.reflect.Member;\n",
                "class First { void a() {} }\n",
                "interface Second { void b(); }\n",
                "public class Use {\n",
                "  <M extends AccessibleObject & Member> void jdk(M m) {\n",
                "    m.setAccessible(true);\n",
                "    m.getName().trim();\n",
                "  }\n",
                "  <W extends First & Second> void ws(W w) {\n",
                "    w.a();\n",
                "    w.b();\n",
                "  }\n",
                "  <M extends AccessibleObject & Member> void neg(M m) {\n",
                "    m.missing();\n",
                "  }\n",
                "}\n",
            ),
        )],
    );
    assert_external_edge(
        &dag,
        "Use.jdk",
        "java.lang.reflect.AccessibleObject.setAccessible",
    );
    assert_external_edge(&dag, "Use.jdk", "java.lang.reflect.Member.getName");
    assert_external_edge(&dag, "Use.jdk", "java.lang.String.trim");
    assert_edge_confidence(&dag, "Use.ws", "First.a", Confidence::Certain);
    assert_edge_confidence(&dag, "Use.ws", "Second.b", Confidence::Certain);
    uhdiff_test_harness::assert_opaque_chain(
        &dag,
        "Use.java",
        "AccessibleObject.missing()",
        "ext::java.lang.reflect.AccessibleObject.missing",
        ExternalKind::Stdlib,
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA5-5: an explicit `java.lang.String` / `java.util.Optional` FQN and string literals
/// (`"abc".trim()`) resolve to the JDK types even when the same file uses unqualified `String` /
/// `Optional` shadowed by same-package workspace declarations.
#[test]
fn java5_5_fqn_java_lang_string_and_literals_not_shadowed() {
    let dag = build_calls_dag(
        "java5_5_fqn_java_lang_string_and_literals_not_shadowed",
        &[
            (
                "com/acme/String.java",
                "package com.acme;\npublic class String { public void own() {} public int length() { return 0; } }\n",
            ),
            (
                "com/acme/Optional.java",
                "package com.acme;\npublic class Optional<T> { public void own() {} }\n",
            ),
            (
                "com/acme/Use.java",
                concat!(
                    "package com.acme;\n",
                    "import java.util.*;\n",
                    "public class Use {\n",
                    "  void shadow(String s, Optional<String> o) { s.own(); o.own(); }\n",
                    "  void explicit(java.lang.String js, java.util.Optional<java.lang.String> jo) {\n",
                    "    js.length();\n",
                    "    js.trim();\n",
                    "    \"abc\".trim();\n",
                    "    jo.isPresent();\n",
                    "  }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge_confidence(
        &dag,
        "Use.shadow",
        "com/acme/String.own",
        Confidence::Certain,
    );
    assert_edge_confidence(
        &dag,
        "Use.shadow",
        "com/acme/Optional.own",
        Confidence::Certain,
    );
    assert_external_edge(&dag, "Use.explicit", "java.lang.String.length");
    assert_external_edge(&dag, "Use.explicit", "java.lang.String.trim");
    assert_external_edge(&dag, "Use.explicit", "java.util.Optional.isPresent");
    assert_no_edge_any_confidence(&dag, "Use.explicit", "com/acme/String.length");
    assert_no_edge_any_confidence(&dag, "Use.explicit", "com/acme/String.own");
    assert_no_edge_any_confidence(&dag, "Use.explicit", "com/acme/Optional.own");
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA5-9 (crate-local) & JAVA5-11 (`$1Local`): a lambda returned directly from a method
/// hints its parameter types from the method's declared return type, and local classes inside
/// methods preserve all outgoing constructor and method call edges.
#[test]
fn java5_9_returned_lambda_and_local_class_edges() {
    let dag = build_calls_dag(
        "java5_9_returned_lambda_and_local_class_edges",
        &[(
            "com/acme/Use.java",
            concat!(
                "package com.acme;\n",
                "import java.util.function.Function;\n",
                "@FunctionalInterface interface Customizer { void customize(Pet p); }\n",
                "class Owner { void notifyOwner() {} }\n",
                "class Pet { Owner getOwner() { return new Owner(); } void feed() {} }\n",
                "public class Use {\n",
                "  Function<Pet, Owner> jdkReturn() { return p -> p.getOwner(); }\n",
                "  Customizer wsReturn() { return p -> p.feed(); }\n",
                "  void withLocal() {\n",
                "    class Local {\n",
                "      Local() { helper(); }\n",
                "      void run(Pet p) { p.feed(); }\n",
                "    }\n",
                "    new Local().run(new Pet());\n",
                "  }\n",
                "  void helper() {}\n",
                "}\n",
            ),
        )],
    );
    assert_edge_confidence(&dag, "Use.jdkReturn", "Pet.getOwner", Confidence::Certain);
    assert_edge_confidence(&dag, "Use.wsReturn", "Pet.feed", Confidence::Certain);
    assert_edge_confidence(
        &dag,
        "Use.withLocal",
        "Use$1Local.Local",
        Confidence::Certain,
    );
    assert_edge_confidence(&dag, "Use.withLocal", "Use$1Local.run", Confidence::Certain);
    assert_edge_confidence(&dag, "Use$1Local.Local", "Use.helper", Confidence::Certain);
    assert_edge_confidence(&dag, "Use$1Local.run", "Pet.feed", Confidence::Certain);
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA5-1: multiple external single-static imports of the same method name emit possible
/// edges with `ExternalShadowing` for each imported boundary, and a single external static
/// import under a third-party base also carries `ExternalShadowing`.
#[test]
fn java5_1_external_static_import_shadowing_is_possible() {
    use uhdiff_test_harness::{PossibleReason, assert_possible_edge};

    let dag = build_calls_dag(
        "java5_1_external_static_import_shadowing_is_possible",
        &[
            (
                "com/acme/Use.java",
                concat!(
                    "package com.acme;\n",
                    "import static com.google.common.truth.Truth.assertThat;\n",
                    "import static com.google.testing.compile.CompilationSubject.assertThat;\n",
                    "public class Use {\n",
                    "  void check(Object x) { assertThat(x); }\n",
                    "}\n",
                ),
            ),
            (
                "com/acme/Sub.java",
                concat!(
                    "package com.acme;\n",
                    "import static com.google.common.truth.Truth.assertThat;\n",
                    "import org.junit.rules.ExternalResource;\n",
                    "public class Sub extends ExternalResource {\n",
                    "  void check(Object x) { assertThat(x); }\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_possible_edge(
        &dag,
        "Use.check",
        "ext::com.google.common.truth.Truth.assertThat",
        PossibleReason::ExternalShadowing,
    );
    assert_possible_edge(
        &dag,
        "Use.check",
        "ext::com.google.testing.compile.CompilationSubject.assertThat",
        PossibleReason::ExternalShadowing,
    );
    assert_possible_edge(
        &dag,
        "Sub.check",
        "ext::com.google.common.truth.Truth.assertThat",
        PossibleReason::ExternalShadowing,
    );
}

/// JAVA5-2: passing a `String[]` (or `new String[]{...}`) to an overloaded method with both
/// `va(String)` and `va(String...)` selects the varargs overload (`va(String...)`) rather
/// than the fixed-arity overload, while `va("x")` selects `va(String)`.
#[test]
fn java5_2_varargs_vs_fixed_overload_with_array_argument() {
    let dag = build_calls_dag(
        "java5_2_varargs_vs_fixed_overload_with_array_argument",
        &[(
            "com/acme/Use.java",
            concat!(
                "package com.acme;\n",
                "public class Use {\n",
                "  void va(String s) {}\n",
                "  void va(String... args) {}\n",
                "  void callSingle() { va(\"x\"); }\n",
                "  void callArray(String[] xs) { va(xs); va(new String[] { \"a\" }); }\n",
                "  void callSpread() { va(\"a\", \"b\"); }\n",
                "  void callEmpty() { va(); }\n",
                "}\n",
            ),
        )],
    );
    assert_edge_confidence(&dag, "Use.callSingle", "Use.va#3", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.callSingle", "Use.va#4");

    for caller in ["Use.callArray", "Use.callSpread", "Use.callEmpty"] {
        assert_edge_confidence(&dag, caller, "Use.va#4", Confidence::Certain);
        assert_no_edge_any_confidence(&dag, caller, "Use.va#3");
    }
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA5-8: calling a generic method `map` on a parameterized workspace class `Box<Pet>`
/// substitutes `T -> Pet` into `Function<T, R>` so the lambda parameter `p` resolves to `Pet`
/// (and its return value flows through `Box<R>.get()`).
#[test]
fn java5_8_generic_workspace_box_map_infers_lambda_param() {
    let dag = build_calls_dag(
        "java5_8_generic_workspace_box_map_infers_lambda_param",
        &[(
            "com/acme/Use.java",
            concat!(
                "package com.acme;\n",
                "import java.util.function.Function;\n",
                "class Vet { void examine() {} }\n",
                "class Pet { Vet getVet() { return new Vet(); } void feed() {} }\n",
                "class Box<T> {\n",
                "  private T value;\n",
                "  <R> Box<R> map(Function<T, R> f) { return new Box<>(); }\n",
                "  T get() { return value; }\n",
                "}\n",
                "public class Use {\n",
                "  void a(Box<Pet> box) { box.map(p -> p.getVet()).get().examine(); }\n",
                "  void b(Box<Pet> box) { box.map(p -> { p.feed(); return p.getVet(); }); }\n",
                "}\n",
            ),
        )],
    );
    assert_edge_confidence(&dag, "Use.a", "Pet.getVet", Confidence::Certain);
    assert_edge_confidence(&dag, "Use.a", "Vet.examine", Confidence::Certain);
    assert_edge_confidence(&dag, "Use.b", "Pet.feed", Confidence::Certain);
    assert_edge_confidence(&dag, "Use.b", "Pet.getVet", Confidence::Certain);
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA5-9: a lambda returned directly from a method whose declared return type is an
/// external functional interface records chains on its untyped parameter as opaque external
/// chains headed at that external functional interface boundary rather than unresolved calls.
#[test]
fn java5_9_external_fi_returned_lambda_is_opaque_chain() {
    use uhdiff_test_harness::assert_opaque_chain;

    let dag = build_calls_dag(
        "java5_9_external_fi_returned_lambda_is_opaque_chain",
        &[(
            "com/acme/Use.java",
            concat!(
                "package com.acme;\n",
                "import org.example.ExtCustomizer;\n",
                "public class Use {\n",
                "  ExtCustomizer make() {\n",
                "    return b -> b.baseUrl(\"http://x\").build();\n",
                "  }\n",
                "}\n",
            ),
        )],
    );
    assert_opaque_chain(
        &dag,
        "Use.java",
        "baseUrl",
        "ext::org.example.ExtCustomizer",
        ExternalKind::Dependency,
    );
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA5-3: JDK 22+ additions (`Stream.gather`, `Reader.of`) and pre-21 removals
/// (`Thread.destroy`, `Runtime.traceInstructions`, `System.runFinalizersOnExit`) route
/// to `Stdlib` opaque external chains without producing `unresolved_internal` or double
/// entries on chains like `Reader.of("x").read()`.
#[test]
fn java5_3_jdk_version_gap_methods_do_not_double_unresolved() {
    use uhdiff_test_harness::{assert_no_opaque_chain, assert_opaque_chain};

    let dag = build_calls_dag(
        "java5_3_jdk_version_gap_methods_do_not_double_unresolved",
        &[(
            "com/acme/Use.java",
            concat!(
                "package com.acme;\n",
                "import java.io.Reader;\n",
                "import java.util.stream.Stream;\n",
                "public class Use {\n",
                "  void newer(Stream<String> s) throws Exception {\n",
                "    s.gather(null);\n",
                "    Reader.of(\"x\").read();\n",
                "  }\n",
                "  void older(Thread t) {\n",
                "    t.destroy();\n",
                "    Runtime.getRuntime().traceInstructions(true);\n",
                "    System.runFinalizersOnExit(true);\n",
                "  }\n",
                "  long ok() {\n",
                "    Runtime.getRuntime().availableProcessors();\n",
                "    return Stream.of(\"a\").count();\n",
                "  }\n",
                "}\n",
            ),
        )],
    );
    for (expression, head) in [
        ("gather()", "ext::java.util.stream.Stream.gather"),
        ("Reader.of()", "ext::java.io.Reader.of"),
        ("destroy()", "ext::java.lang.Thread.destroy"),
        (
            "traceInstructions()",
            "ext::java.lang.Runtime.traceInstructions",
        ),
        (
            "runFinalizersOnExit()",
            "ext::java.lang.System.runFinalizersOnExit",
        ),
    ] {
        assert_opaque_chain(&dag, "Use.java", expression, head, ExternalKind::Stdlib);
    }
    assert_eq!(
        dag.opaque_external_chains.len(),
        5,
        "Reader.of().read() must condense to one chain entry: {:?}",
        dag.opaque_external_chains
    );
    assert_external_edge(&dag, "Use.ok", "ext::java.lang.Runtime.availableProcessors");
    assert_external_edge(&dag, "Use.ok", "ext::java.util.stream.Stream.count");
    assert_no_opaque_chain(&dag, "Use.java", "availableProcessors");
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA5-7: lambda expressions encode their syntactic parameter count (`<lambda>:N`) so
/// overloaded methods taking functional interfaces of different SAM arities (both JDK and
/// workspace functional interfaces) are disambiguated cleanly.
#[test]
fn java5_7_lambda_arity_filters_overloads() {
    let dag = build_calls_dag(
        "java5_7_lambda_arity_filters_overloads",
        &[(
            "com/acme/Use.java",
            concat!(
                "package com.acme;\n",
                "import java.util.function.BiFunction;\n",
                "import java.util.function.Function;\n",
                "@FunctionalInterface interface Zero { void run(); }\n",
                "@FunctionalInterface interface One { int apply(String s); }\n",
                "@FunctionalInterface interface Two { int apply(String a, String b); }\n",
                "public class Use {\n",
                "  void jdk(Runnable r) {}\n",
                "  void jdk(Function<String, Integer> f) {}\n",
                "  void jdk(BiFunction<String, String, Integer> f) {}\n",
                "  void ws(Zero z) {}\n",
                "  void ws(One o) {}\n",
                "  void ws(Two t) {}\n",
                "  void ws(String s) {}\n",
                "  int helper(String s) { return s.length(); }\n",
                "  void c0() { jdk(() -> {}); }\n",
                "  void c1() { jdk(s -> 1); }\n",
                "  void c1Typed() { jdk((String s) -> 1); }\n",
                "  void c2() { jdk((a, b) -> 1); }\n",
                "  void w0() { ws(() -> {}); }\n",
                "  void w1() { ws(s -> 1); }\n",
                "  void w2() { ws((a, b) -> 1); }\n",
                "  void wRef() { ws(this::helper); }\n",
                "}\n",
            ),
        )],
    );
    assert_edge_confidence(&dag, "Use.c0", "Use.jdk#8", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.c0", "Use.jdk#9");
    assert_no_edge_any_confidence(&dag, "Use.c0", "Use.jdk#10");

    for caller in ["Use.c1", "Use.c1Typed"] {
        assert_edge_confidence(&dag, caller, "Use.jdk#9", Confidence::Certain);
        assert_no_edge_any_confidence(&dag, caller, "Use.jdk#8");
        assert_no_edge_any_confidence(&dag, caller, "Use.jdk#10");
    }

    assert_edge_confidence(&dag, "Use.c2", "Use.jdk#10", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.c2", "Use.jdk#8");
    assert_no_edge_any_confidence(&dag, "Use.c2", "Use.jdk#9");

    assert_edge_confidence(&dag, "Use.w0", "Use.ws#11", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.w0", "Use.ws#12");
    assert_no_edge_any_confidence(&dag, "Use.w0", "Use.ws#13");

    assert_edge_confidence(&dag, "Use.w1", "Use.ws#12", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.w1", "Use.ws#11");
    assert_no_edge_any_confidence(&dag, "Use.w1", "Use.ws#13");

    assert_edge_confidence(&dag, "Use.w2", "Use.ws#13", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.w2", "Use.ws#11");
    assert_no_edge_any_confidence(&dag, "Use.w2", "Use.ws#12");

    assert_edge_confidence(&dag, "Use.wRef", "Use.helper", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.wRef", "Use.ws#14");
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}

/// JAVA5-11: universal `java.lang.Object` methods (`toString`, `hashCode`, `getClass`,
/// `equals`) called on untyped reference values (`Enumeration<?>.nextElement()`, untyped
/// third-party return values) resolve to `ext::java.lang.Object.*` instead of becoming
/// opaque external chains or unresolved calls, while typed overrides still hit workspace
/// methods and non-`Object` methods on untyped external values stay opaque.
#[test]
fn java5_11_object_methods_on_untyped_values_resolve_to_object() {
    use uhdiff_test_harness::{assert_no_opaque_chain, assert_opaque_chain};

    let dag = build_calls_dag(
        "java5_11_object_methods_on_untyped_values_resolve_to_object",
        &[(
            "com/acme/Use.java",
            concat!(
                "package com.acme;\n",
                "import java.util.Enumeration;\n",
                "import org.example.Factory;\n",
                "class MyObj { @Override public String toString() { return \"my\"; } }\n",
                "public class Use {\n",
                "  void wild(Enumeration<?> e) {\n",
                "    e.nextElement().toString();\n",
                "    e.nextElement().hashCode();\n",
                "    e.nextElement().getClass();\n",
                "  }\n",
                "  void ext(Object other) {\n",
                "    var v = Factory.make();\n",
                "    v.toString();\n",
                "    v.hashCode();\n",
                "    v.equals(other);\n",
                "    v.customMethod();\n",
                "  }\n",
                "  void typed(MyObj m) {\n",
                "    m.toString();\n",
                "  }\n",
                "}\n",
            ),
        )],
    );
    for caller in ["Use.wild", "Use.ext"] {
        assert_external_edge(&dag, caller, "ext::java.lang.Object.toString");
        assert_external_edge(&dag, caller, "ext::java.lang.Object.hashCode");
    }
    assert_external_edge(&dag, "Use.wild", "ext::java.lang.Object.getClass");
    assert_external_edge(&dag, "Use.ext", "ext::java.lang.Object.equals");
    assert_no_opaque_chain(&dag, "Use.java", "toString");
    assert_no_opaque_chain(&dag, "Use.java", "hashCode");
    assert_no_opaque_chain(&dag, "Use.java", "getClass");
    assert_no_opaque_chain(&dag, "Use.java", "equals");
    assert_opaque_chain(
        &dag,
        "Use.java",
        "customMethod()",
        "ext::org.example.Factory.make",
        ExternalKind::Dependency,
    );
    assert_edge_confidence(&dag, "Use.typed", "MyObj.toString", Confidence::Certain);
    assert_no_edge_any_confidence(&dag, "Use.typed", "ext::java.lang.Object.toString");
    assert!(
        dag.unresolved_internal.is_empty(),
        "{:?}",
        dag.unresolved_internal
    );
}
