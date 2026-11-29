//! Synthetic java end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]
#![expect(clippy::too_many_lines, reason = "synthetic multi-file fixtures")]

use uhdiff_hir::hir::BindingSource;
use uhdiff_hir::language::{Adapter as _, Registry};
use uhdiff_java::JavaAdapter;
use uhdiff_report::Dag;
use uhdiff_test_harness::{assert_edge, assert_no_certain_edge};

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
    assert_edge(
        &dag,
        "Client.static_init",
        "ext::com.example.metrics.Counter.build.name",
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
                "package demo;\npublic class Main {\n    static Object nextArg() { return null; }\n    public static void main(String[] args) {\n        OptionSpec.builder(\"-c\", nextArg());\n    }\n}\n",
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
    assert_edge(&dag, "Sub.test", "Base.run");
    assert_edge(&dag, "Sub.test", "Sub.run");
    assert_no_certain_edge(&dag, "Sub.test", "Base.run");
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
