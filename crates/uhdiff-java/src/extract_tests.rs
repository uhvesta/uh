//! Unit tests for Java extraction.

use uhdiff_hir::hir::{BindingSource, CallableKind, File, TypeKind};

use crate::extract::file;

/// Returns every `(qualifier, callee)` pair emitted for `source`.
fn calls(hir: &File) -> Vec<(String, String)> {
    hir.calls
        .iter()
        .map(|call| {
            (
                call.qualifier.clone().unwrap_or_default(),
                call.callee.clone(),
            )
        })
        .collect()
}

/// Returns `true` if a call `qualifier.callee` was emitted.
fn has_call(hir: &File, qualifier: &str, callee: &str) -> bool {
    calls(hir)
        .iter()
        .any(|(qual, name)| qual == qualifier && name == callee)
}

#[test]
fn keys_types_by_package_and_nesting() {
    let source = concat!(
        "package com.acme.app;\n",
        "import java.util.List;\n",
        "import com.acme.util.Store;\n",
        "class Server extends Base implements Runner {\n",
        "    private Store store;\n",
        "    static class Inner {}\n",
        "    Server(Store store) { this.store = store; }\n",
        "    void run(List<Item> items) {}\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let names: Vec<&str> = hir.types.iter().map(|decl| decl.name.as_str()).collect();
    assert_eq!(names, ["com/acme/app/Server$Inner", "com/acme/app/Server"]);
    let server = &hir.types[1];
    assert_eq!(server.kind, TypeKind::Class);
    let field_types: Vec<&str> = server
        .fields
        .iter()
        .map(|field| field.type_name.as_str())
        .collect();
    assert_eq!(
        field_types,
        [
            "com/acme/app/Base",
            "com/acme/app/Runner",
            "com/acme/util/Store"
        ]
    );
    assert_eq!(hir.callables[0].kind, CallableKind::Constructor);
    assert_eq!(hir.callables[0].name, "Server");
    assert_eq!(
        hir.callables[1].params[0].type_name,
        "java/util/List<com/acme/app/Item>"
    );
    assert!(
        hir.imports
            .iter()
            .any(|import| import.alias.as_deref() == Some("com/acme/util/Store"))
    );
}

#[test]
fn lowers_receivers_constructors_and_static_imports() {
    let source = concat!(
        "package p;\n",
        "import static q.Util.helper;\n",
        "class A {\n",
        "    private B b;\n",
        "    A() { this(1); }\n",
        "    A(int x) { super(); }\n",
        "    void run() {\n",
        "        b.go().next();\n",
        "        var c = new C(b);\n",
        "        c.use();\n",
        "        local();\n",
        "        helper();\n",
        "        Dao.make();\n",
        "        list.forEach(Bus::go);\n",
        "    }\n",
        "    void local() {}\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    assert!(has_call(&hir, "this", "A"));
    assert!(has_call(&hir, "java/lang/Object", "Object"));
    assert!(has_call(&hir, "this.b", "go"));
    assert!(has_call(&hir, "this.b.go()", "next"));
    assert!(has_call(&hir, "p/C", "C"));
    assert!(has_call(&hir, "c", "use"));
    assert!(has_call(&hir, "this", "local"));
    assert!(has_call(&hir, "q/Util", "helper"));
    assert!(has_call(&hir, "p/Dao", "make"));
    assert!(has_call(&hir, "p/Bus", "go"));
}

#[test]
fn lowers_anonymous_and_lambda_bodies() {
    let source = concat!(
        "package p;\n",
        "class A {\n",
        "    void run(B b) {\n",
        "        Runnable r = new Runnable() {\n",
        "            public void run() { b.go(); }\n",
        "        };\n",
        "        call(x -> x.done());\n",
        "    }\n",
        "    void call(Object o) {}\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    assert!(hir.types.iter().any(|decl| decl.name == "p/A$1"));
    assert!(!has_call(&hir, "java/lang/Runnable", "Runnable"));
    let anon_run = hir
        .callables
        .iter()
        .position(|callable| callable.owner_type.as_deref() == Some("p/A$1"))
        .expect("anonymous method is a callable");
    assert!(hir.calls.iter().any(|call| {
        call.callee == "go"
            && call.qualifier.as_deref() == Some("b")
            && call.enclosing_callable == Some(anon_run)
    }));
    assert!(has_call(&hir, "x", "done"));
}

#[test]
fn a_bare_call_in_an_inner_class_names_the_enclosing_instances() {
    // `step()` may run an inherited method of `A` (inner `A$1`, `A$In`), but never from the
    // static nested `A$St`, a `static` method's anonymous class or an enum.
    let source = concat!(
        "package p;\n",
        "class A extends Base {\n",
        "    Object a() { return new Runnable() { public void run() { step(); } }; }\n",
        "    static Object b() { return new Runnable() { public void run() { step(); } }; }\n",
        "    class In { void c() { step(); } }\n",
        "    static class St { void d() { step(); } }\n",
        "    enum E { X; void e() { step(); } }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let outer = |owner: &str| -> Vec<String> {
        hir.calls
            .iter()
            .find(|call| {
                call.callee == "step"
                    && call
                        .enclosing_callable
                        .and_then(|idx| hir.callables.get(idx))
                        .is_some_and(|callable| callable.owner_type.as_deref() == Some(owner))
            })
            .map(|call| call.outer_receivers.clone())
            .expect("the call is emitted")
    };
    assert_eq!(outer("p/A$1"), vec!["p/A".to_owned()]);
    assert_eq!(outer("p/A$In"), vec!["p/A".to_owned()]);
    assert_eq!(outer("p/A$2"), Vec::<String>::new());
    assert_eq!(outer("p/A$St"), Vec::<String>::new());
    assert_eq!(outer("p/A$E"), Vec::<String>::new());
}

#[test]
fn emits_abstract_methods_as_bodyless_callables() {
    let source = concat!(
        "package p;\n",
        "interface Store {\n",
        "    String get(String key);\n",
        "    default void put(String key) { get(key); }\n",
        "}\n",
        "abstract class Base {\n",
        "    abstract void run(int n);\n",
        "    native void poke();\n",
        "    Base() {}\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let callables: Vec<(&str, bool)> = hir
        .callables
        .iter()
        .map(|callable| (callable.name.as_str(), callable.has_body))
        .collect();
    assert_eq!(
        callables,
        [
            ("get", false),
            ("put", true),
            ("run", false),
            ("poke", false),
            ("Base", true)
        ]
    );
    // Implementors are found through declared supertypes, not method sets.
    assert!(hir.types.iter().all(|decl| decl.methods.is_empty()));
    assert_eq!(hir.types[1].kind, TypeKind::Class);
}

#[test]
fn synthesizes_lombok_and_record_members() {
    let source = concat!(
        "package p;\n",
        "import lombok.Builder;\n",
        "import lombok.Data;\n",
        "import lombok.Getter;\n",
        "import lombok.extern.java.Log;\n",
        "@Log @Data @Builder\n",
        "class Cfg {\n",
        "    private String name;\n",
        "    private boolean enabled;\n",
        "    private final int port;\n",
        "    public String getName() { return name; }\n",
        "    void run() { log.info(); }\n",
        "}\n",
        "enum Kind { A; @Getter private final String label; }\n",
        "record Pt(int x, int y) { public int x() { return x; } }\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let owned = |owner: &str| -> Vec<&str> {
        let mut names: Vec<&str> = hir
            .callables
            .iter()
            .filter(|callable| callable.owner_type.as_deref() == Some(owner))
            .map(|callable| callable.name.as_str())
            .collect();
        names.sort_unstable();
        names
    };
    assert_eq!(
        owned("p/Cfg"),
        [
            "Cfg",
            "builder",
            "getName",
            "getPort",
            "isEnabled",
            "run",
            "setEnabled",
            "setName"
        ]
    );
    assert_eq!(
        owned("p/Cfg$CfgBuilder"),
        ["build", "enabled", "name", "port"]
    );
    assert_eq!(owned("p/Kind"), ["getLabel", "static_init"]);
    assert_eq!(owned("p/Pt"), ["Pt", "x", "y"]);
    assert!(has_call(&hir, "this.log", "info"));
    let cfg = hir
        .types
        .iter()
        .find(|decl| decl.name == "p/Cfg")
        .expect("class is declared");
    assert!(cfg.fields.iter().any(|field| {
        field.name.as_deref() == Some("log") && field.type_name == "java/util/logging/Logger"
    }));
}

#[test]
fn records_type_arguments_of_fields_and_supertypes() {
    let source = concat!(
        "package com.acme;\n",
        "import java.util.List;\n",
        "import java.util.Map;\n",
        "class Spec<T> extends Adapter<Element> implements Iterable<T> {\n",
        "    private final Map<String, List<Block>> members;\n",
        "    private final List<T> items;\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let fields: Vec<(Option<&str>, &str)> = hir.types[0]
        .fields
        .iter()
        .map(|field| (field.name.as_deref(), field.type_name.as_str()))
        .collect();
    assert_eq!(
        fields,
        [
            (None, "com/acme/Adapter<com/acme/Element>"),
            (None, "java/lang/Iterable<T>"),
            (Some("extends#1"), "com/acme/Element"),
            (
                Some("members"),
                "java/util/Map<java/lang/String, java/util/List<com/acme/Block>>"
            ),
            (Some("members#1"), "java/lang/String"),
            (Some("members#2"), "java/util/List"),
            (Some("members#3"), "com/acme/Block"),
            (Some("items"), "java/util/List<T>"),
        ]
    );
}

/// Returns the explicit types bound to local `name`, in declaration order.
fn local_types(hir: &File, name: &str) -> Vec<String> {
    hir.bindings
        .iter()
        .filter(|binding| binding.name == name)
        .filter_map(|binding| {
            if let BindingSource::ExplicitType { type_name } = &binding.source {
                Some(type_name.clone())
            } else {
                None
            }
        })
        .collect()
}

#[test]
fn types_lambda_params_from_declared_containers() {
    let source = concat!(
        "package p;\n",
        "import java.util.List;\n",
        "import java.util.Map;\n",
        "import java.util.Optional;\n",
        "class A {\n",
        "    private List<Item> items;\n",
        "    void run(Map<Key, Item> byKey, Optional<Key> maybe, List<?> raw) {\n",
        "        items.forEach(a -> a.go());\n",
        "        this.items.stream().filter(b -> b.ok()).sorted().forEach(c -> c.go());\n",
        "        byKey.forEach((d, e) -> e.go());\n",
        "        byKey.values().removeIf(f -> f.ok());\n",
        "        maybe.ifPresent(g -> g.use());\n",
        "        raw.forEach(h -> h.go());\n",
        "        items.stream().map(i -> i.key()).forEach(j -> j.use());\n",
        "        for (var k : items) { k.go(); }\n",
        "        try { go(); } catch (java.io.IOException | RuntimeException l) { l.go(); }\n",
        "    }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    for name in ["a", "b", "c", "e", "f", "k"] {
        assert_eq!(local_types(&hir, name), vec!["p/Item".to_owned()], "{name}");
    }
    assert_eq!(local_types(&hir, "d"), vec!["p/Key".to_owned()]);
    assert_eq!(local_types(&hir, "g"), vec!["p/Key".to_owned()]);
    assert_eq!(local_types(&hir, "i"), vec!["p/Item".to_owned()]);
    // Unbounded wildcards and elements of mapped streams stay untyped.
    assert_eq!(local_types(&hir, "h"), Vec::<String>::new());
    assert_eq!(local_types(&hir, "j"), Vec::<String>::new());
    assert_eq!(
        local_types(&hir, "l"),
        vec!["java/io#fqn/IOException".to_owned()]
    );
}

#[test]
fn types_map_remapping_lambda_params_and_results() {
    let source = concat!(
        "package p;\n",
        "import java.util.Map;\n",
        "class A {\n",
        "    void run(Map<Key, Item> byKey, Key key) {\n",
        "        byKey.compute(key, (a, b) -> b.go());\n",
        "        byKey.computeIfPresent(key, (c, d) -> d.go());\n",
        "        byKey.computeIfAbsent(key, e -> e.make());\n",
        "        byKey.merge(key, null, (f, g) -> f.join(g));\n",
        "        byKey.replaceAll((h, i) -> i.go());\n",
        "        byKey.computeIfAbsent(key, j -> null).finish();\n",
        "    }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    for name in ["a", "c", "e", "h"] {
        assert_eq!(local_types(&hir, name), vec!["p/Key".to_owned()], "{name}");
    }
    for name in ["b", "d", "f", "g", "i"] {
        assert_eq!(local_types(&hir, name), vec!["p/Item".to_owned()], "{name}");
    }
    assert!(has_call(&hir, "p/Item", "finish"));
}

#[test]
fn types_lambda_params_over_streamed_arrays() {
    let source = concat!(
        "package p;\n",
        "import java.util.Arrays;\n",
        "import java.util.stream.Stream;\n",
        "class A {\n",
        "    void run(Item[] items, int[] nums, java.util.List<Item>[] lists) {\n",
        "        Stream.of(items).filter(a -> a.ok()).forEach(b -> b.go());\n",
        "        Arrays.stream(items, 0, 1).forEach(c -> c.go());\n",
        "        java.util.Arrays.stream(items).anyMatch(d -> d.ok());\n",
        "        Stream.of(nums).forEach(e -> e.go());\n",
        "        Stream.of(lists).forEach(f -> f.go());\n",
        "        Stream.of(items, items).forEach(g -> g.go());\n",
        "    }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    for name in ["a", "b", "c", "d"] {
        assert_eq!(local_types(&hir, name), vec!["p/Item".to_owned()], "{name}");
    }
    // A primitive array streams as one `int[]` element; two arrays stream as arrays.
    for name in ["e", "g"] {
        assert_eq!(local_types(&hir, name), Vec::<String>::new(), "{name}");
    }
}

#[test]
fn types_captured_locals_in_anonymous_field_initializers() {
    let source = concat!(
        "package p;\n",
        "class A {\n",
        "    void run(H local) {\n",
        "        Runnable task = new Runnable() {\n",
        "            H saved = local.handler();\n",
        "            public void run() {}\n",
        "        };\n",
        "    }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let in_init = hir.bindings.iter().any(|binding| {
        binding.name == "local"
            && binding
                .enclosing_callable
                .and_then(|idx| hir.callables.get(idx))
                .is_some_and(|callable| callable.name == "instance_init")
    });
    assert!(in_init);
}

#[test]
fn leaves_lambda_params_untyped_when_fields_may_be_inherited() {
    let source = concat!(
        "package p;\n",
        "import java.util.List;\n",
        "class A {\n",
        "    private List<Item> items;\n",
        "    class B extends Base {\n",
        "        void run() { items.forEach(a -> a.go()); }\n",
        "    }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    assert_eq!(local_types(&hir, "a"), Vec::<String>::new());
}

#[test]
fn declares_pattern_bindings() {
    let source = concat!(
        "package p;\n",
        "class A {\n",
        "    String a; String b; String c; String d; String e; String f; String g;\n",
        "    String run(Object o, M m) {\n",
        "        if (o instanceof Foo a && a.x()) {}\n",
        "        if (o instanceof Pt(Foo b, Pt(var c, var d))) { b.x(); c.x(); }\n",
        "        return switch (m) {\n",
        "            case V(Foo e) -> e.x();\n",
        "            case M.W(Foo f, M.V(var g)) -> f.x() + g.x();\n",
        "            default -> make(1, 2);\n",
        "        };\n",
        "    }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    for name in ["a", "b", "e", "f"] {
        assert_eq!(local_types(&hir, name), vec!["p/Foo".to_owned()], "{name}");
        assert!(has_call(&hir, name, "x"), "{name}");
    }
    for name in ["c", "g"] {
        assert_eq!(local_types(&hir, name), Vec::<String>::new(), "{name}");
        assert!(has_call(&hir, name, "x"), "{name}");
    }
    assert!(!has_call(&hir, "p/M", "W"));
    assert!(!has_call(&hir, "p/M", "V"));
    assert!(has_call(&hir, "this", "make"));
}

#[test]
fn keys_enum_constant_bodies_by_constant_name() {
    let source = concat!(
        "package p;\n",
        "enum E {\n",
        "    A { void m() {} },\n",
        "    B { void m() {} },\n",
        "    C;\n",
        "    void m() {}\n",
        "    Runnable r() { return new Runnable() { public void run() {} }; }\n",
        "    static class B {}\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let names: Vec<&str> = hir.types.iter().map(|decl| decl.name.as_str()).collect();
    assert!(names.contains(&"p/E$A"), "{names:?}");
    assert!(names.contains(&"p/E$2"), "{names:?}");
    assert!(names.contains(&"p/E$B"), "{names:?}");
    assert!(names.contains(&"p/E$3"), "{names:?}");
}

#[test]
fn types_locals_of_bounded_type_parameters_by_their_bound() {
    let source = concat!(
        "package p;\n",
        "import java.util.ArrayList;\n",
        "class Nodes<T extends Node> extends ArrayList<T> {\n",
        "    void run(T first) {\n",
        "        for (T node : this) { node.go(); }\n",
        "    }\n",
        "    <U extends Item & Comparable<U>> void each(U item, T other) {}\n",
        "    <T> void shadow(T loose) {}\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    assert_eq!(local_types(&hir, "first"), vec!["p/Node".to_owned()]);
    assert_eq!(local_types(&hir, "node"), vec!["p/Node".to_owned()]);
    assert_eq!(local_types(&hir, "item"), vec!["p/Item".to_owned()]);
    assert_eq!(local_types(&hir, "other"), vec!["p/Node".to_owned()]);
    assert_eq!(local_types(&hir, "loose"), vec!["T".to_owned()]);
    let run = hir
        .callables
        .iter()
        .find(|callable| callable.name == "run")
        .expect("run is a callable");
    assert_eq!(
        run.params.first().map(|param| param.type_name.as_str()),
        Some("T")
    );
}

#[test]
fn types_fields_of_bounded_class_type_parameters_by_their_bound() {
    let source = concat!(
        "package p;\n",
        "abstract class Coordinator<K, P extends Pool<K>> {\n",
        "    protected final P pool;\n",
        "    protected final P[] pools;\n",
        "    protected final K key;\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let fields: Vec<(Option<&str>, &str)> = hir.types[0]
        .fields
        .iter()
        .map(|field| (field.name.as_deref(), field.type_name.as_str()))
        .collect();
    assert_eq!(
        fields,
        [
            (Some("pool"), "p/Pool<K>"),
            (Some("pool#param"), "P"),
            (Some("pools"), "p/Pool<K>[]"),
            (Some("key"), "K"),
        ]
    );
}

#[test]
fn emits_implicit_superclass_constructor_calls() {
    let source = concat!(
        "package p;\n",
        "class Base { Base() {} Base(int x) {} }\n",
        "class Plain extends Base { Plain() { int y = 1; } Plain(int x) { super(x); } Plain(String s) { this(); } }\n",
        "class Bare extends Base { void m() {} }\n",
        "class Top { }\n",
        "class Fail extends RuntimeException { Fail() {} }\n",
        "enum E { A; E() {} }\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let ctors: Vec<(&str, usize)> = hir
        .callables
        .iter()
        .filter(|callable| callable.kind == CallableKind::Constructor)
        .map(|callable| {
            (
                callable.owner_type.as_deref().unwrap_or(""),
                callable.params.len(),
            )
        })
        .collect();
    // `Bare` gets a default constructor; `Top` (Object) and `Fail` (JDK) need none.
    assert!(ctors.contains(&("p/Bare", 0)), "{ctors:?}");
    assert!(
        !ctors.iter().any(|(owner, _)| *owner == "p/Top"),
        "{ctors:?}"
    );
    let supers: Vec<(Option<usize>, Option<u32>)> = hir
        .calls
        .iter()
        .filter(|call| call.callee == "Base")
        .map(|call| (call.enclosing_callable, call.arg_count))
        .collect();
    // Plain() implicitly, Plain(int) explicitly, and Bare's default constructor; not Plain(String).
    assert_eq!(supers.len(), 3, "{supers:?}");
    assert_eq!(
        supers.iter().filter(|(_, count)| *count == Some(0)).count(),
        2,
        "{supers:?}"
    );
    assert!(
        !hir.calls
            .iter()
            .any(|call| call.callee == "RuntimeException" || call.callee == "Enum")
    );
}

#[test]
fn emits_enum_constant_and_anonymous_superclass_constructor_calls() {
    let source = concat!(
        "package p;\n",
        "import q.Ext;\n",
        "enum E {\n",
        "    A(make()), B, C { void m() {} };\n",
        "    E() {} E(int x) {}\n",
        "    static int make() { return 1; }\n",
        "}\n",
        "class Local {}\n",
        "interface Face { void run(); }\n",
        "class Use {\n",
        "    void f() { new Local() {}; new Face() { public void run() {} }; new Ext() {}; new Other() {}; }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let init = hir
        .callables
        .iter()
        .position(|callable| {
            callable.name == "static_init" && callable.owner_type.as_deref() == Some("p/E")
        })
        .expect("enum constants get a static initializer");
    let in_init: Vec<(&str, Option<u32>)> = hir
        .calls
        .iter()
        .filter(|call| call.enclosing_callable == Some(init))
        .map(|call| (call.callee.as_str(), call.arg_count))
        .collect();
    assert_eq!(
        in_init,
        vec![
            ("E", Some(1)),
            ("make", Some(0)),
            ("E", Some(0)),
            ("E", Some(0))
        ],
        "{in_init:?}"
    );
    // Same-package `Local` and `Other` may be classes; the declared interface `Face`,
    // external `Ext` and JDK `Runnable` are skipped.
    assert!(has_call(&hir, "p/Local", "Local"));
    assert!(has_call(&hir, "p/Other", "Other"));
    assert!(!hir.calls.iter().any(|call| call.callee == "Face"));
    assert!(
        !hir.calls
            .iter()
            .any(|call| call.callee == "Ext" || call.callee == "Runnable")
    );
}

#[test]
fn attributes_field_initializers_and_instance_blocks_to_init_callables() {
    let source = concat!(
        "package p;\n",
        "class C {\n",
        "    static int s = make();\n",
        "    int a = make();\n",
        "    { make(); }\n",
        "    C() { this(1); }\n",
        "    C(int x) { super(); }\n",
        "    static int make() { return 1; }\n",
        "}\n",
        "class D { java.util.List<String> xs = new java.util.ArrayList<>(); }\n",
        "class F { int plain = 1; }\n",
        "class G { void f() { new Object() { int y = make(); static int make() { return 1; } }; } }\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let find = |owner: &str, name: &str| {
        hir.callables.iter().position(|callable| {
            callable.name == name && callable.owner_type.as_deref() == Some(owner)
        })
    };
    let calls_of = |idx: Option<usize>| -> Vec<&str> {
        hir.calls
            .iter()
            .filter(|call| call.enclosing_callable == idx)
            .map(|call| call.callee.as_str())
            .collect()
    };
    let statics = find("p/C", "static_init");
    assert!(statics.is_some_and(|idx| hir.callables[idx].is_static));
    assert_eq!(calls_of(statics), vec!["make"]);
    assert_eq!(calls_of(find("p/C", "instance_init")), vec!["make", "make"]);
    // Only the constructor not delegating to `this(...)` runs the initializers.
    let ctors: Vec<Vec<&str>> = hir
        .callables
        .iter()
        .enumerate()
        .filter(|(_, callable)| callable.name == "C")
        .map(|(idx, _)| calls_of(Some(idx)))
        .collect();
    assert_eq!(
        ctors,
        vec![vec!["C"], vec!["instance_init", "Object"]],
        "{ctors:?}"
    );
    // A class extending the JDK gets a default constructor to run its initializers.
    assert_eq!(calls_of(find("p/D", "D")), vec!["instance_init"]);
    assert!(find("p/F", "instance_init").is_none() && find("p/F", "F").is_none());
    // An anonymous class runs its initializers where it is created.
    assert_eq!(calls_of(find("p/G", "f")), vec!["instance_init"]);
    assert_eq!(calls_of(find("p/G$1", "instance_init")), vec!["make"]);
}

#[test]
fn types_lambda_params_from_functional_interface_targets() {
    let source = concat!(
        "package p;\n",
        "import java.util.Comparator;\n",
        "import java.util.function.Consumer;\n",
        "class Opt { String name() { return \"\"; } }\n",
        "class Use {\n",
        "    static final Consumer<Opt> SHOW = o -> o.name();\n",
        "    void f() { Comparator<Opt> byName = (a, b) -> a.name().compareTo(b.name()); }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let typed: Vec<(&str, Option<&str>)> = hir
        .bindings
        .iter()
        .filter(|binding| matches!(binding.name.as_str(), "o" | "a" | "b"))
        .map(|binding| {
            let ty = if let BindingSource::ExplicitType { type_name } = &binding.source {
                Some(type_name.as_str())
            } else {
                None
            };
            (binding.name.as_str(), ty)
        })
        .collect();
    assert_eq!(
        typed,
        vec![
            ("o", Some("p/Opt")),
            ("a", Some("p/Opt")),
            ("b", Some("p/Opt"))
        ],
        "{typed:?}"
    );
}

#[test]
fn lowers_annotation_elements_as_abstract_methods() {
    let source =
        "package p;\n@interface Opt { String name() default \"\"; int[] ids(); int MAX = 3; }\n";
    let hir = file(source).expect("valid Java should extract");
    let elems: Vec<(&str, bool, &[String])> = hir
        .callables
        .iter()
        .filter(|callable| callable.owner_type.as_deref() == Some("p/Opt"))
        .map(|callable| {
            (
                callable.name.as_str(),
                callable.has_body,
                callable.return_types.as_slice(),
            )
        })
        .collect();
    assert_eq!(
        elems,
        vec![
            ("name", false, &["java/lang/String".to_owned()][..]),
            ("ids", false, &["int[]".to_owned()][..])
        ]
    );
}

#[test]
fn keys_jdk_types_through_on_demand_imports() {
    let source = "package p;\nimport java.util.*;\nclass A {\n    A parent;\n    A getParent() { return parent; }\n    int idx(List<A> cmds) { return cmds.get(0).getParent() == null ? 0 : 1; }\n}\n";
    let hir = file(source).expect("valid Java should extract");
    assert!(has_call(&hir, "p/A", "getParent"));
    assert!(!has_call(&hir, "p/List", "get"));
}

#[test]
fn roots_container_accessor_chains_at_the_element_type() {
    let source = concat!(
        "package p;\nimport java.util.*;\n",
        "class A<T> {\n",
        "    Map<String, A<T>> kids; Optional<? extends A<T>> opt; List<T> raw;\n",
        "    void f(Deque<A<T>> dq) {\n",
        "        kids.get(\"k\").g(); opt.orElse(null).g(); dq.peek().g(); raw.get(0).g();\n",
        "        for (Map.Entry<String, A<T>> e : kids.entrySet()) { e.getValue().g(); }\n",
        "        Iterator<A<T>> it = dq.iterator(); it.next().g();\n",
        "    }\n",
        "    void g() {}\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let roots: Vec<(String, String)> = calls(&hir)
        .into_iter()
        .filter(|(_qual, name)| name == "g")
        .collect();
    assert_eq!(
        roots,
        vec![
            ("p/A".to_owned(), "g".to_owned()),
            ("p/A".to_owned(), "g".to_owned()),
            ("p/A".to_owned(), "g".to_owned()),
            ("this.raw.get()".to_owned(), "g".to_owned()),
            ("p/A".to_owned(), "g".to_owned()),
            ("p/A".to_owned(), "g".to_owned()),
        ]
    );
}

#[test]
fn resolves_on_demand_imports_of_member_types_declared_in_the_file() {
    let source = "package p;\nimport p.Outer.Model.*;\nclass Outer {\n    Spec spec;\n    static class Model { static class Spec {} }\n}\n";
    let hir = file(source).expect("valid Java should extract");
    let outer = hir
        .types
        .iter()
        .find(|ty| ty.name == "p/Outer")
        .expect("Outer is extracted");
    let field_types: Vec<&str> = outer
        .fields
        .iter()
        .map(|field| field.type_name.as_str())
        .collect();
    assert_eq!(field_types, vec!["p/Outer$Model$Spec"]);
}

#[test]
fn imports_the_member_types_of_workspace_supertypes_on_demand() {
    let source = "package p;\nimport q.Base;\nclass Impl extends Base implements java.util.List, Other<String> {}\n";
    let hir = file(source).expect("valid Java should extract");
    let globs: Vec<&str> = hir
        .imports
        .iter()
        .filter(|import| import.is_glob)
        .map(|import| import.path.as_str())
        .collect();
    assert_eq!(globs, vec!["q.Base", "p.Other"]);
}

#[test]
fn keeps_annotated_varargs_parameters() {
    let source = "package p;\nclass A {\n    void invoke(String key, Object @Nullable ... arguments) {}\n}\n";
    let hir = file(source).expect("valid Java should extract");
    let invoke = hir
        .callables
        .iter()
        .find(|callable| callable.name == "invoke")
        .expect("invoke is extracted");
    let params: Vec<(Option<&str>, &str)> = invoke
        .params
        .iter()
        .map(|param| (param.name.as_deref(), param.type_name.as_str()))
        .collect();
    assert_eq!(
        params,
        vec![
            (Some("key"), "java/lang/String"),
            (Some("arguments"), "java/lang/Object[]")
        ]
    );
    assert!(
        invoke.is_variadic,
        "an annotated varargs parameter is variadic"
    );
}

#[test]
fn types_enum_constants_with_bodies_as_their_body_class_in_calls() {
    let source = concat!(
        "package p;\n",
        "enum E {\n",
        "    A { void m() {} },\n",
        "    B { void m() { A.m(); C.m(); } },\n",
        "    C;\n",
        "    void m() {}\n",
        "    void n(E A) { A.m(); }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    // `A.m()` in B's body calls A's class; C has no body; the parameter `A` shadows.
    assert!(has_call(&hir, "p/E$A", "m"), "{:?}", calls(&hir));
    // B's body class extends E, so it inherits the constant field `C` (JLS 8.3): `this.C`.
    assert!(has_call(&hir, "this.C", "m"), "{:?}", calls(&hir));
    assert!(has_call(&hir, "A", "m"), "{:?}", calls(&hir));
    let fields: Vec<&str> = hir
        .types
        .iter()
        .find(|decl| decl.name == "p/E")
        .expect("E is declared")
        .fields
        .iter()
        .map(|field| field.type_name.as_str())
        .collect();
    assert_eq!(fields, vec!["p/E", "p/E", "p/E"]);
}

#[test]
fn a_bare_call_a_nested_class_inherits_is_not_the_enclosing_classs() {
    // `Resp` inherits `cookie` from `Base` (declared in this file) and `toString` from
    // `Object`, so neither bare call reaches `H`'s method of that name; `Other` inherits
    // neither `cookie` nor `size`, so its calls do.
    let source = concat!(
        "package p;\n",
        "class H {\n",
        "    H cookie(String a, String b) { return this; }\n",
        "    int size() { return 0; }\n",
        "    public String toString() { return \"\"; }\n",
        "    static abstract class Base<T> { T cookie(String a, String b) { return null; } }\n",
        "    static class Mid<T> extends Base<T> {}\n",
        "    static class Resp extends Mid<String> {\n",
        "        void run() { cookie(\"a\", \"b\"); toString(); size(); }\n",
        "    }\n",
        "    static class Other { void go() { cookie(\"a\", \"b\"); } }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let qualifier = |owner: &str, callee: &str| -> String {
        hir.calls
            .iter()
            .find(|call| {
                call.callee == callee
                    && call
                        .enclosing_callable
                        .and_then(|idx| hir.callables.get(idx))
                        .is_some_and(|callable| callable.owner_type.as_deref() == Some(owner))
            })
            .and_then(|call| call.qualifier.clone())
            .expect("the call is emitted")
    };
    assert_eq!(qualifier("p/H$Resp", "cookie"), "this");
    assert_eq!(qualifier("p/H$Resp", "toString"), "this");
    assert_eq!(qualifier("p/H$Resp", "size"), "p/H");
    assert_eq!(qualifier("p/H$Other", "cookie"), "p/H");
}

#[test]
fn a_native_method_is_a_bodyless_callable() {
    // A native method has no body but is still the declared target of a call (JLS 8.4.3.4),
    // like an abstract one.
    let source = concat!(
        "package p;\n",
        "final class B {\n",
        "    private static final int N = size();\n",
        "    public static native int size();\n",
        "    native void update(int x);\n",
        "    void f() { update(1); }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let bodyless: Vec<(&str, bool)> = hir
        .callables
        .iter()
        .filter(|callable| matches!(callable.name.as_str(), "size" | "update" | "f"))
        .map(|callable| (callable.name.as_str(), callable.has_body))
        .collect();
    assert_eq!(
        bodyless,
        vec![("size", false), ("update", false), ("f", true)]
    );
    assert!(has_call(&hir, "this", "update"));
}

#[test]
fn an_array_type_keeps_every_dimension() {
    // `Node[][]` indexed once is still `Node[]`, not `Node`: collapsing dimensions makes
    // `table[i][j].m()` look like a call on an array.
    let source = concat!(
        "package p;\n",
        "class Node { void m() {} }\n",
        "class Grid {\n",
        "    Node[][] table;\n",
        "    int[] flat;\n",
        "    Node[][][] cube;\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let fields: Vec<(Option<&str>, &str)> = hir.types[1]
        .fields
        .iter()
        .map(|field| (field.name.as_deref(), field.type_name.as_str()))
        .collect();
    assert_eq!(
        fields,
        [
            (Some("table"), "p/Node[][]"),
            (Some("flat"), "int[]"),
            (Some("cube"), "p/Node[][][]"),
        ]
    );
}

#[test]
fn an_enum_constant_body_does_not_shadow_a_type_named_like_the_constant() {
    // Inside constant `Map`'s body, `Map.Builder` is the imported `q.Map`'s member type: the
    // body class `E$Map` has no name a type reference can spell (JLS 8.9.1).
    let source = concat!(
        "package p;\n",
        "import q.Map;\n",
        "enum E {\n",
        "    Map { void f() { new Map.Builder().build(); } };\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    assert!(has_call(&hir, "q/Map$Builder", "Builder"));
    assert!(has_call(&hir, "q/Map$Builder", "build"));
}

#[test]
fn leaves_lambda_params_it_cannot_type_to_where_the_lambda_goes() {
    let source = concat!(
        "package p;\n",
        "import java.util.function.BiFunction;\n",
        "class A {\n",
        "    private Visitor<Node> visitor;\n",
        "    private BiFunction<Node, Boolean, String> format;\n",
        "    void run(Registry r, boolean c) {\n",
        "        r.each(1, (a, b) -> a.go());\n",
        "        this.visitor = c ? null : (d) -> d.go();\n",
        "        Visitor<Node> e = n -> n.go();\n",
        "        format = c ? null : (f, g) -> f.go();\n",
        "    }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let lambda = |name: &str| {
        hir.bindings
            .iter()
            .find(|binding| binding.name == name)
            .map(|binding| binding.source.clone())
    };
    let each = hir
        .calls
        .iter()
        .find(|call| call.callee == "each")
        .expect("r.each(..) is a call site");
    assert_eq!(each.arg_count, Some(2));
    // Argument 1 of `r.each(..)`, parameters 0 and 1.
    for (name, param_index) in [("a", 0), ("b", 1)] {
        assert_eq!(
            lambda(name),
            Some(BindingSource::LambdaParam {
                call: Some(each.span),
                arg_index: 1,
                param_index,
                declared: None,
            })
        );
    }
    // Assigned to a field of a workspace interface type, and declared as one.
    for name in ["d", "n"] {
        assert_eq!(
            lambda(name),
            Some(BindingSource::LambdaParam {
                call: None,
                arg_index: 0,
                param_index: 0,
                declared: Some("p/Visitor<p/Node>".to_owned()),
            })
        );
    }
    // A JDK functional interface the adapter types itself.
    assert_eq!(local_types(&hir, "f"), ["p/Node"]);
    // `Boolean` is keyed in the file's package first: a same-package `Boolean` would shadow
    // `java.lang.Boolean` (JLS 6.4.1), which the fallback import names otherwise.
    assert_eq!(local_types(&hir, "g"), ["p/Boolean"]);
    assert!(
        hir.imports
            .iter()
            .any(|import| import.path == "java.lang.Boolean"
                && import.alias.as_deref() == Some("p/Boolean")),
        "{:?}",
        hir.imports
    );
}

#[test]
fn inner_class_falls_back_to_enclosing_class_for_inherited_fields() {
    let source = concat!(
        "package p;\n",
        "import java.nio.file.Path;\n",
        "import java.nio.file.SimpleFileVisitor;\n",
        "class Stage extends PipelineStage {\n",
        "    class Listener implements MatchListener {\n",
        "        void onMatch() { workerContext.run(); }\n",
        "    }\n",
        "    class Visitor extends SimpleFileVisitor<Path> {\n",
        "        void visit() { observer.notifyDone(); }\n",
        "    }\n",
        "    class SubInner extends LocalBase {\n",
        "        void go() { ownInherited.ping(); }\n",
        "    }\n",
        "    static class StaticNested {\n",
        "        void go() { workerContext.run(); }\n",
        "    }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let qualifier = |owner: &str, callee: &str| -> String {
        hir.calls
            .iter()
            .find(|call| {
                call.callee == callee
                    && call
                        .enclosing_callable
                        .and_then(|idx| hir.callables.get(idx))
                        .is_some_and(|callable| callable.owner_type.as_deref() == Some(owner))
            })
            .and_then(|call| call.qualifier.clone())
            .expect("the call is emitted")
    };
    assert_eq!(
        qualifier("p/Stage$Listener", "run"),
        "p/Stage.workerContext"
    );
    assert_eq!(
        qualifier("p/Stage$Visitor", "notifyDone"),
        "p/Stage.observer"
    );
    assert_eq!(qualifier("p/Stage$SubInner", "ping"), "this.ownInherited");
    assert_eq!(
        qualifier("p/Stage$StaticNested", "run"),
        "this.workerContext"
    );
}

#[test]
fn emits_union_type_for_multi_catch_with_workspace_exceptions() {
    let source = concat!(
        "package p;\n",
        "class Service {\n",
        "    void handle() {\n",
        "        try {\n",
        "            work();\n",
        "        } catch (IllegalArgumentException | InvalidResourceNameException e) {\n",
        "            e.getMessage();\n",
        "        }\n",
        "    }\n",
        "    void work() {}\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    assert_eq!(
        local_types(&hir, "e"),
        // `IllegalArgumentException` is keyed in the package first (a same-package class of
        // the name would shadow `java.lang`'s), with `java.lang` as its fallback import.
        vec!["p/IllegalArgumentException | p/InvalidResourceNameException".to_owned()]
    );
}

#[test]
fn roots_single_value_holder_and_removal_notification_accessors() {
    let source = concat!(
        "package p;\n",
        "import com.google.common.cache.RemovalNotification;\n",
        "import com.google.common.util.concurrent.ListenableFuture;\n",
        "import java.util.concurrent.CompletableFuture;\n",
        "import java.util.concurrent.Future;\n",
        "import java.util.concurrent.TimeUnit;\n",
        "import java.util.concurrent.atomic.AtomicReference;\n",
        "import java.util.function.Supplier;\n",
        "class A {\n",
        "    Supplier<Node> sup;\n",
        "    AtomicReference<Node> ref;\n",
        "    void f(Future<Node> fut, ListenableFuture<Node> lf, CompletableFuture<Node> cf, RemovalNotification<String, Node> note) {\n",
        "        sup.get().g();\n",
        "        ref.get().g();\n",
        "        fut.get().g();\n",
        "        lf.get(1, TimeUnit.SECONDS).g();\n",
        "        cf.join().g();\n",
        "        note.getValue().g();\n",
        "    }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let roots: Vec<(String, String)> = calls(&hir)
        .into_iter()
        .filter(|(_qual, name)| name == "g")
        .collect();
    assert_eq!(roots, vec![("p/Node".to_owned(), "g".to_owned()); 6]);
}

/// Returns the `arg_types` of the first call site to `callee` in `hir`.
fn call_arg_types<'hir>(hir: &'hir File, callee: &str) -> Vec<Option<&'hir str>> {
    hir.calls
        .iter()
        .find(|call| call.callee == callee)
        .expect("call site should be emitted")
        .arg_types
        .iter()
        .map(Option::as_deref)
        .collect()
}

#[test]
fn extracts_arg_types_for_literals_casts_arrays_and_creations() {
    let source = concat!(
        "package p;\n",
        "import java.util.ArrayList;\n",
        "class Demo {\n",
        "    void run(Object raw) {\n",
        "        mLiterals(\"hi\", 'a', 42, 42L, 0xffl, 1.5f, 2.5, true, false, null);\n",
        "        mCasts((byte[]) raw, (String) raw, (int) raw);\n",
        "        mNews(new Helper(), new ArrayList<String>(), new byte[4], new int[2][3], new String[]{\"a\"});\n",
        "        mSpecial(String.class, int.class, this);\n",
        "    }\n",
        "}\n",
        "class Helper {}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    assert_eq!(
        call_arg_types(&hir, "mLiterals"),
        vec![
            Some("java/lang#fqn/String"),
            Some("char"),
            Some("int"),
            Some("long"),
            Some("long"),
            Some("float"),
            Some("double"),
            Some("boolean"),
            Some("boolean"),
            Some("<null>"),
        ]
    );
    assert_eq!(
        call_arg_types(&hir, "mCasts"),
        vec![Some("byte[]"), Some("java/lang/String"), Some("int")]
    );
    assert_eq!(
        call_arg_types(&hir, "mNews"),
        vec![
            Some("p/Helper"),
            Some("java/util/ArrayList<java/lang/String>"),
            Some("byte[]"),
            Some("int[][]"),
            Some("java/lang/String[]"),
        ]
    );
    assert_eq!(
        call_arg_types(&hir, "mSpecial"),
        vec![
            // A class literal is a `Class<X>` (JLS 15.8.2); one of a primitive is raw here.
            Some("java/lang/Class<java/lang/String>"),
            Some("java/lang/Class"),
            Some("p/Demo"),
        ]
    );
}

#[test]
fn extracts_arg_types_for_locals_fields_enums_and_ops() {
    let source = concat!(
        "package p;\n",
        "import ext.Other;\n",
        "enum Mode { FAST, SLOW }\n",
        "class Base {}\n",
        "class Box<T, B extends Base> {\n",
        "    private byte[] buf;\n",
        "    void run(int count, byte small, boolean flag, String label, T anyVal, B boundVal) {\n",
        "        long total = 0L;\n",
        "        mScope(count, total, this.buf, buf.length, buf[0], Mode.FAST, Other.CONST, anyVal, boundVal);\n",
        "        mOps(!flag, -small, -total, (label), count == 0, label instanceof String, \"k=\" + unknown(), count + total, flag ? label : null, flag ? label : count);\n",
        "        mUnknown(unknown(), Other.CONST);\n",
        "    }\n",
        "    Object unknown() { return null; }\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    assert_eq!(
        call_arg_types(&hir, "mScope"),
        vec![
            Some("int"),
            Some("long"),
            Some("byte[]"),
            Some("int"),
            Some("byte"),
            Some("p/Mode"),
            // A field of another file's class: left to the core to type (JAVA-4).
            Some("#expr:ext/Other.CONST"),
            None,
            Some("p/Base"),
        ]
    );
    assert_eq!(
        call_arg_types(&hir, "mOps"),
        vec![
            Some("boolean"),
            Some("int"),
            Some("long"),
            Some("java/lang/String"),
            Some("boolean"),
            Some("boolean"),
            Some("java/lang#fqn/String"),
            Some("long"),
            Some("java/lang/String"),
            None,
        ]
    );
    // Call results and fields the extractor cannot type go to the core as expressions.
    assert_eq!(
        call_arg_types(&hir, "mUnknown"),
        vec![Some("#expr:this.unknown()"), Some("#expr:ext/Other.CONST")]
    );
}

#[test]
fn extracts_arg_types_for_constructors_and_explicit_ctor_calls() {
    let source = concat!(
        "package p;\n",
        "class Parent {\n",
        "    Parent(String name) {}\n",
        "    Parent(int code) {}\n",
        "}\n",
        "class Child extends Parent {\n",
        "    Child() { this(\"default\", 1); }\n",
        "    Child(String name, int code) { super(name); }\n",
        "    static Child make() { return new Child(\"a\", 2); }\n",
        "}\n",
        "enum Tag {\n",
        "    ALPHA(\"a\"),\n",
        "    BETA(1);\n",
        "    Tag(String label) {}\n",
        "    Tag(int code) {}\n",
        "}\n",
    );
    let hir = file(source).expect("valid Java should extract");
    let child_calls: Vec<Vec<Option<&str>>> = hir
        .calls
        .iter()
        .filter(|call| call.callee == "Child")
        .map(|call| call.arg_types.iter().map(Option::as_deref).collect())
        .collect();
    assert_eq!(
        child_calls,
        vec![
            vec![Some("java/lang#fqn/String"), Some("int")],
            vec![Some("java/lang#fqn/String"), Some("int")],
        ]
    );
    assert_eq!(
        call_arg_types(&hir, "Parent"),
        vec![Some("java/lang/String")]
    );
    let tag_calls: Vec<Vec<Option<&str>>> = hir
        .calls
        .iter()
        .filter(|call| call.callee == "Tag")
        .map(|call| call.arg_types.iter().map(Option::as_deref).collect())
        .collect();
    assert_eq!(
        tag_calls,
        vec![vec![Some("java/lang#fqn/String")], vec![Some("int")]]
    );
}

#[test]
fn defers_shadowable_java_lang_names_to_same_package_with_stdlib_fallback() {
    let source = concat!(
        "package com.acme.model;\n",
        "class Reader {\n",
        "    void read(Module m, Record r, String s) {\n",
        "        new Deprecated().mark();\n",
        "        m.accept();\n",
        "        r.accept();\n",
        "    }\n",
        "}\n",
    );
    let hir = file(source).expect("parse should succeed");
    assert!(has_call(&hir, "com/acme/model/Deprecated", "Deprecated"));
    assert_eq!(
        hir.imports
            .iter()
            .find(|imp| imp.alias.as_deref() == Some("com/acme/model/Deprecated"))
            .map(|imp| imp.path.as_str()),
        Some("java.lang.Deprecated")
    );
    assert_eq!(
        hir.imports
            .iter()
            .find(|imp| imp.alias.as_deref() == Some("com/acme/model/Module"))
            .map(|imp| imp.path.as_str()),
        Some("java.lang.Module")
    );
    assert_eq!(
        hir.imports
            .iter()
            .find(|imp| imp.alias.as_deref() == Some("com/acme/model/Record"))
            .map(|imp| imp.path.as_str()),
        Some("java.lang.Record")
    );
    let params = &hir.callables[0].params;
    assert_eq!(params[0].type_name, "com/acme/model/Module");
    assert_eq!(params[1].type_name, "com/acme/model/Record");
    assert_eq!(params[2].type_name, "java/lang/String");
}

#[test]
fn specializes_class_literal_and_stream_of_array_calls() {
    let source = concat!(
        "package com.acme.app;\n",
        "import java.util.EnumSet;\n",
        "import java.util.stream.Stream;\n",
        "enum Mode {\n",
        "    A;\n",
        "    static final EnumSet<Mode> ALL = EnumSet.allOf(Mode.class);\n",
        "    boolean ok() { return true; }\n",
        "    static void find() {\n",
        "        Mode.ALL.stream().filter(m -> m.ok()).findFirst();\n",
        "    }\n",
        "}\n",
        "class Pool {\n",
        "    <T> T get(int idx, Class<T> cls) { return null; }\n",
        "    void use(Holder h) {\n",
        "        get(0, Entry.class).read();\n",
        "        Stream.of(h.items()).forEach(e -> e.visit());\n",
        "    }\n",
        "}\n",
    );
    let hir = file(source).expect("parse should succeed");
    assert_eq!(local_types(&hir, "m"), vec!["com/acme/app/Mode"]);
    // A class-literal argument implies no type argument in the chain text: the resolver
    // infers `T` from the argument's type and the declared `Class<T>` parameter.
    assert!(has_call(&hir, "this.get()", "read"));
    assert!(!has_call(&hir, "this.get<com/acme/app/Entry>()", "read"));
    assert_eq!(
        call_arg_types(&hir, "get"),
        vec![Some("int"), Some("java/lang/Class<com/acme/app/Entry>")]
    );
    let inferred_elem: Vec<&str> = hir
        .bindings
        .iter()
        .filter(|binding| binding.name == "e")
        .filter_map(|binding| {
            if let BindingSource::FieldAccess { expr } = &binding.source {
                Some(expr.as_str())
            } else {
                None
            }
        })
        .collect();
    assert_eq!(inferred_elem, vec!["h.items()[0]"]);
}

#[test]
fn extracts_jdk_constants_primitive_calls_multiple_static_imports_and_returned_lambdas() {
    let source = concat!(
        "package com.acme;\n",
        "import static com.acme.A.check;\n",
        "import static com.acme.B.check;\n",
        "import java.lang.reflect.AccessibleObject;\n",
        "import java.lang.reflect.Member;\n",
        "import java.util.List;\n",
        "class Use {\n",
        "    void args(String s, List<String> l) {\n",
        "        m(Float.NaN, Double.NaN, Integer.MAX_VALUE, s.length(), l.size(), Math.max(1, 2));\n",
        "        check(\"x\");\n",
        "    }\n",
        "    <M extends AccessibleObject & Member> void intersect(M m) {\n",
        "        m.setAccessible(true);\n",
        "        m.getName().trim();\n",
        "    }\n",
        "    ExtCustomizer retLambda() { return cm -> cm.createCache(\"k\"); }\n",
        "}\n",
    );
    let hir = file(source).expect("parse should succeed");
    assert_eq!(
        call_arg_types(&hir, "m"),
        vec![
            Some("float"),
            Some("double"),
            Some("int"),
            Some("int"),
            Some("int"),
            Some("int"),
        ]
    );
    let check_call = hir
        .calls
        .iter()
        .find(|call| call.callee == "check")
        .expect("check call emitted");
    assert_eq!(
        check_call.outer_receivers,
        vec!["com/acme/A".to_owned(), "com/acme/B".to_owned()]
    );
    let get_name = hir
        .calls
        .iter()
        .find(|call| call.callee == "getName")
        .expect("getName call emitted");
    assert_eq!(
        get_name.qualifier.as_deref(),
        Some("java/lang/reflect/Member")
    );
    let trim = hir
        .calls
        .iter()
        .find(|call| call.callee == "trim")
        .expect("trim call emitted");
    assert_eq!(
        trim.qualifier.as_deref(),
        Some("java/lang/reflect/Member.getName()")
    );
    let cm_binding = hir
        .bindings
        .iter()
        .find(|binding| binding.name == "cm")
        .expect("returned lambda param cm bound");
    assert_eq!(
        cm_binding.source,
        BindingSource::LambdaParam {
            call: None,
            arg_index: 0,
            param_index: 0,
            declared: Some("com/acme/ExtCustomizer".to_owned()),
        }
    );
}

#[test]
fn encodes_lambda_and_array_method_ref_arities_in_arg_types() {
    let source = concat!(
        "package com.acme;\n",
        "class Use {\n",
        "    void fn() {}\n",
        "    void run() {\n",
        "        take(() -> {}, x -> x, (a, b) -> a, (int a, String... b) -> a, String[]::new, String::length);\n",
        "    }\n",
        "}\n",
    );
    let hir = file(source).expect("parse should succeed");
    assert_eq!(
        call_arg_types(&hir, "take"),
        vec![
            Some("<lambda>:0"),
            Some("<lambda>:1"),
            Some("<lambda>:2"),
            Some("<lambda>:2"),
            Some("<lambda>:1"),
            Some("<lambda>"),
        ]
    );
}
