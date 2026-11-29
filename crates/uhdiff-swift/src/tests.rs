//! Unit tests for the Swift extractor.

use uhdiff_hir::hir::{self, BindingSource, CallableKind, TypeKind};

use crate::extract;

/// Parses `src` into HIR.
fn parse(src: &str) -> hir::File {
    extract::file(src).expect("swift parses")
}

/// Returns `(qualifier, callee)` pairs of every call site.
fn calls(file: &hir::File) -> Vec<(Option<&str>, &str)> {
    file.calls
        .iter()
        .map(|call| (call.qualifier.as_deref(), call.callee.as_str()))
        .collect()
}

#[test]
fn imports_are_module_globs() {
    let file = parse("import Foundation\n@testable import CliParser\nimport struct Foo.Bar\n");
    let imports: Vec<(&str, Option<&str>, bool)> = file
        .imports
        .iter()
        .map(|imp| (imp.path.as_str(), imp.symbol.as_deref(), imp.is_glob))
        .collect();
    assert_eq!(
        imports,
        vec![
            ("Foundation", None, true),
            ("CliParser", None, true),
            ("Foo", Some("Bar"), false),
        ]
    );
}

#[test]
fn types_inheritance_and_fields() {
    let file = parse(
        "struct Server: Base, Runner {\n  var store: Store\n  let items: [Item]\n  var map: [String: Item]?\n}\nprotocol Runner: AnyObject { var name: String { get } }\nenum Kind { case a(Payload) }\nclass Sub: Server {}\ntypealias Alias = Server\n",
    );
    let server = file
        .types
        .iter()
        .find(|ty| ty.name == "Server")
        .expect("Server");
    assert_eq!(server.kind, TypeKind::Struct);
    let fields: Vec<(Option<&str>, &str)> = server
        .fields
        .iter()
        .map(|field| (field.name.as_deref(), field.type_name.as_str()))
        .collect();
    assert_eq!(
        fields,
        vec![
            (None, "Base"),
            (None, "Runner"),
            (Some("store"), "Store"),
            (Some("items"), "Array<Item>"),
            (Some("items"), "Item"),
            (Some("map"), "Dictionary<String, Item>"),
            (Some("map"), "String"),
            (Some("map"), "Item"),
            (Some("init"), "func()"),
            // A type nested in `Server` by an extension in another file would shadow these.
            (Some("store"), "Server~Store"),
            (Some("store"), "Base~Store"),
            (Some("store"), "Runner~Store"),
            (Some("items"), "Server~Item"),
            (Some("items"), "Base~Item"),
            (Some("items"), "Runner~Item"),
            (Some("map"), "Server~Item"),
            (Some("map"), "Base~Item"),
            (Some("map"), "Runner~Item"),
        ]
    );
    let runner = file
        .types
        .iter()
        .find(|ty| ty.name == "Runner")
        .expect("Runner");
    assert_eq!(runner.kind, TypeKind::Interface);
    assert_eq!(runner.methods, Vec::<String>::new());
    let kind = file
        .types
        .iter()
        .find(|ty| ty.name == "Kind")
        .expect("Kind");
    assert!(
        kind.fields
            .iter()
            .any(|field| field.name.as_deref() == Some("a") && field.type_name == "Payload")
    );
    let alias = file
        .types
        .iter()
        .find(|ty| ty.name == "Alias")
        .expect("Alias");
    assert_eq!(alias.alias_target.as_deref(), Some("Server"));
}

#[test]
fn extension_methods_attach_to_extended_type() {
    let file = parse(
        "struct Foo {}\nextension Foo: CustomStringConvertible, Runner {\n  func go() {}\n  var description: String { \"\" }\n}\n",
    );
    let foo = file.types.iter().find(|ty| ty.name == "Foo").expect("Foo");
    assert!(
        foo.fields
            .iter()
            .any(|field| field.name.is_none() && field.type_name == "Runner")
    );
    let owners: Vec<(&str, Option<&str>)> = file
        .callables
        .iter()
        .map(|callable| (callable.name.as_str(), callable.owner_type.as_deref()))
        .collect();
    assert_eq!(
        owners,
        vec![("go", Some("Foo")), ("description", Some("Foo"))]
    );
    assert_eq!(file.types.len(), 1);
}

#[test]
fn initializers_are_constructors() {
    let file = parse(
        "import Mod\nstruct Foo {\n  init(x: Int) {}\n  static func make() -> Foo { Foo(x: 1) }\n}\nfunc build() { let a = Foo.init(x: 2); _ = Mod.Foo(x: 3); _ = Self.make() }\n",
    );
    let init = file.callables.first().expect("init");
    assert_eq!(init.name, "init");
    assert_eq!(init.kind, CallableKind::Constructor);
    assert_eq!(init.return_types, vec!["Foo".to_owned()]);
    let foo = file.types.first().expect("Foo");
    assert!(
        !foo.fields
            .iter()
            .any(|field| field.name.as_deref() == Some("init"))
    );
    let sites = calls(&file);
    assert!(sites.contains(&(Some("Foo"), "init")));
    assert_eq!(
        sites
            .iter()
            .filter(|site| **site == (Some("Foo"), "init"))
            .count(),
        3
    );
}

#[test]
fn member_static_chained_and_implicit_self_calls() {
    let file = parse(
        "struct Server {\n  var store: Store\n  func run(client: Client) {\n    store.save()\n    self.store.save()\n    client.send().wait()\n    Server.make()\n    helper()\n    print(1)\n  }\n  func helper() {}\n}\n",
    );
    let sites = calls(&file);
    assert_eq!(
        sites,
        vec![
            (Some("self.store"), "save"),
            (Some("self.store"), "save"),
            (Some("client"), "send"),
            (Some("client.send()"), "wait"),
            (Some("Server"), "make"),
            (None, "helper"),
            (None, "print"),
        ]
    );
}

#[test]
fn bindings_carry_types() {
    let file = parse(
        "func run(items: [Item], cb: @escaping () -> Void) {\n  let a = Foo(x: 1)\n  var b: Bar? = nil\n  let c = a.make()\n  if let d = a.maybe() { d.go() }\n  for item in items { item.fire() }\n  items.forEach { $0.fire() }\n}\n",
    );
    let binding = |name: &str| {
        file.bindings
            .iter()
            .find(|bind| bind.name == name)
            .map(|bind| bind.source.clone())
            .expect("binding")
    };
    assert_eq!(
        binding("a"),
        BindingSource::ExplicitType {
            type_name: "Foo".to_owned()
        }
    );
    assert_eq!(
        binding("b"),
        BindingSource::ExplicitType {
            type_name: "Bar".to_owned()
        }
    );
    assert_eq!(
        binding("c"),
        BindingSource::CallReturn {
            expr: "a.make()".to_owned(),
            return_index: 0
        }
    );
    assert_eq!(
        binding("d"),
        BindingSource::CallReturn {
            expr: "a.maybe()".to_owned(),
            return_index: 0
        }
    );
    assert_eq!(
        binding("cb"),
        BindingSource::FunctionValue {
            target: "<closure>".to_owned()
        }
    );
    assert_eq!(
        binding("item"),
        BindingSource::ExplicitType {
            type_name: "Item".to_owned()
        }
    );
    assert_eq!(
        binding("$0"),
        BindingSource::ExplicitType {
            type_name: "Item".to_owned()
        }
    );
}

#[test]
fn subscripts_are_not_calls() {
    let file = parse("func run(map: [String: Item]) { map[\"a\"]?.go() }\n");
    assert_eq!(calls(&file), vec![(Some("Item"), "go")]);
}

#[test]
fn xctest_subclass_methods_are_tests() {
    let file = parse(
        "import XCTest\nfinal class FooTests: XCTestCase {\n  func testA() { XCTAssertTrue(true) }\n}\nfunc helper() {}\n",
    );
    let flags: Vec<(&str, bool)> = file
        .callables
        .iter()
        .map(|callable| (callable.name.as_str(), callable.is_test))
        .collect();
    assert_eq!(flags, vec![("testA", true), ("helper", false)]);
}

#[test]
fn super_calls_target_the_superclass() {
    let file = parse("class Sub: Base {\n  override init() { super.init() }\n}\n");
    assert_eq!(calls(&file), vec![(Some("Base"), "init")]);
}

#[test]
fn bare_calls_in_stdlib_extensions_are_self_members() {
    let file = parse(
        "extension BidirectionalCollection {\n  var pick: Element? { first { _ in true } ?? helper() }\n}\nfunc helper() -> Int? { nil }\n",
    );
    assert_eq!(
        calls(&file),
        vec![(Some("self"), "first"), (None, "helper")]
    );
}

#[test]
fn synthesized_initializers_are_not_call_targets() {
    let file = parse(
        "struct Index: RawRepresentable { var rawValue: Int }\nstruct Built { init(x: Int) {} }\nstruct Later {}\nextension Later { init(y: Int) {} }\nfunc run() { _ = Index(rawValue: 1); _ = Built(x: 1); _ = Later(y: 2) }\n",
    );
    assert_eq!(
        calls(&file),
        vec![(Some("Built"), "init"), (Some("Later"), "init")]
    );
}

#[test]
fn implicit_member_calls_take_the_contextual_type() {
    let file = parse(
        "struct Name {\n  static func make() -> Name { Name() }\n  init() {}\n  init(flag: Bool) { self = .make() }\n  func other() -> Name { return flag ? .make() : .init() }\n  func local() { let n: Name = .make(); use(.make()) }\n}\n",
    );
    let sites: Vec<(Option<&str>, &str, bool)> = file
        .calls
        .iter()
        .filter(|site| site.callee != "use" && !site.is_property_access)
        .map(|site| {
            (
                site.qualifier.as_deref(),
                site.callee.as_str(),
                site.contextual_arg.is_some(),
            )
        })
        .collect();
    assert_eq!(
        sites,
        vec![
            (Some("Name"), "init", false),
            (Some("Name"), "make", false),
            (Some("Name"), "make", false),
            (Some("Name"), "init", false),
            (Some("Name"), "make", false),
            (None, "make", true),
        ]
    );
}

#[test]
fn enum_cases_are_function_typed_fields() {
    let file = parse("enum Kind { case a(Payload), b }\n");
    let kind = file.types.first().expect("Kind");
    let fields: Vec<(Option<&str>, &str)> = kind
        .fields
        .iter()
        .map(|field| (field.name.as_deref(), field.type_name.as_str()))
        .collect();
    assert_eq!(
        fields,
        vec![
            (Some("a"), "func()"),
            (Some("a~payload0"), "Payload"),
            (Some("a"), "Payload"),
            (Some("b"), "Kind"),
            (Some("init"), "func()"),
            (Some("a~payload0"), "Kind~Payload"),
            (Some("a"), "Kind~Payload"),
        ]
    );
}

#[test]
fn nested_functions_fold_into_enclosing_callable() {
    let file = parse(
        "struct A {\n  func outer() {\n    func inner(x: Int) { work(); inner(x: 0) }\n    inner(x: 1)\n    [1].forEach(inner)\n  }\n}\n",
    );
    let names: Vec<(&str, Option<&str>)> = file
        .callables
        .iter()
        .map(|callable| (callable.name.as_str(), callable.owner_type.as_deref()))
        .collect();
    assert_eq!(names, vec![("outer", Some("A"))]);
    let sites: Vec<(Option<usize>, &str)> = file
        .calls
        .iter()
        .map(|call| (call.enclosing_callable, call.callee.as_str()))
        .collect();
    assert_eq!(sites, vec![(Some(0), "work"), (Some(0), "forEach")]);
    let foreach = file.calls.last().expect("forEach");
    assert!(
        foreach.callback_args.is_empty(),
        "{:?}",
        foreach.callback_args
    );
    assert!(
        file.bindings
            .iter()
            .any(|binding| binding.name == "x" && binding.enclosing_callable == Some(0)),
        "{:?}",
        file.bindings
    );
}

#[test]
fn computed_property_reads_are_calls() {
    let file = parse(
        "struct P {\n  var stack: [Int] { [] }\n  static var sep: String { \".\" }\n  var stored: Int = 0\n  func run(other: P) {\n    _ = stack\n    _ = self.stack\n    _ = other.stack\n    _ = P.sep\n    _ = stored\n    _ = self.stored\n    f(stack: 1)\n  }\n}\n",
    );
    let sites: Vec<(Option<&str>, &str)> = calls(&file)
        .into_iter()
        .filter(|site| site.1 != "f")
        .collect();
    assert_eq!(
        sites,
        vec![
            (Some("self"), "stack"),
            (Some("self"), "stack"),
            (Some("other"), "stack"),
            (Some("P"), "sep"),
        ]
    );
}

#[test]
fn private_computed_properties_and_backticked_names() {
    let file = parse(
        "struct H {\n  private var hidden: Int { 0 }\n  static var `default`: H { H() }\n  func run() { _ = hidden; _ = H.`default` }\n}\n",
    );
    let names: Vec<&str> = file
        .callables
        .iter()
        .map(|callable| callable.name.as_str())
        .collect();
    assert_eq!(names, vec!["hidden", "default", "run"]);
    let sites: Vec<(Option<&str>, &str)> = calls(&file)
        .into_iter()
        .filter(|site| site.1 != "init")
        .collect();
    // A private property is file-private to the core, so its reads are emitted too.
    assert_eq!(
        sites,
        vec![(Some("self"), "hidden"), (Some("H"), "default")]
    );
    assert!(file.calls.iter().all(|call| call.is_property_access));
    let flags: Vec<(bool, bool, hir::Visibility)> = file
        .callables
        .iter()
        .map(|callable| {
            (
                callable.is_property,
                callable.is_static,
                callable.visibility,
            )
        })
        .collect();
    assert_eq!(
        flags,
        vec![
            (true, false, hir::Visibility::File),
            (true, true, hir::Visibility::Module),
            (false, false, hir::Visibility::Module),
        ]
    );
}

#[test]
fn visibility_follows_modifiers_extensions_and_private_types() {
    let file = parse(
        "public struct A {
  public func a() {}
  func b() { func inner() {} }
  fileprivate func c() {}
  public private(set) var d: Int { 0 }
}
private struct P { public func e() {} }
public extension A { func f() {} }
private extension A { func g() {} }
open class O { open class func h() {} }
func top() {}
",
    );
    let vis: Vec<(&str, hir::Visibility, bool)> = file
        .callables
        .iter()
        .filter(|callable| callable.kind != CallableKind::Constructor)
        .map(|callable| {
            (
                callable.name.as_str(),
                callable.visibility,
                callable.is_static,
            )
        })
        .collect();
    assert_eq!(
        vis,
        vec![
            ("a", hir::Visibility::Public, false),
            ("b", hir::Visibility::Module, false),
            ("c", hir::Visibility::File, false),
            ("d", hir::Visibility::Public, false),
            ("e", hir::Visibility::File, false),
            ("f", hir::Visibility::Public, false),
            ("g", hir::Visibility::File, false),
            ("h", hir::Visibility::Public, true),
            ("top", hir::Visibility::Module, false),
        ]
    );
}

/// A callable's name, parameter labels, variadic flag and number of defaulted parameters.
type Shape<'file> = (&'file str, Option<Vec<Option<&'file str>>>, bool, u32);

#[test]
fn parameter_labels_and_arity() {
    let file = parse(
        "struct A {
  static func f(_ x: Int, at y: Int = 0, z: String..., w: Int) {}
  init(a: Int, _ b: Int = 1) {}
  subscript(i: Int, by j: Int) -> Int { 1 }
}
",
    );
    let shapes: Vec<Shape<'_>> = file
        .callables
        .iter()
        .map(|callable| {
            (
                callable.name.as_str(),
                callable
                    .param_labels
                    .as_ref()
                    .map(|labels| labels.iter().map(Option::as_deref).collect()),
                callable.is_variadic,
                callable.optional_params,
            )
        })
        .collect();
    assert_eq!(
        shapes,
        vec![
            (
                "f",
                Some(vec![None, Some("at"), Some("z"), Some("w"), Some("<sync>")]),
                true,
                1
            ),
            (
                "init",
                Some(vec![Some("a"), None, Some("<sync>")]),
                false,
                1
            ),
            ("subscript", Some(vec![None, Some("by")]), false, 0),
        ]
    );
}

#[test]
fn call_sites_carry_argument_labels_but_not_the_first_trailing_closure() {
    let file = parse(
        "func h() {
  f(1, at: 2, w: 3)
  g()
  A(name: \"a\")
  x.run(a: 1) { }
  x.each(a: 1) { } other: { }
}
",
    );
    let labels: Vec<(&str, Option<Vec<Option<&str>>>)> = file
        .calls
        .iter()
        .map(|call| {
            (
                call.callee.as_str(),
                call.arg_labels
                    .as_ref()
                    .map(|labels| labels.iter().map(Option::as_deref).collect()),
            )
        })
        .collect();
    assert_eq!(
        labels,
        vec![
            ("f", Some(vec![None, Some("at"), Some("w"), Some("<sync>")])),
            ("g", Some(vec![Some("<sync>")])),
            ("init", Some(vec![Some("name"), Some("<sync>")])),
            ("run", Some(vec![Some("a")])),
            ("each", Some(vec![Some("a"), Some("other")])),
        ]
    );
    let counts: Vec<Option<u32>> = file.calls.iter().map(|call| call.arg_count).collect();
    assert_eq!(counts, vec![Some(3), Some(0), Some(1), Some(2), Some(3)]);
}

#[test]
fn unknown_elements_are_typed_by_their_collection() {
    let file = parse(
        "func h(items: Thing) {
  for item in items.all { item.go() }
  items.all.forEach { $0.go() }
  items.all.map { one in one.go() }
}
",
    );
    let elems: Vec<(&str, &str)> = file
        .bindings
        .iter()
        .filter_map(|binding| {
            if let BindingSource::CollectionElem { collection } = &binding.source {
                Some((binding.name.as_str(), collection.as_str()))
            } else {
                None
            }
        })
        .collect();
    assert_eq!(
        elems,
        vec![
            ("item", "items.all"),
            ("$0", "items.all"),
            ("one", "items.all")
        ]
    );
}

#[test]
fn nested_types_display_with_dots() {
    let file = parse(
        "struct Outer {
  struct Inner {}
  typealias Id = Int
}
",
    );
    let names: Vec<(&str, Option<&str>)> = file
        .types
        .iter()
        .map(|decl| (decl.name.as_str(), decl.display_name.as_deref()))
        .collect();
    assert_eq!(
        names,
        vec![
            ("Outer", None),
            ("Outer~Inner", Some("Outer.Inner")),
            ("Outer~Id", Some("Outer.Id")),
        ]
    );
}

#[test]
fn nested_type_constructors_keep_their_path() {
    let file = parse("struct B {\n  func f() { M.A(name: \"a\"); T() }\n}\n");
    assert_eq!(
        calls(&file),
        vec![(Some("M~A"), "init"), (Some("T"), "init")]
    );
}

#[test]
fn method_generic_parameters_stand_for_their_constraint() {
    let file = parse(
        "struct Flag {\n  init<Element>(x: Int) where Element: EnumerableFlag {\n    _ = Element.name(for: x)\n  }\n  func g<T>() { _ = T.make() }\n}\n",
    );
    assert_eq!(
        calls(&file),
        vec![
            (Some("EnumerableFlag"), "name"),
            (Some("<generic>"), "make")
        ]
    );
}

#[test]
fn underscored_nested_types_resolve_in_scope() {
    let file = parse(
        "struct Mutex {\n  private struct _Lock { init() {}\n static func lock() {} }\n  func with() { _Lock.lock(); _ = _Lock() }\n}\n",
    );
    assert_eq!(
        calls(&file),
        vec![(Some("Mutex~_Lock"), "lock"), (Some("Mutex~_Lock"), "init")]
    );
}

#[test]
fn nested_constructor_receivers_and_bindings_keep_their_path() {
    let file = parse(
        "import Lib\nstruct B {\n  func f() {\n    M.A(name: \"a\").w()\n    let x = M.A(name: \"b\")\n    x.w()\n    _ = Lib.T()\n  }\n}\n",
    );
    let sites = calls(&file);
    assert!(sites.contains(&(Some("M~A"), "w")), "{sites:?}");
    assert!(sites.contains(&(Some("T"), "init")), "{sites:?}");
    let x = file
        .bindings
        .iter()
        .find(|binding| binding.name == "x")
        .expect("x");
    assert_eq!(
        x.source,
        BindingSource::ExplicitType {
            type_name: "M~A".to_owned()
        }
    );
}

#[test]
fn nested_functions_capture_outer_locals() {
    let file = parse(
        "struct Spec {\n  struct Element { static func long() -> Element { Element() } }\n}\nstruct Flag {\n  func pair(name: Spec) {\n    func make(item: Spec) {\n      name.go()\n      item.go()\n      let m = Spec.Element.long()\n      m.go()\n    }\n  }\n}\n",
    );
    let sites = calls(&file);
    assert!(sites.contains(&(Some("Spec~Element"), "long")), "{sites:?}");
    assert!(sites.contains(&(Some("name"), "go")), "{sites:?}");
    assert!(sites.contains(&(Some("item"), "go")), "{sites:?}");
    assert!(
        file.calls
            .iter()
            .all(|call| call.enclosing_callable == Some(0) || call.enclosing_callable == Some(1)),
        "{:?}",
        file.calls
    );
    assert!(
        file.bindings.iter().any(|binding| binding.name == "item"),
        "{:?}",
        file.bindings
    );
}

#[test]
fn target_directories_are_test_paths() {
    use std::path::Path;

    use uhdiff_hir::language::Adapter as _;

    let adapter = crate::SwiftAdapter;
    for test in [
        "Tests/FooTests/A.swift",
        "app/ModelE2ETests/RealModel.swift",
        "app/FooUITests/Flow.swift",
        "app/Sources/FooTests.swift",
    ] {
        assert!(adapter.is_test_path(Path::new(test)), "{test}");
    }
    for source in ["app/Sources/Contests/A.swift", "Sources/Testing.swift"] {
        assert!(!adapter.is_test_path(Path::new(source)), "{source}");
    }
}

#[test]
fn local_property_wrappers_do_not_lose_the_file() {
    let file = parse(
        "struct Feature {\n  struct State {}\n  func reduce(_ action: Int) {\n    switch action {\n    case 1:\n      let a = 1\n      // A comment.\n      @Shared(.locksApp) var locked\n      go(locked)\n    default: break\n    }\n  }\n  func go(_ flag: Bool) {}\n}\n",
    );
    let names: Vec<&str> = file.types.iter().map(|decl| decl.name.as_str()).collect();
    assert_eq!(names, ["Feature", "Feature~State"]);
    assert_eq!(calls(&file), [(None, "go")]);
}

#[test]
fn implicit_members_are_read_on_the_contextual_type_only() {
    let file = parse(
        "struct S {\n  static var a: S { S() }\n  static var all: [S] { [.a, .b] }\n  static var one: Other { .a }\n  func f(v: Bool) { var x: V = v ? .a : .b; _ = self == .a }\n}\n",
    );
    let sites: Vec<(Option<&str>, &str)> = calls(&file)
        .into_iter()
        .filter(|site| site.1 != "init")
        .collect();
    assert_eq!(
        sites,
        vec![
            (Some("S"), "a"),
            (Some("S"), "b"),
            (Some("Other"), "a"),
            (Some("V"), "a"),
            (Some("V"), "b"),
            (Some("S"), "a"),
        ]
    );
}

#[test]
fn unsafe_conditions_do_not_lose_the_file() {
    let file = parse(
        "extension N {\n  func f() -> Int? {\n    if unsafe hash != self.h { return nil }\n    let unsafe = 1\n    return unsafe g(unsafe)\n  }\n  func g(_ x: Int) -> Int? { x }\n}\n",
    );
    let owners: Vec<(Option<&str>, &str)> = file
        .callables
        .iter()
        .map(|callable| (callable.owner_type.as_deref(), callable.name.as_str()))
        .collect();
    assert_eq!(owners, vec![(Some("N"), "f"), (Some("N"), "g")]);
    let non_prop_calls: Vec<(Option<&str>, &str)> = file
        .calls
        .iter()
        .filter(|site| !site.is_property_access)
        .map(|site| (site.qualifier.as_deref(), site.callee.as_str()))
        .collect();
    assert_eq!(non_prop_calls, vec![(None, "g")]);
}

#[test]
fn else_if_branches_are_walked() {
    let file = parse(
        "func f(x: Int) {\n  if x > 0 { a() } else if let y = g() { b(y) } else if x < 2 { c() } else { d() }\n}\n",
    );
    assert_eq!(
        calls(&file),
        vec![
            (None, "a"),
            (None, "g"),
            (None, "b"),
            (None, "c"),
            (None, "d")
        ]
    );
}

/// Returns the `(name, type)` pairs of the fields of the type keyed `key`.
fn fields_of<'file>(file: &'file hir::File, key: &str) -> Vec<(Option<&'file str>, &'file str)> {
    file.types
        .iter()
        .find(|ty| ty.name == key)
        .expect("type")
        .fields
        .iter()
        .map(|field| (field.name.as_deref(), field.type_name.as_str()))
        .collect()
}

#[test]
fn alias_targets_reference_generic_arguments_and_function_types() {
    let file = parse(
        "typealias Handler<S> = @Sendable (Stream<S, Failure>, Lib.Request) throws(Oops) -> Reply\ntypealias Iter = IndexingIterator<BitArray>\n",
    );
    assert_eq!(
        fields_of(&file, "Handler"),
        vec![
            (Some("<alias>"), "Stream"),
            (Some("<alias>"), "Failure"),
            (Some("<alias>"), "Lib~Request"),
            (Some("<alias>"), "Oops"),
            (Some("<alias>"), "Reply"),
        ]
    );
    assert_eq!(
        fields_of(&file, "Iter"),
        vec![(Some("<alias>"), "BitArray")]
    );
}

#[test]
fn generic_bounds_associated_types_and_inherited_arguments() {
    let file = parse(
        "struct Rope<E: RopeElement, B>: Box<Item> where B: Bar & Baz {\n  var f: (Event) -> E\n}\nprotocol P {\n  associatedtype S: Summary = Plain<S>\n  var s: S { get }\n}\n",
    );
    assert_eq!(
        fields_of(&file, "Rope"),
        vec![
            (None, "Box<Item>"),
            (Some("<bound>"), "RopeElement"),
            (Some("<inherits>"), "Item"),
            (Some("<bound>"), "Bar"),
            (Some("<bound>"), "Baz"),
            (Some("f"), "func(Event)"),
            (Some("f"), "Event"),
            (Some("init"), "func()"),
            (Some("f"), "Rope~Event"),
            (Some("f"), "Box~Event"),
        ]
    );
    assert_eq!(
        fields_of(&file, "P"),
        vec![
            (Some("<associatedtype>"), "Summary"),
            (Some("<associatedtype>"), "Plain"),
            (Some("s"), "Summary"),
            (Some("<associatedtype>"), "P~Summary"),
            (Some("<associatedtype>"), "P~Plain"),
            (Some("s"), "P~Summary"),
        ]
    );
}

#[test]
fn protocol_requirements_are_bodyless_and_value_members_final() {
    let file = parse(
        "protocol P {\n  func run(at x: Int) -> Out\n  var size: Int { get }\n}\n\
         struct S { func a() {} }\n\
         class C {\n  func b() {}\n  final func c() {}\n}\n\
         final class F { func d() {} }\n\
         extension C {\n  func e() {}\n  @objc func g() {}\n}\n",
    );
    let flags: Vec<(&str, bool, bool)> = file
        .callables
        .iter()
        .map(|cal| (cal.name.as_str(), cal.has_body, cal.is_final))
        .collect();
    assert_eq!(
        flags,
        vec![
            ("run", false, false),
            ("size", false, false),
            ("a", true, true),
            ("b", true, false),
            ("c", true, true),
            ("d", true, true),
            ("e", true, true),
            ("g", true, false),
        ]
    );
    let run = file.callables.first().expect("requirement");
    assert_eq!(run.return_types, vec!["Out".to_owned()]);
    assert_eq!(
        run.param_labels,
        Some(vec![Some("at".to_owned()), Some("<sync>".to_owned())])
    );
}

#[test]
fn optional_chained_closure_calls_never_emit_method_calls() {
    let file = parse(
        "class Monitor {\n  var requestDidCancel: ((Int) -> Void)?\n  func requestDidCancel(_ req: Int) {\n    requestDidCancel?(req)\n    self.requestDidCancel?(req)\n    helper()\n  }\n  func helper() {}\n}\n",
    );
    assert_eq!(calls(&file), vec![(None, "helper")]);
}

#[test]
fn tuple_destructuring_binds_locals_and_walks_initializer() {
    let file = parse(
        "struct Parsed {\n  var value: String { \"\" }\n  func parse() {\n    let (baseName, value) = split()\n    use(baseName, value)\n  }\n  func split() -> (String, String) { (\"\", \"\") }\n  func use(_ left: String, _ right: String) {}\n}\n",
    );
    assert_eq!(calls(&file), vec![(None, "split"), (None, "use")]);
    let bound: Vec<&str> = file
        .bindings
        .iter()
        .map(|binding| binding.name.as_str())
        .collect();
    assert!(bound.contains(&"baseName"), "{bound:?}");
    assert!(bound.contains(&"value"), "{bound:?}");
}

#[test]
fn array_extension_preserves_element_type_for_self_iteration() {
    let file = parse(
        "extension [ServerTrustEvaluating] {\n  func evaluate() {\n    for evaluator in self {\n      evaluator.evaluate()\n    }\n  }\n}\n",
    );
    let evaluator = file
        .bindings
        .iter()
        .find(|binding| binding.name == "evaluator")
        .expect("evaluator");
    assert_eq!(
        evaluator.source,
        BindingSource::ExplicitType {
            type_name: "ServerTrustEvaluating".to_owned()
        }
    );
    assert_eq!(calls(&file), vec![(Some("evaluator"), "evaluate")]);
}

#[test]
fn stdlib_module_qualified_types_keep_module_prefix() {
    use uhdiff_hir::language::Adapter as _;

    let file = parse(
        "import Foundation\nstruct JSONEncoder { init() {} }\nfunc encode() {\n  let enc = Foundation.JSONEncoder()\n  enc.encode()\n}\n",
    );
    assert_eq!(
        calls(&file),
        vec![
            (Some("Foundation~JSONEncoder"), "init"),
            (Some("enc"), "encode"),
        ]
    );
    let enc = file
        .bindings
        .iter()
        .find(|binding| binding.name == "enc")
        .expect("enc");
    assert_eq!(
        enc.source,
        BindingSource::ExplicitType {
            type_name: "Foundation~JSONEncoder".to_owned()
        }
    );
    let adapter = crate::SwiftAdapter;
    assert!(adapter.is_stdlib_qualifier("Foundation~JSONEncoder"));
    assert!(!adapter.is_stdlib_qualifier("Outer~JSONEncoder"));
}

#[test]
fn subscript_receiver_chains_preserve_index_expression() {
    let file = parse(
        "extension BigString {\n  func push(_ item: Int, at last: Int) {\n    self._rope[last].append(item)\n    let chunk = self._rope[last]\n    chunk.finish()\n  }\n}\n",
    );
    let non_prop_calls: Vec<(Option<&str>, &str)> = file
        .calls
        .iter()
        .filter(|site| !site.is_property_access)
        .map(|site| (site.qualifier.as_deref(), site.callee.as_str()))
        .collect();
    assert_eq!(
        non_prop_calls,
        vec![
            (Some("self._rope"), "subscript"),
            (Some("self._rope[0]"), "append"),
            (Some("self._rope"), "subscript"),
            (Some("chunk"), "finish"),
        ]
    );
    let chunk = file
        .bindings
        .iter()
        .find(|binding| binding.name == "chunk")
        .expect("chunk");
    assert_eq!(
        chunk.source,
        BindingSource::FieldAccess {
            expr: "self._rope[0]".to_owned()
        }
    );
}

#[test]
fn qualified_callback_and_compound_function_references() {
    let file = parse(
        "struct Item {\n  init(_ raw: String) {}\n  static func parse(_ raw: String) -> Item { Item(raw) }\n  func handle(_ raw: String) {}\n  func run(_ values: [String]) {\n    _ = values.map(Item.init)\n    _ = values.map(Item.parse)\n    _ = values.map(self.handle)\n    _ = values.map(handle)\n    _ = values.map(URL.init(fileURLWithPath:))\n  }\n}\n",
    );
    let sites = calls(&file);
    assert!(sites.contains(&(Some("Item"), "init")), "{sites:?}");
    assert!(sites.contains(&(Some("Item"), "parse")), "{sites:?}");
    assert!(sites.contains(&(Some("self"), "handle")), "{sites:?}");
    assert!(sites.contains(&(Some("URL"), "init")), "{sites:?}");
    let url_init = file
        .calls
        .iter()
        .find(|call| call.qualifier.as_deref() == Some("URL") && call.callee == "init")
        .expect("URL.init");
    assert_eq!(
        url_init.arg_labels,
        Some(vec![
            Some("fileURLWithPath".to_owned()),
            Some("<sync>".to_owned()),
        ])
    );
    assert_eq!(url_init.arg_count, Some(1));
    assert!(!url_init.is_property_access);
}

#[test]
fn unnamed_wildcard_parameter_has_unlabelled_param_label() {
    let file = parse(
        "protocol P {\n  func handle(_: Int, with _: String)\n}\nstruct S: P {\n  func handle(_: Int, with _: String) {}\n}\n",
    );
    let labels: Vec<(&str, Option<Vec<Option<&str>>>)> = file
        .callables
        .iter()
        .map(|callable| {
            (
                callable.name.as_str(),
                callable
                    .param_labels
                    .as_ref()
                    .map(|items| items.iter().map(Option::as_deref).collect()),
            )
        })
        .collect();
    assert_eq!(
        labels,
        vec![
            ("handle", Some(vec![None, Some("with"), Some("<sync>")])),
            ("handle", Some(vec![None, Some("with"), Some("<sync>")])),
        ]
    );
}

#[test]
fn self_stored_property_passed_as_arg_does_not_emit_same_named_method_ref() {
    let file = parse(
        "struct ErrorMessageGenerator {\n  var arguments: ArgumentSet\n  init(arguments: ArgumentSet) { self.arguments = arguments }\n  func makeErrorMessage() {\n    _ = ErrorMessageGenerator(arguments: self.arguments)\n  }\n}\nextension ErrorMessageGenerator {\n  func arguments(for key: Int) -> [Int] { [] }\n}\n",
    );
    assert_eq!(calls(&file), vec![(Some("ErrorMessageGenerator"), "init")]);
}

#[test]
fn stdlib_collection_trailing_closure_infers_canonical_label() {
    let file = parse(
        "func run(items: ArgumentSet) {\n  _ = items.first { $0.ok }\n  items.removeAll { $0.dead }\n  _ = items.drop { $0.skip }\n  _ = items.sorted { $0 < $1 }\n  items.custom { $0.ok }\n}\n",
    );
    #[expect(clippy::type_complexity, reason = "compact test assertion tuple")]
    let shapes: Vec<(&str, Option<Vec<Option<&str>>>, Option<u32>)> = file
        .calls
        .iter()
        .filter(|call| !call.is_property_access)
        .map(|call| {
            (
                call.callee.as_str(),
                call.arg_labels
                    .as_ref()
                    .map(|labels| labels.iter().map(Option::as_deref).collect()),
                call.arg_count,
            )
        })
        .collect();
    assert_eq!(
        shapes,
        vec![
            ("first", Some(vec![Some("where"), Some("<sync>")]), Some(1)),
            (
                "removeAll",
                Some(vec![Some("where"), Some("<sync>")]),
                Some(1)
            ),
            ("drop", Some(vec![Some("while"), Some("<sync>")]), Some(1)),
            ("sorted", Some(vec![Some("by"), Some("<sync>")]), Some(1)),
            ("custom", Some(vec![]), Some(1)),
        ]
    );
}

#[test]
fn nil_coalescing_and_ternary_propagate_types_and_contextual_members() {
    let file = parse(
        "struct Config {\n  static var `default`: Config { Config() }\n  func run() {}\n}\nfunc pick(opt: Config?, flag: Bool) -> Config {\n  let first = maybeConfig() ?? Config()\n  let second = flag ? unknown() : Config()\n  let third = (Config())\n  first.run()\n  second.run()\n  third.run()\n  return opt ?? .default\n}\n",
    );
    let binding = |name: &str| {
        file.bindings
            .iter()
            .find(|bind| bind.name == name)
            .map(|bind| bind.source.clone())
            .expect("binding")
    };
    let expected_cfg = BindingSource::ExplicitType {
        type_name: "Config".to_owned(),
    };
    assert_eq!(binding("first"), expected_cfg);
    assert_eq!(binding("second"), expected_cfg);
    assert_eq!(binding("third"), expected_cfg);
    assert!(
        calls(&file).contains(&(Some("Config"), "default")),
        "{:?}",
        calls(&file)
    );
}

#[test]
fn negated_and_additive_calls_are_lowered() {
    let file = parse(
        "struct SetLike {\n  func contains(_ val: Int) -> Bool { true }\n  func check(_ other: SetLike, _ val: Int) -> Bool {\n    if !other.contains(val) { return false }\n    if !helper() { return false }\n    let total = 1 + other.countItems()\n    return total > 0\n  }\n  func helper() -> Bool { true }\n  func countItems() -> Int { 0 }\n}\n",
    );
    let sites = calls(&file);
    assert!(sites.contains(&(Some("other"), "contains")), "{sites:?}");
    assert!(sites.contains(&(None, "helper")), "{sites:?}");
    assert!(sites.contains(&(Some("other"), "countItems")), "{sites:?}");
}

#[test]
fn reduce_and_comparator_bind_collection_element_at_expected_positions() {
    let file = parse(
        "func run(_ providers: [Provider]) {\n  _ = providers.reduce(into: 0) { acc, provider in _ = provider.get() }\n  _ = providers.sorted { $0.rank() < $1.rank() }\n}\n",
    );
    let provider_binding = file
        .bindings
        .iter()
        .find(|bind| bind.name == "provider")
        .expect("provider");
    assert_eq!(
        provider_binding.source,
        BindingSource::ExplicitType {
            type_name: "Provider".to_owned()
        }
    );
    let second = file
        .bindings
        .iter()
        .find(|bind| bind.name == "$1")
        .expect("$1");
    assert_eq!(
        second.source,
        BindingSource::ExplicitType {
            type_name: "Provider".to_owned()
        }
    );
}

#[test]
fn workspace_closure_params_emit_lambda_param_and_extract_function_types() {
    use uhdiff_hir::language::{Adapter as _, LambdaTarget};

    let file = parse(
        "final class Composite {\n  func performEvent(_ event: (EventMonitor) -> Void) {}\n  func notify() {\n    performEvent { $0.request() }\n  }\n}\n",
    );
    let perform = file
        .callables
        .iter()
        .find(|callable| callable.name == "performEvent")
        .expect("performEvent");
    assert_eq!(
        perform.params.first().map(|param| param.type_name.as_str()),
        Some("func(EventMonitor)")
    );
    let perform_call = file
        .calls
        .iter()
        .find(|call| call.callee == "performEvent")
        .expect("performEvent call");
    assert_eq!(perform_call.qualifier.as_deref(), Some("self"));
    let dollar_zero = file
        .bindings
        .iter()
        .find(|bind| bind.name == "$0")
        .expect("$0");
    assert_eq!(
        dollar_zero.source,
        BindingSource::LambdaParam {
            call: None,
            arg_index: 0,
            param_index: 0,
            declared: Some("func(EventMonitor)".to_owned()),
        }
    );
    let adapter = crate::SwiftAdapter;
    assert_eq!(
        adapter
            .library_lambda_param(
                LambdaTarget::Functional {
                    type_text: "func(inout EventMonitor, Int)"
                },
                0
            )
            .as_deref(),
        Some("EventMonitor")
    );
    assert_eq!(
        adapter
            .library_lambda_param(
                LambdaTarget::Functional {
                    type_text: "func(inout EventMonitor, Int)"
                },
                1
            )
            .as_deref(),
        Some("Int")
    );
}

#[test]
fn extension_qualifies_undeclared_collection_index_under_owner() {
    let file = parse(
        "extension BigString {\n  func start() -> Index {\n    Index(_utf8Offset: 0)\n  }\n}\n",
    );
    assert_eq!(calls(&file), vec![(Some("BigString~Index"), "init")]);
    let start = file.callables.first().expect("start");
    assert_eq!(start.return_types, vec!["BigString~Index".to_owned()]);
}

#[test]
fn same_file_call_args_and_dict_literals_propagate_contextual_types() {
    let file = parse(
        "struct Wrapper {\n  var parsed: Parsed\n  init(value: Int) {\n    self.init(parsed: .init(value))\n  }\n  func map() -> [String: Parsed] {\n    [\"k\": .init(1)]\n  }\n}\n",
    );
    let parsed_inits = calls(&file)
        .into_iter()
        .filter(|site| *site == (Some("Parsed"), "init"))
        .count();
    assert_eq!(parsed_inits, 2, "{:?}", calls(&file));
}

#[test]
fn swift6_unsafe_expression_prefix_unwraps_calls_receivers_and_bindings() {
    let file = parse(
        "struct Handle {\n  var _words: Words\n  mutating func _update(_ body: (inout Handle) -> Void) {}\n  mutating func copy(_ val: Int) {}\n  mutating func swapAt(_ idx: Int) {}\n  mutating func run() {\n    unsafe _update { unsafe $0.copy(1) }\n    let targetPtr = unsafe _words._ptr(at: 0)\n    unsafe swapAt(0)\n    _ = targetPtr.pointee\n  }\n}\n",
    );
    let sites = calls(&file);
    assert!(sites.contains(&(Some("self"), "_update")), "{sites:?}");
    assert!(sites.contains(&(Some("$0"), "copy")), "{sites:?}");
    assert!(sites.contains(&(Some("self._words"), "_ptr")), "{sites:?}");
    assert!(sites.contains(&(None, "swapAt")), "{sites:?}");
    let ptr = file
        .bindings
        .iter()
        .find(|bind| bind.name == "targetPtr")
        .expect("targetPtr");
    assert_eq!(
        ptr.source,
        BindingSource::CallReturn {
            expr: "self._words._ptr()".to_owned(),
            return_index: 0,
        }
    );
}

#[test]
fn overloaded_init_disambiguates_contextual_arg_and_cross_file_prop_assignment() {
    let file = parse(
        "struct ArgDef {\n  struct Help { init(text: String) {} }\n  init(kind: Int, help: Help) {}\n  init(container: Int, kind: Int, help: ArgHelp?) {\n    self.init(kind: kind, help: .init(text: \"hi\"))\n  }\n}\nextension Deque {\n  init(cap: Int) {\n    self._storage = .init(minimumCapacity: cap)\n  }\n}\n",
    );
    let sites = calls(&file);
    assert!(sites.contains(&(Some("ArgDef~Help"), "init")), "{sites:?}");
    assert!(
        sites.contains(&(Some("self._storage"), "init")),
        "{sites:?}"
    );
}

#[test]
fn binary_operator_overloads_emit_for_non_primitives_and_custom_infix() {
    let file = parse(
        "struct Instant {\n  static func -(lhs: Instant, rhs: Instant) -> Double { 0 }\n}\nstruct Chunk {\n  func check(index: Index, count: Int) -> Bool {\n    let rounded = round(index)\n    let start = Instant()\n    let end = Instant()\n    _ = end - start\n    _ = count + 1\n    _ = DefaultProc.default |> self\n    return rounded == index\n  }\n}\n",
    );
    let sites = calls(&file);
    assert!(sites.contains(&(Some("end"), "-")), "{sites:?}");
    assert!(sites.contains(&(Some("rounded"), "==")), "{sites:?}");
    assert!(sites.contains(&(None, "|>")), "{sites:?}");
    assert!(!sites.iter().any(|(_, callee)| *callee == "+"), "{sites:?}");
}

#[test]
fn trailing_closure_chains_resolve_enum_cases_and_fn_alias_returns() {
    let file = parse(
        "enum CallbackQueue {\n  case mainAsync\n  func execute(_ block: () -> Void) {}\n}\nstruct Publisher {\n  typealias Handler = ((Int) -> Void) -> DataRequest\n  let responseHandler: Handler\n  func start() {\n    CallbackQueue.mainAsync.execute {}\n    responseHandler { _ in }.resume()\n  }\n}\n",
    );
    let sites = calls(&file);
    assert!(
        sites.contains(&(Some("CallbackQueue.mainAsync"), "execute")),
        "{sites:?}"
    );
    assert!(
        sites.contains(&(Some("DataRequest"), "resume")),
        "{sites:?}"
    );
}

#[test]
fn single_arg_constructor_infers_generic_wrapper_type() {
    let file = parse(
        "final class Request {\n  struct MutableState {}\n  let mutableState = Protected(MutableState())\n}\n",
    );
    let req = file
        .types
        .iter()
        .find(|ty| ty.name == "Request")
        .expect("Request");
    assert!(
        req.fields.iter().any(|field| {
            field.name.as_deref() == Some("mutableState")
                && field.type_name == "Protected<Request~MutableState>"
        }),
        "{:?}",
        req.fields
    );
}

#[test]
fn stdlib_and_sdk_extensions_synthesize_type_decls_and_cross_file_trait_impls() {
    let file = parse(
        "public typealias CrossImage = NSImage\nextension CrossImage: ImageCompatible {}\nextension SecTrust: Extended {}\nextension URLRequest { var headers: HTTPHeaders { HTTPHeaders() } }\nextension WorkspaceType: SomeProto {}\n",
    );
    let has_type_with_base = |name: &str, base: &str| {
        file.types.iter().any(|decl| {
            decl.name == name
                && decl.kind != TypeKind::Alias
                && decl
                    .fields
                    .iter()
                    .any(|field| field.name.is_none() && field.type_name == base)
        })
    };
    assert!(has_type_with_base("NSImage", "ImageCompatible"));
    assert!(has_type_with_base("NSImage", "Swift~NSImage"));
    assert!(has_type_with_base("SecTrust", "Extended"));
    assert!(has_type_with_base("URLRequest", "Swift~URLRequest"));
    assert!(
        file.trait_impls
            .iter()
            .any(|imp| { imp.owner == "WorkspaceType" && imp.supertype == "SomeProto" })
    );
}

#[test]
fn computed_properties_carry_property_param_label_distinct_from_methods() {
    let file = parse(
        "protocol DataProvider {\n  func data() async throws -> Data\n  var contentURL: URL? { get }\n}\nstruct LocalProvider: DataProvider {\n  var data: Data { Data() }\n  var contentURL: URL? { nil }\n}\n",
    );
    let proto_fn = file
        .callables
        .iter()
        .find(|callable| {
            callable.owner_type.as_deref() == Some("DataProvider") && callable.name == "data"
        })
        .expect("proto data()");
    let prop_data = file
        .callables
        .iter()
        .find(|callable| {
            callable.owner_type.as_deref() == Some("LocalProvider") && callable.name == "data"
        })
        .expect("var data");
    let proto_prop = file
        .callables
        .iter()
        .find(|callable| {
            callable.owner_type.as_deref() == Some("DataProvider") && callable.name == "contentURL"
        })
        .expect("proto contentURL");
    let impl_prop = file
        .callables
        .iter()
        .find(|callable| {
            callable.owner_type.as_deref() == Some("LocalProvider") && callable.name == "contentURL"
        })
        .expect("impl contentURL");
    assert_eq!(proto_fn.param_labels, None);
    assert_eq!(
        prop_data.param_labels,
        Some(vec![Some("<property>".to_owned())])
    );
    assert_ne!(proto_fn.param_labels, prop_data.param_labels);
    assert_eq!(proto_prop.param_labels, impl_prop.param_labels);
}

#[test]
fn catch_block_binds_implicit_error_to_error_type() {
    let file = parse(
        "func run() {\n  do {\n    try work()\n  } catch {\n    _ = error.asAFError()\n  }\n}\n",
    );
    let err_binding = file
        .bindings
        .iter()
        .find(|bind| bind.name == "error")
        .expect("implicit error binding");
    assert_eq!(
        err_binding.source,
        BindingSource::ExplicitType {
            type_name: "Error".to_owned(),
        }
    );
    assert!(
        calls(&file).contains(&(Some("error"), "asAFError")),
        "{:?}",
        calls(&file)
    );
}

#[test]
fn self_init_delegates_to_owner_constructor() {
    let file = parse(
        "struct Argument {\n  init(raw: Int) {}\n  init(from value: Int) {\n    self.init(raw: value)\n  }\n}\n",
    );
    let sites = calls(&file);
    assert!(sites.contains(&(Some("Argument"), "init")), "{sites:?}");
    assert!(!sites.contains(&(Some("self"), "init")), "{sites:?}");
}

#[test]
fn stored_static_implicit_member_skips_property_call() {
    let file = parse(
        "protocol Handler {}\nstruct Cacher: Handler {\n  static let cache = Cacher()\n  static var computed: Cacher { Cacher() }\n}\nextension Handler where Self == Cacher {\n  static var cache: Cacher { .cache }\n  static var computed: Cacher { .computed }\n}\n",
    );
    let sites = calls(&file);
    assert!(!sites.contains(&(Some("Cacher"), "cache")), "{sites:?}");
    assert!(sites.contains(&(Some("Cacher"), "computed")), "{sites:?}");
}

#[test]
fn notification_sdk_singletons_and_string_protocol_synthesize() {
    let file = parse(
        "extension Notification {\n  init(name: String, tag: Int) {}\n}\nextension NotificationCenter {\n  func postCustom() {\n    _ = Notification(name: \"a\", tag: 1)\n  }\n}\nextension StringProtocol {\n  func wrapped(to cols: Int) -> String { \"\" }\n}\nfunc demo() {\n  NotificationCenter.default.postCustom()\n  _ = \"hello\".wrapped(to: 70)\n}\n",
    );
    let has_type = |name: &str| {
        file.types
            .iter()
            .any(|decl| decl.name == name && decl.kind != TypeKind::Alias)
    };
    assert!(!has_type("Notification"));
    assert!(!has_type("NotificationCenter"));
    assert!(has_type("StringProtocol"));
    assert!(has_type("String"));
    let string_decl = file
        .types
        .iter()
        .find(|decl| decl.name == "String" && decl.kind != TypeKind::Alias)
        .expect("String");
    assert!(
        string_decl
            .fields
            .iter()
            .any(|field| field.name.is_none() && field.type_name == "StringProtocol"),
        "{:?}",
        string_decl.fields
    );
    let sites = calls(&file);
    assert!(
        sites.contains(&(Some("NotificationCenter"), "postCustom")),
        "{sites:?}"
    );
    assert!(sites.contains(&(Some("String"), "wrapped")), "{sites:?}");
}

#[test]
fn subscript_preserves_return_type_and_cross_file_self_calls_render_self() {
    let file = parse(
        "class SafeArray<Element> {\n  subscript(index: Int) -> Element? { nil }\n}\nextension BigString {\n  mutating func appendChunk() {\n    let ingester = _ingester(at: 0)\n    _ = ingester.next()\n  }\n}\n",
    );
    let sub = file
        .callables
        .iter()
        .find(|callable| callable.name == "subscript")
        .expect("subscript");
    assert_eq!(sub.return_types, vec!["Element".to_owned()]);
    let ingester = file
        .bindings
        .iter()
        .find(|bind| bind.name == "ingester")
        .expect("ingester");
    assert_eq!(
        ingester.source,
        BindingSource::CallReturn {
            expr: "self._ingester()".to_owned(),
            return_index: 0,
        }
    );
}

#[test]
fn generic_nested_type_constructor_emits_init_and_types_binding() {
    let file = parse(
        "func openCache(config: Config) {\n  let storage = try DiskStorage.Backend<Data>(config: config)\n  storage.sync()\n}\n",
    );
    let sites = calls(&file);
    assert!(
        sites.contains(&(Some("DiskStorage~Backend"), "init")),
        "{sites:?}"
    );
    assert!(sites.contains(&(Some("storage"), "sync")), "{sites:?}");
    let storage = file
        .bindings
        .iter()
        .find(|bind| bind.name == "storage")
        .expect("storage");
    assert_eq!(
        storage.source,
        BindingSource::ExplicitType {
            type_name: "DiskStorage~Backend<Data>".to_owned(),
        }
    );
}

#[test]
fn retroactive_conformance_recovers_conditional_typealiases() {
    let file = parse(
        "#if os(macOS)\nimport AppKit\npublic typealias CrossPlatformImage = NSImage\nextension CrossPlatformImage: @retroactive @unchecked Sendable {}\n#else\nimport UIKit\npublic typealias CrossPlatformImage = UIImage\n#endif\npublic protocol ImageCompatible {}\nextension CrossPlatformImage: ImageCompatible {}\n",
    );
    let alias_targets: Vec<&str> = file
        .types
        .iter()
        .filter(|decl| decl.name == "CrossPlatformImage" && decl.kind == TypeKind::Alias)
        .filter_map(|decl| decl.alias_target.as_deref())
        .collect();
    assert!(alias_targets.contains(&"NSImage"), "{alias_targets:?}");
    assert!(alias_targets.contains(&"UIImage"), "{alias_targets:?}");
    for target in ["NSImage", "UIImage"] {
        let decl = file
            .types
            .iter()
            .find(|item| item.name == target && item.kind != TypeKind::Alias)
            .expect("synthesized image type");
        assert!(
            decl.fields
                .iter()
                .any(|field| field.name.is_none() && field.type_name == "ImageCompatible"),
            "{target}: {:?}",
            decl.fields
        );
    }
}

#[test]
fn package_visibility_maps_to_public() {
    let file = parse("package func _addressString() -> String { \"\" }\n");
    let func = file
        .callables
        .iter()
        .find(|callable| callable.name == "_addressString")
        .expect("_addressString");
    assert_eq!(func.visibility, hir::Visibility::Public);
}

#[test]
fn multiline_chained_calls_land_on_continuation_lines() {
    let src = "func run(items: [Item]) {\n  _ = items.compactMap({ $0.author })\n    .uniqued(by: { $0.login })\n    .sorted(by: { $0.login < $1.login })\n}\n";
    let file = parse(src);
    let call_line = |callee: &str| {
        file.calls
            .iter()
            .find(|site| site.callee == callee)
            .map(|site| site.span.start_line)
    };
    assert_eq!(call_line("compactMap"), Some(2));
    assert_eq!(call_line("uniqued"), Some(3));
    assert_eq!(call_line("sorted"), Some(4));
}

#[test]
fn collection_remove_first_and_result_error_type_bindings() {
    use uhdiff_hir::language::Adapter as _;
    let src = "func adapt(adapters: [any RequestAdapter]) {\n  var pending = adapters\n  let first = pending.removeFirst()\n  first.run()\n}\nfunc validate(result: ValidationResult) {\n  if case let .failure(error) = result {\n    _ = error.asAFError()\n  }\n  _ = Result { try work() }.mapError { err in\n    err.asAFError()\n  }\n}\n";
    let file = parse(src);
    let first_bind = file
        .bindings
        .iter()
        .find(|bind| bind.name == "first")
        .expect("first binding");
    assert_eq!(
        first_bind.source,
        BindingSource::ExplicitType {
            type_name: "RequestAdapter".to_owned(),
        }
    );
    let err_bind = file
        .bindings
        .iter()
        .find(|bind| bind.name == "error")
        .expect("failure case error binding");
    assert_eq!(
        err_bind.source,
        BindingSource::ExplicitType {
            type_name: "Error".to_owned(),
        }
    );
    let map_err_bind = file
        .bindings
        .iter()
        .find(|bind| bind.name == "err")
        .expect("mapError closure param");
    assert_eq!(
        map_err_bind.source,
        BindingSource::ExplicitType {
            type_name: "Error".to_owned(),
        }
    );
    let adapter = crate::SwiftAdapter;
    assert_eq!(
        adapter.library_lambda_param(
            uhdiff_hir::language::LambdaTarget::LibraryCall {
                receiver_type: "Result<Int, AFError>",
                steps: &[],
                method: "mapError",
                arg_count: 1,
                arg_index: 0,
            },
            0
        ),
        Some("AFError".to_owned())
    );
}

#[test]
fn function_typealias_and_enum_case_closures_type_params() {
    let src = "struct ArgumentDefinition {\n  enum Update {\n    typealias Unary = (InputOrigin, String, inout ParsedValues) throws -> Void\n    case unary(Unary)\n  }\n  typealias Initial = (InputOrigin, inout ParsedValues) throws -> Void\n  init(update: Update, initial: @escaping Initial) {}\n  init(flag: Bool) {\n    self.init(\n      update: .unary({ (origin, val, parsedValues) in\n        parsedValues.set(val)\n      }),\n      initial: { origin, values in\n        values.set(flag)\n      })\n  }\n}\n";
    let file = parse(src);
    let init_fn = file
        .callables
        .iter()
        .find(|callable| callable.name == "init" && callable.params.len() == 2)
        .expect("two-arg init");
    assert_eq!(
        init_fn.params.get(1).map(|param| param.type_name.as_str()),
        Some("func(InputOrigin, ParsedValues)")
    );
    let parsed_bind = file
        .bindings
        .iter()
        .find(|bind| bind.name == "parsedValues")
        .expect("parsedValues binding");
    assert_eq!(
        parsed_bind.source,
        BindingSource::LambdaParam {
            call: None,
            arg_index: 0,
            param_index: 2,
            declared: Some("func(InputOrigin, String, ParsedValues)".to_owned()),
        }
    );
}

#[test]
fn async_methods_and_memberwise_init_disambiguation() {
    let src = "protocol ParsableCommand {\n  mutating func run() throws\n}\nprotocol AsyncParsableCommand: ParsableCommand {\n  mutating func run() async throws\n}\nstruct UsageGenerator {\n  var toolName: String\n  var definition: ArgumentSet\n}\nextension UsageGenerator {\n  init(definition: ArgumentSet) {\n    self.init(toolName: \"tool\", definition: definition)\n  }\n  init(toolName: String, definition: [ArgumentSet]) {\n    self.init(toolName: toolName, definition: ArgumentSet(sets: definition))\n  }\n  static func fromList(sets: [ArgumentSet]) -> UsageGenerator {\n    UsageGenerator(toolName: \"tool\", definition: sets)\n  }\n}\n";
    let file = parse(src);
    let sync_run = file
        .callables
        .iter()
        .find(|callable| {
            callable.owner_type.as_deref() == Some("ParsableCommand") && callable.name == "run"
        })
        .expect("sync run");
    let async_run = file
        .callables
        .iter()
        .find(|callable| {
            callable.owner_type.as_deref() == Some("AsyncParsableCommand") && callable.name == "run"
        })
        .expect("async run");
    assert_eq!(sync_run.param_labels, Some(vec![Some("<sync>".to_owned())]));
    assert_eq!(async_run.param_labels, None);
    let usage_inits: Vec<u32> = file
        .calls
        .iter()
        .filter(|site| site.qualifier.as_deref() == Some("UsageGenerator") && site.callee == "init")
        .map(|site| site.span.start_line)
        .collect();
    // Lines 13 and 16 call the synthesized memberwise init (no edge); line 19 calls the explicit [ArgumentSet] init.
    assert_eq!(usage_inits, vec![19]);
}

#[test]
fn sdk_extension_convenience_init_zero_arg_delegation_skips_self_recursion() {
    let src = "import Foundation\nextension OperationQueue {\n  convenience init(name: String? = nil, startSuspended: Bool = false) {\n    self.init()\n    self.name = name\n  }\n}\n";
    let file = parse(src);
    assert!(
        !calls(&file)
            .iter()
            .any(|(qual, callee)| *qual == Some("OperationQueue") && *callee == "init"),
        "{:?}",
        calls(&file)
    );
}

#[test]
fn async_protocol_requirement_allows_sync_and_async_impls_while_sync_rejects_async() {
    let src = "protocol AsyncModifier {\n  func modified(for request: URLRequest) async -> URLRequest?\n}\nprotocol SyncModifier: AsyncModifier {\n  func modified(for request: URLRequest) -> URLRequest?\n}\nstruct AnyMod: SyncModifier {\n  func modified(for request: URLRequest) -> URLRequest? { request }\n}\nstruct AsyncAnyMod: AsyncModifier {\n  func modified(for request: URLRequest) async -> URLRequest? { request }\n}\n";
    let file = parse(src);
    let labels_of = |owner: &str| {
        file.callables
            .iter()
            .find(|callable| {
                callable.owner_type.as_deref() == Some(owner) && callable.name == "modified"
            })
            .expect(owner)
            .param_labels
            .clone()
    };
    assert_eq!(labels_of("AsyncModifier"), None);
    assert_eq!(
        labels_of("SyncModifier"),
        Some(vec![Some("for".to_owned()), Some("<sync>".to_owned())])
    );
    assert_eq!(
        labels_of("AnyMod"),
        Some(vec![Some("for".to_owned()), Some("<sync>".to_owned())])
    );
    assert_eq!(
        labels_of("AsyncAnyMod"),
        Some(vec![Some("for".to_owned()), Some("<async>".to_owned())])
    );
}

#[test]
fn cross_file_extension_implicit_self_receivers_and_closure_methods() {
    let src = "extension BitArray {\n  mutating func toggleAll() {\n    unsafe _update { handle in\n      let w = unsafe handle._mutableWords\n      unsafe w[0].formComplement()\n    }\n    _storage.reset()\n  }\n}\n";
    let file = parse(src);
    let sites = calls(&file);
    assert!(sites.contains(&(Some("self"), "_update")), "{sites:?}");
    assert!(
        sites.contains(&(Some("self._storage"), "reset")),
        "{sites:?}"
    );
    assert!(
        sites.contains(&(Some("w[0]"), "formComplement")),
        "{sites:?}"
    );
}

#[test]
fn contextual_implicit_members_in_fn_calls_switch_coalescing_array_literals_and_static_methods() {
    let src = "struct DataStream {\n  struct Token { init(_ owner: DataStream) {} }\n  struct Event { init(token: Token) {} }\n  typealias Handler = (Event) -> Void\n  func enqueue(stream: Handler) {\n    stream(.init(token: .init(self)))\n  }\n  func run(incoming: Int) {\n    let ev: Event = switch incoming {\n    case 0: .init(token: .init(self))\n    default: .init(token: .init(self))\n    }\n    _ = ev\n  }\n}\nstruct Spec: ExpressibleByArrayLiteral {\n  struct Elem {\n    static func custom(_ s: String) -> Elem { Elem() }\n  }\n  init(arrayLiteral elements: Elem...) {}\n  static var def: Spec { [.custom(\"a\")] }\n}\nstruct Gen {\n  init(shell: Shell?) {\n    guard let s = shell ?? .autodetected() else { return }\n    _ = s\n  }\n}\nextension DispatchQueue {\n  fileprivate static func streamQueue(forRequestID id: Int) -> DispatchQueue { .main }\n}\nstruct TaskRunner {\n  func go(req: Req) {\n    req.start(on: .streamQueue(forRequestID: 1))\n  }\n}\n";
    let file = parse(src);
    let sites = calls(&file);
    assert!(
        sites.contains(&(Some("DataStream~Event"), "init")),
        "{sites:?}"
    );
    assert!(
        sites.contains(&(Some("DataStream~Token"), "init")),
        "{sites:?}"
    );
    assert!(sites.contains(&(Some("Spec"), "init")), "{sites:?}");
    assert!(sites.contains(&(Some("Spec~Elem"), "custom")), "{sites:?}");
    assert!(
        sites.contains(&(Some("Shell"), "autodetected")),
        "{sites:?}"
    );
    assert!(
        sites.contains(&(Some("DispatchQueue"), "streamQueue")),
        "{sites:?}"
    );
}

#[test]
fn operator_params_unlabelled_and_method_only_stdlib_ext_not_synthesized() {
    let src = "struct Instant {\n  let value: Double\n  static func -(lhs: Instant, rhs: Instant) -> Double { lhs.value - rhs.value }\n}\nextension DispatchQueue {\n  func after(_ delay: TimeInterval, execute closure: @escaping () -> Void) {}\n}\nextension String.Encoding {\n  init?(ianaCharsetName name: String) { nil }\n}\nfunc use(name: String) {\n  _ = String.Encoding(ianaCharsetName: name)\n}\n";
    let file = parse(src);
    let minus = file
        .callables
        .iter()
        .find(|callable| callable.name == "-")
        .expect("minus operator");
    assert_eq!(minus.param_labels, Some(vec![None, None]));
    assert!(
        !file.types.iter().any(|decl| decl.name == "DispatchQueue"),
        "method-only stdlib extension must not synthesize TypeDecl: {:?}",
        file.types
    );
    let sites = calls(&file);
    assert!(
        sites.contains(&(Some("String~Encoding"), "init")),
        "{sites:?}"
    );
}

#[test]
fn extension_where_constraints_shadowed_locals_enum_payloads_keypaths_and_string_chains() {
    let src = "enum RetryResult {\n  case doNotRetryWithError(any Error)\n}\nstruct Protected<Value> {\n  var value: Value\n  func read<U>(_ kp: KeyPath<Value, U>) -> U { fatalError() }\n}\nstruct State {\n  var activeRequests: Set<Request>\n}\nextension Protected where Value == State {\n  func check() {\n    _ = value.activeRequests.count\n  }\n}\nprotocol DataSer { func serialize() }\nprotocol DownloadSer {}\nextension DownloadSer where Self: DataSer {\n  func serializeDownload() { serialize() }\n}\nfunc work(\n  urlRequest: any URLRequestConvertible,\n  retryResult: RetryResult,\n  state: Protected<State>,\n  raw: Data\n) {\n  var urlRequest = try urlRequest.asURLRequest()\n  _ = urlRequest\n  switch retryResult {\n  case let .doNotRetryWithError(retryError):\n    _ = retryError.asAFError()\n  }\n  let requests = state.read(\\.activeRequests)\n  for req in requests { req.finish() }\n  let empty = T.self as? any EmptyResponse.Type\n  _ = empty\n  _ = String(decoding: raw, as: UTF8.self).trimmingCharacters(in: .whitespaces).indentingNewlines()\n}\n";
    let file = parse(src);
    // Enum payload field + switch case binding.
    let retry_enum = file
        .types
        .iter()
        .find(|decl| decl.name == "RetryResult")
        .expect("RetryResult");
    assert!(
        retry_enum.fields.iter().any(|field| field.name.as_deref()
            == Some("doNotRetryWithError~payload0")
            && field.type_name == "Error"),
        "{:?}",
        retry_enum.fields
    );
    let retry_err = file
        .bindings
        .iter()
        .find(|bind| bind.name == "retryError")
        .expect("retryError binding");
    assert_eq!(
        retry_err.source,
        BindingSource::FieldAccess {
            expr: "retryResult.doNotRetryWithError~payload0".to_owned(),
        }
    );
    // Shadowed local rewrites leading `urlRequest.` to its prior type `URLRequestConvertible.`.
    let shadowed = file
        .bindings
        .iter()
        .rfind(|bind| bind.name == "urlRequest")
        .expect("shadowed urlRequest");
    assert_eq!(
        shadowed.source,
        BindingSource::CallReturn {
            expr: "URLRequestConvertible.asURLRequest()".to_owned(),
            return_index: 0,
        }
    );
    // KeyPath read types `requests` as `Set<Request>` and `req` as `Request`.
    let req_bind = file
        .bindings
        .iter()
        .find(|bind| bind.name == "req")
        .expect("req binding");
    assert_eq!(
        req_bind.source,
        BindingSource::ExplicitType {
            type_name: "Request".to_owned(),
        }
    );
    // `as? any EmptyResponse.Type` extracts `EmptyResponse`.
    let empty_bind = file
        .bindings
        .iter()
        .find(|bind| bind.name == "empty")
        .expect("empty binding");
    assert_eq!(
        empty_bind.source,
        BindingSource::ExplicitType {
            type_name: "EmptyResponse".to_owned(),
        }
    );
    // `where Self: DataSer` qualifies `serialize()` and `trimmingCharacters()` keeps `String`.
    let sites = calls(&file);
    assert!(sites.contains(&(Some("DataSer"), "serialize")), "{sites:?}");
    assert!(
        sites.contains(&(Some("String"), "indentingNewlines")),
        "{sites:?}"
    );
}

#[test]
fn optional_equality_skips_underlying_type_operator() {
    let file = parse(
        "struct Source {}\n\
         struct Bucket {}\n\
         struct Context {\n\
           let source: Source?\n\
           let req: Source\n\
         }\n\
         extension Context {\n\
           static func == (lhs: Context, rhs: Context) -> Bool {\n\
             lhs.source == rhs.source && lhs.req == rhs.req\n\
           }\n\
           func check(_ cur: Bucket) -> Bool {\n\
             var end: Bucket? = nil\n\
             if end == cur { return true }\n\
             if let unwrapped = end {\n\
               return unwrapped == cur\n\
             }\n\
             return false\n\
           }\n\
         }\n",
    );
    let eq_qualifiers: Vec<Option<&str>> = file
        .calls
        .iter()
        .filter(|call| call.callee == "==")
        .map(|call| call.qualifier.as_deref())
        .collect();
    // `lhs.source == rhs.source` and `end == cur` dispatch to `Optional.==`, not `Source.==`/`Bucket.==`.
    assert!(
        !eq_qualifiers.contains(&Some("lhs.source")),
        "{eq_qualifiers:?}"
    );
    assert!(!eq_qualifiers.contains(&Some("end")), "{eq_qualifiers:?}");
    // Non-optional `lhs.req == rhs.req` and unwrapped `unwrapped == cur` still emit `==`.
    assert!(
        eq_qualifiers.contains(&Some("lhs.req")),
        "{eq_qualifiers:?}"
    );
    assert!(
        eq_qualifiers.contains(&Some("unwrapped")),
        "{eq_qualifiers:?}"
    );
}

#[test]
fn constrained_extension_props_array_keypaths_and_generic_nested_extensions() {
    let file = parse(
        "struct Protected<Value> {\n\
           var value: Value\n\
         }\n\
         extension Protected where Value == Request.MutableState {\n\
           func step(_ s: Request.State) -> Bool {\n\
             value.state.canTransitionTo(s)\n\
           }\n\
         }\n\
         func joinQuery(_ opt: String?, _ q: String) -> String {\n\
           [opt, q].compactMap(\\.self).joinedWithAmpersands()\n\
         }\n\
         extension Rope<BigString._Chunk>.Builder {\n\
           func finish() {}\n\
         }\n\
         extension String.Encoding {\n\
           init?(ianaCharsetName name: String) { return nil }\n\
         }\n\
         extension String: ExpressibleByArgument {\n\
           init?(argument: String) { self = argument }\n\
         }\n",
    );
    let sites = calls(&file);
    assert!(
        sites.contains(&(Some("Request~MutableState.state"), "canTransitionTo")),
        "{sites:?}"
    );
    assert!(
        sites.contains(&(Some("Array"), "joinedWithAmpersands")),
        "{sites:?}"
    );
    // `extension Rope<BigString._Chunk>.Builder` keeps `.Builder` after `<...>`.
    assert!(
        file.callables.iter().any(|callable| {
            callable.name == "finish" && callable.owner_type.as_deref() == Some("Rope~Builder")
        }),
        "{:?}",
        file.callables
    );
    // Nested stdlib `String.Encoding` synthesizes `String~Encoding`, while method-bearing
    // `extension String: ExpressibleByArgument` records a `TraitImpl` without colliding `TypeDecl`.
    assert!(
        file.types
            .iter()
            .any(|decl| decl.name == "String~Encoding" && decl.kind != TypeKind::Alias),
        "{:?}",
        file.types
    );
    assert!(
        !file
            .types
            .iter()
            .any(|decl| decl.name == "String" && decl.kind != TypeKind::Alias),
        "{:?}",
        file.types
    );
    assert!(
        file.trait_impls
            .iter()
            .any(|imp| imp.owner == "String" && imp.supertype == "ExpressibleByArgument"),
        "{:?}",
        file.trait_impls
    );
}

#[test]
fn string_slices_splits_and_collection_first_preserve_types() {
    let file = parse(
        "struct Help { var keys: [InputKey] }\n\
         struct Def {\n\
           var help: Help\n\
           func name() -> String {\n\
             help.keys.first?.name.convertedToSnakeCase() ?? \"v\"\n\
           }\n\
         }\n\
         extension StringProtocol {\n\
           func hanging() -> String {\n\
             let lines = self.split(separator: \"\\n\")\n\
             return lines[1].indentingEachLine()\n\
           }\n\
         }\n\
         func parseAuthor(_ argument: String) {\n\
           var slice = argument[...]\n\
           slice.next()\n\
         }\n",
    );
    let sites = calls(&file);
    assert!(
        sites.contains(&(Some("InputKey.name"), "convertedToSnakeCase")),
        "{sites:?}"
    );
    assert!(
        sites.contains(&(Some("Substring"), "indentingEachLine")),
        "{sites:?}"
    );
    let slice_bind = file
        .bindings
        .iter()
        .find(|bind| bind.name == "slice")
        .expect("slice binding");
    assert_eq!(
        slice_bind.source,
        BindingSource::ExplicitType {
            type_name: "Substring".to_owned(),
        }
    );
}

#[test]
fn stdlib_init_callback_refs_are_skipped_while_user_init_refs_remain() {
    let file = parse(
        "struct Custom { init(_ s: String) {} }\n\
         func parseAll(_ items: [Substring]) {\n\
           let strings = items.map(String.init)\n\
           let ints = strings.compactMap(Int.init)\n\
           let customs = strings.map(Custom.init)\n\
           _ = (ints, customs)\n\
         }\n",
    );
    let sites = calls(&file);
    assert!(
        !sites.contains(&(Some("String"), "init")),
        "stdlib String.init callback ref must be skipped: {sites:?}"
    );
    assert!(
        !sites.contains(&(Some("Int"), "init")),
        "stdlib Int.init callback ref must be skipped: {sites:?}"
    );
    assert!(
        sites.contains(&(Some("Custom"), "init")),
        "user Custom.init callback ref must be emitted: {sites:?}"
    );
}

#[test]
fn stdlib_protocol_extension_methods_record_implements() {
    let file = parse(
        "protocol URLConvertible { func asURL() -> String }\n\
         extension String: URLConvertible {\n\
           func asURL() -> String { self }\n\
         }\n",
    );
    let as_url = file
        .callables
        .iter()
        .find(|callable| {
            callable.owner_type.as_deref() == Some("String") && callable.name == "asURL"
        })
        .expect("String.asURL callable");
    assert_eq!(as_url.implements.as_deref(), Some("URLConvertible"));
    assert!(
        !file
            .types
            .iter()
            .any(|decl| decl.name == "String" && decl.kind != TypeKind::Alias),
        "method-only stdlib conformance must not synthesize duplicate TypeDecl"
    );
}

#[test]
fn foreach_closure_infers_single_generic_arg_on_nested_extension() {
    let file = parse(
        "struct BigString { struct _Chunk { func utf8Span() {} } }\n\
         extension Rope<BigString._Chunk>.Builder {\n\
           func _breakState() {\n\
             self.forEachElementInPrefix { chunk, _ in\n\
               chunk.utf8Span()\n\
             }\n\
           }\n\
         }\n",
    );
    let chunk_bind = file
        .bindings
        .iter()
        .find(|bind| bind.name == "chunk")
        .expect("chunk binding");
    assert_eq!(
        chunk_bind.source,
        BindingSource::ExplicitType {
            type_name: "BigString~_Chunk".to_owned(),
        }
    );
}

#[test]
fn legacy_ownership_modifiers_preserve_parameter_types() {
    let file = parse(
        "struct Chunk { func resync() {} }\n\
         struct Builder {\n\
           mutating func append(_ chunk: __owned Chunk, _ other: __shared Chunk) {\n\
             chunk.resync()\n\
             other.resync()\n\
           }\n\
         }\n",
    );
    let append = file
        .callables
        .iter()
        .find(|callable| callable.name == "append")
        .expect("append callable");
    assert_eq!(append.params.len(), 2);
    assert_eq!(append.params[0].type_name, "Chunk");
    assert_eq!(append.params[1].type_name, "Chunk");
}

#[test]
fn unsafe_buffer_subscripts_and_generic_type_path_qualifiers_resolve() {
    let file = parse(
        "struct _Word { mutating func insert(_ bit: Int) {} }\n\
         struct Bits {\n\
           var _words: UnsafeMutableBufferPointer<_Word>\n\
           func set(_ i: Int) {\n\
             _words[i].insert(1)\n\
             _HashNode<Int, Void>.Builder.empty()\n\
           }\n\
         }\n",
    );
    let sites = calls(&file);
    assert!(sites.contains(&(Some("_Word"), "insert")), "{sites:?}");
    assert!(
        sites.contains(&(Some("_HashNode~Builder"), "empty")),
        "{sites:?}"
    );
}

#[test]
fn collection_preserving_chains_flatmap_and_enclosing_static_calls() {
    let file = parse(
        "extension Math {\n\
           static func format(_ x: Int) -> String { \"\" }\n\
           struct Add {\n\
             func _AssertHelper() {}\n\
             func run(_ args: [Arg]) {\n\
               _AssertHelper()\n\
               _ = format(1)\n\
               let filtered = (args ?? []).filter { $0.ok }\n\
               _ = filtered.map { $0.render() }\n\
               _ = args.flatMap({ $0.names }).filter { $0.editDistance() }\n\
             }\n\
           }\n\
         }\n",
    );
    let sites = calls(&file);
    assert!(
        sites.contains(&(None, "_AssertHelper")),
        "underscore-uppercase method must not lower as init: {sites:?}"
    );
    assert!(
        sites.contains(&(Some("Math"), "format")),
        "enclosing outer static method must qualify with outer type: {sites:?}"
    );
    let filtered = file
        .bindings
        .iter()
        .find(|bind| bind.name == "filtered")
        .expect("filtered binding");
    assert_eq!(
        filtered.source,
        BindingSource::ExplicitType {
            type_name: "Array<Arg>".to_owned(),
        }
    );
}

#[test]
fn cross_file_contextual_implicit_member_args_and_array_literals_emit_contextual_arg() {
    use uhdiff_hir::language::Adapter as _;

    let file = parse(
        "func run(headers: HTTPHeaders) {\n\
           _ = ArgumentDefinition(kind: .name(long: \"x\"))\n\
           headers.add(.contentType(\"json\"))\n\
           send(headers: [.contentDisposition(\"form\")])\n\
         }\n",
    );
    let name_call = file
        .calls
        .iter()
        .find(|site| site.callee == "name")
        .expect("implicit .name call");
    assert_eq!(name_call.qualifier, None);
    let name_ctx = name_call.contextual_arg.expect("contextual arg on .name");
    assert_eq!(name_ctx.arg_index, 0);
    assert!(!name_ctx.unwrap_element);

    let header_call = file
        .calls
        .iter()
        .find(|site| site.callee == "contentType")
        .expect("implicit .contentType call");
    assert_eq!(header_call.qualifier, None);
    let header_ctx = header_call
        .contextual_arg
        .expect("contextual arg on .contentType");
    assert_eq!(header_ctx.arg_index, 0);
    assert!(!header_ctx.unwrap_element);

    let disposition_call = file
        .calls
        .iter()
        .find(|site| site.callee == "contentDisposition")
        .expect("implicit .contentDisposition call");
    assert_eq!(disposition_call.qualifier, None);
    let disposition_ctx = disposition_call
        .contextual_arg
        .expect("contextual arg on .contentDisposition");
    assert_eq!(disposition_ctx.arg_index, 0);
    assert!(disposition_ctx.unwrap_element);

    let adapter = super::SwiftAdapter;
    assert!(
        adapter
            .stdlib_supertypes("String")
            .contains(&"StringProtocol")
    );
    assert!(adapter.stdlib_supertypes("String").contains(&"Collection"));
    assert!(adapter.stdlib_supertypes("Array").contains(&"Sequence"));
}

#[test]
fn protocol_init_default_args_call_as_function_and_infix_return() {
    let file = parse(
        "protocol Parseable {\n\
           init(value: Int) throws\n\
         }\n\
         extension Parseable {\n\
           init(text: String) throws {\n\
             try self.init(value: 1)\n\
           }\n\
         }\n\
         struct Delegate<In, Out> {\n\
           func callAsFunction(_ input: In) -> Out { fatalError() }\n\
         }\n\
         struct Runner {\n\
           let onDone = Delegate<Int, Void>()\n\
           func run(kind: Kind = .flag(1), alt: Kind = .counter, procA: Proc, procB: Proc) {\n\
             self.onDone(1)\n\
             onDone(2)\n\
             let local = Delegate<Int, Void>()\n\
             local(3)\n\
             _ = (procA |> procB).process()\n\
             if procA == procB.next() {}\n\
           }\n\
         }\n",
    );
    assert!(
        file.callables.iter().any(|callable| {
            callable.name == "init"
                && callable.kind == CallableKind::Constructor
                && callable.owner_type.as_deref() == Some("Parseable")
                && !callable.has_body
        }),
        "{:?}",
        file.callables
    );
    let sites = calls(&file);
    assert!(sites.contains(&(Some("Parseable"), "init")), "{sites:?}");
    assert!(sites.contains(&(Some("Kind"), "flag")), "{sites:?}");
    assert!(sites.contains(&(Some("Kind"), "counter")), "{sites:?}");
    assert!(
        sites.contains(&(Some("self.onDone"), "callAsFunction")),
        "{sites:?}"
    );
    assert!(
        sites.contains(&(Some("local"), "callAsFunction")),
        "{sites:?}"
    );
    assert!(sites.contains(&(None, "|>")), "{sites:?}");
    assert!(sites.contains(&(Some("|>()"), "process")), "{sites:?}");
    assert!(sites.contains(&(Some("procA"), "==")), "{sites:?}");
    assert!(sites.contains(&(Some("procB"), "next")), "{sites:?}");
}

#[test]
fn swift6_syntax_sequence_tuple_and_for_try_await_preserve_bodies() {
    let file = parse(
        "struct Map<Key, Value> {\n\
           init(_ pairs: some Sequence<(key: Key, value: Value)>) {\n\
             populate()\n\
           }\n\
           func drain(_ stream: AsyncStream<Int>) async throws {\n\
             for try await item in stream {\n\
               consume(item)\n\
             }\n\
           }\n\
         }\n",
    );
    let sites = calls(&file);
    assert!(sites.contains(&(None, "populate")), "{sites:?}");
    assert!(sites.contains(&(None, "consume")), "{sites:?}");
    let init = file
        .callables
        .iter()
        .find(|callable| callable.name == "init")
        .expect("init");
    assert_eq!(init.params.len(), 1);
    assert_eq!(init.params[0].type_name, "Sequence");
}

#[test]
fn interpolated_string_literal_emits_string_interpolation_init_and_append() {
    let file = parse(
        "struct Msg {\n\
           struct StringInterpolation {\n\
             mutating func appendInterpolation<T>(_ v: T) {}\n\
             mutating func appendInterpolation<T>(_ v: T, fallback: String) {}\n\
           }\n\
           init(stringInterpolation: StringInterpolation) {}\n\
         }\n\
         func build(err: Error) {\n\
           var m: Msg = \"\\(err)\"\n\
           m = \"\\(err, fallback: \"none\")\"\n\
           _ = m\n\
         }\n",
    );
    let interp_calls: Vec<_> = file
        .calls
        .iter()
        .filter(|site| site.callee == "init" || site.callee == "appendInterpolation")
        .map(|site| {
            (
                site.qualifier.as_deref(),
                site.callee.as_str(),
                site.arg_labels.clone(),
                site.arg_count,
            )
        })
        .collect();
    assert!(
        interp_calls.contains(&(
            Some("Msg"),
            "init",
            Some(vec![Some("stringInterpolation".to_owned())]),
            Some(1),
        )),
        "{interp_calls:?}"
    );
    assert!(
        interp_calls.contains(&(
            Some("Msg~StringInterpolation"),
            "appendInterpolation",
            Some(vec![None]),
            Some(1),
        )),
        "{interp_calls:?}"
    );
    assert!(
        interp_calls.contains(&(
            Some("Msg~StringInterpolation"),
            "appendInterpolation",
            Some(vec![None, Some("fallback".to_owned())]),
            Some(2),
        )),
        "{interp_calls:?}"
    );
}
