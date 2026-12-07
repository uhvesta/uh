//! Synthetic cpp end-to-end regression tests.

#![expect(
    clippy::tests_outside_test_module,
    reason = "standalone per-language integration test crate"
)]

use uhdiff_cpp::CppAdapter;
use uhdiff_hir::language::Registry;
use uhdiff_report::Dag;
use uhdiff_test_harness::{assert_edge, assert_no_certain_edge};

fn registry() -> Registry {
    let mut reg = Registry::new();
    reg.register(CppAdapter::default());
    reg
}

fn build_calls_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_calls_dag(test_name, &registry(), files)
}

fn build_types_dag(test_name: &str, files: &[(&str, &str)]) -> Dag {
    uhdiff_test_harness::build_types_dag(test_name, &registry(), files)
}

/// Namespace qualifier `log::Writer` resolves to namespace type rather than local file/class Writer.
#[test]
fn other_namespace_qualifier_resolution() {
    let dag = build_calls_dag(
        "other_namespace_qualifier_resolution",
        &[
            (
                "log.h",
                "namespace log {\n  class Writer {\n  public:\n    void AddRecord() {}\n  };\n}\n",
            ),
            (
                "db.h",
                "#include \"log.h\"\nnamespace db {\n  class StorageImpl {\n  public:\n    log::Writer* log_;\n    void Write();\n  };\n}\n",
            ),
            (
                "db.cc",
                "#include \"db.h\"\nnamespace db {\n  class Writer {\n  public:\n    void AddRecord() {}\n  };\n  void StorageImpl::Write() {\n    log_->AddRecord();\n  }\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "db.cc::StorageImpl.Write", "log.h::Writer.AddRecord");
}

/// Bare `Iterator::Valid` resolves to public interface iterator rather than nested `RingList::Iterator`.
#[test]
fn other_nested_class_iterator_disambiguation() {
    let dag = build_calls_dag(
        "other_nested_class_iterator_disambiguation",
        &[
            (
                "iterator.h",
                "class Iterator {\npublic:\n  virtual bool Valid() = 0;\n};\n",
            ),
            (
                "ringlist.h",
                "class RingList {\npublic:\n  class Iterator {\n  public:\n    bool Valid();\n  };\n};\n",
            ),
            (
                "builder.cc",
                "#include \"iterator.h\"\nbool BuildTable(Iterator* iter) {\n  return iter->Valid();\n}\n",
            ),
            (
                "db_iter.cc",
                "#include \"ringlist.h\"\n#include \"iterator.h\"\nclass CursorIter {\npublic:\n  Iterator* iter_;\n  void Prev();\n};\nvoid CursorIter::Prev() {\n  iter_->Valid();\n}\n",
            ),
        ],
    );
    assert_edge(&dag, "builder.cc::BuildTable", "iterator.h::Iterator.Valid");
    assert_no_certain_edge(
        &dag,
        "db_iter.cc::CursorIter.Prev",
        "ringlist.h::RingList.Iterator.Valid",
    );
}

/// `new ns::log::Writer` constructs `ns::log::Writer`, not local `StorageImpl::Writer`.
#[test]
fn other_constructor_qualifier_retention() {
    let dag = build_calls_dag(
        "other_constructor_qualifier_retention",
        &[
            (
                "log_writer.h",
                "namespace ns {\n  namespace log {\n    class Writer {\n    public:\n      Writer() {}\n    };\n  }\n}\n",
            ),
            (
                "db_impl.h",
                "class StorageImpl {\npublic:\n  class Writer {\n  public:\n    Writer() {}\n  };\n  void MakeRoomForWrite();\n};\n",
            ),
            (
                "db_impl.cc",
                "#include \"db_impl.h\"\n#include \"log_writer.h\"\nvoid StorageImpl::MakeRoomForWrite() {\n  ns::log::Writer* w = new ns::log::Writer();\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "db_impl.cc::StorageImpl.MakeRoomForWrite",
        "log_writer.h::Writer.Writer",
    );
    assert_no_certain_edge(
        &dag,
        "db_impl.cc::StorageImpl.MakeRoomForWrite",
        "db_impl.h::StorageImpl.Writer.Writer",
    );
}

/// Nested class constructor `Snapshot::EntryIterator` resolves correctly.
#[test]
fn other_nested_class_constructor_resolution() {
    let dag = build_calls_dag(
        "other_nested_class_constructor_resolution",
        &[(
            "snapshot_set.cc",
            "class Snapshot {\npublic:\n  class EntryIterator {\n  public:\n    EntryIterator() {}\n  };\n};\nclass SnapshotSet {\npublic:\n  void MakeInputIterator();\n};\nvoid SnapshotSet::MakeInputIterator() {\n  Snapshot::EntryIterator* it = new Snapshot::EntryIterator();\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "snapshot_set.cc::SnapshotSet.MakeInputIterator",
        "snapshot_set.cc::Snapshot.EntryIterator.EntryIterator",
    );
}

/// Out-of-line method on nested class `IndexTable::KeyComparator::operator()` calling comparator member.
#[test]
fn other_out_of_line_comparator_call() {
    let dag = build_calls_dag(
        "other_out_of_line_comparator_call",
        &[
            (
                "keyformat.h",
                "class InternalKeyComparator {\npublic:\n  bool Compare(int a, int b) { return a < b; }\n};\n",
            ),
            (
                "indextable.h",
                "#include \"keyformat.h\"\nclass IndexTable {\npublic:\n  class KeyComparator {\n  public:\n    InternalKeyComparator comparator;\n    bool operator()(int a, int b);\n  };\n};\n",
            ),
            (
                "indextable.cc",
                "#include \"indextable.h\"\nbool IndexTable::KeyComparator::operator()(int a, int b) {\n  return comparator.Compare(a, b);\n}\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "indextable.cc::IndexTable.KeyComparator.operator()",
        "keyformat.h::InternalKeyComparator.Compare",
    );
}

/// C++ nested namespace enum type reference and details struct method call.
#[test]
fn other_cpp_namespace_enum_and_padding() {
    let files = [
        (
            "include/mylog/sinks/dup_filter_sink.h",
            "namespace mylog {\nnamespace level {\nenum level_enum { trace, debug };\n}\nnamespace sinks {\nclass dup_filter_sink {\n    level::level_enum skipped_msg_log_level_;\n};\n}\n}\n",
        ),
        (
            "include/mylog/pattern_formatter-inl.h",
            "namespace mylog {\nnamespace details {\nstruct padding_info {\n    bool enabled() const { return true; }\n};\n}\nclass pattern_formatter {\n    void compile_pattern_() {\n        details::padding_info padding;\n        padding.enabled();\n    }\n};\n}\n",
        ),
        (
            "include/mylog/pattern_formatter.h",
            "namespace mylog {\nnamespace details {\nstruct padding_info;\n}\n}\n",
        ),
    ];
    let types_dag = build_types_dag("other_cpp_namespace_enum_and_padding_types", &files);
    assert_edge(&types_dag, "mylog.dup_filter_sink", "mylog.level_enum");
    let calls_dag = build_calls_dag("other_cpp_namespace_enum_and_padding_calls", &files);
    assert_edge(
        &calls_dag,
        "pattern_formatter.compile_pattern_",
        "padding_info.enabled",
    );
}

/// Synthetic C++ test verifying nested class naming by enclosing class (Owner.Inner), out-of-line members attaching to nested owners, and bare type resolution preferring the owner's nested type.
#[test]
fn other_cpp_nested_class_scope() {
    let dag = build_calls_dag(
        "other_cpp_nested_class_scope",
        &[(
            "main.cc",
            "class Owner {\npublic:\n    class Inner {\n    public:\n        Inner() {}\n        void helper() {}\n        void run();\n    };\n};\n\nvoid Owner::Inner::run() {\n    helper();\n}\n\nvoid run() {\n    Owner::Inner* obj = new Owner::Inner();\n}\n",
        )],
    );
    assert_edge(
        &dag,
        "main.cc::Owner.Inner.run",
        "main.cc::Owner.Inner.helper",
    );
    assert_edge(&dag, "main.cc::run", "main.cc::Owner.Inner.Inner");
    assert_no_certain_edge(&dag, "main.cc::run", "main.cc::Inner");
}

/// C/C++ sibling call with a single workspace definition is certain, while one with multiple definitions (overloads/duplicates) becomes possible (fallback-name-match).
#[test]
fn other_c_overloads() {
    let dag = build_calls_dag(
        "other_c_overloads",
        &[
            (
                "src/main.cc",
                "void helper();\nvoid dup();\nvoid run() {\n    helper();\n    dup();\n}\n",
            ),
            ("src/util.cc", "void helper() {}\nvoid dup() {}\n"),
            ("other/other.cc", "void dup() {}\n"),
        ],
    );
    assert_edge(&dag, "src/main.cc::run", "src/util.cc::helper");
    assert_no_certain_edge(&dag, "src/main.cc::run", "src/util.cc::dup");
}

/// Generic template method with const/non-const overloads resolves in receiver chains and `auto` bindings.
#[test]
fn template_cast_const_overload_and_ternary_auto() {
    let dag = build_calls_dag(
        "template_cast_const_overload_and_ternary_auto",
        &[
            (
                "base.hpp",
                concat!(
                    "class Base {\n",
                    "public:\n",
                    "    template <class T> T &cast() { return *reinterpret_cast<T *>(this); }\n",
                    "    template <class T> const T &cast() const { return *reinterpret_cast<const T *>(this); }\n",
                    "};\n",
                    "class Widget : public Base {\n",
                    "public:\n",
                    "    void render() {}\n",
                    "    void flush() {}\n",
                    "};\n",
                    "class Timer {\n",
                    "public:\n",
                    "    Timer() {}\n",
                    "    static Timer start() { return Timer(); }\n",
                    "    int elapsed() const { return 0; }\n",
                    "};\n",
                ),
            ),
            (
                "app.cpp",
                concat!(
                    "#include \"base.hpp\"\n",
                    "void drive(Base &b, bool track) {\n",
                    "    b.cast<Widget>().render();\n",
                    "    auto &w = b.cast<Widget>();\n",
                    "    w.flush();\n",
                    "    const auto t = track ? Timer::start() : Timer();\n",
                    "    t.elapsed();\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "app.cpp::drive", "base.hpp::Widget.render");
    assert_edge(&dag, "app.cpp::drive", "base.hpp::Widget.flush");
    assert_edge(&dag, "app.cpp::drive", "base.hpp::Timer.elapsed");
}

/// Container `.front()`, `.back()`, `.at()`, and `const`-qualified template arguments resolve inner types.
#[test]
fn container_accessors_and_const_template_arg_cleanup() {
    let dag = build_calls_dag(
        "container_accessors_and_const_template_arg_cleanup",
        &[
            (
                "types.hpp",
                concat!(
                    "#include <vector>\n",
                    "#include <unordered_map>\n",
                    "template <class T>\n",
                    "class OptPtr {\n",
                    "    T *ptr;\n",
                    "public:\n",
                    "    T *operator->() const { return ptr; }\n",
                    "};\n",
                    "class Node {\n",
                    "public:\n",
                    "    void mark() const {}\n",
                    "    void reset() {}\n",
                    "};\n",
                ),
            ),
            (
                "use.cpp",
                concat!(
                    "#include \"types.hpp\"\n",
                    "void run(std::vector<Node> &nodes, std::unordered_map<int, Node> &by_id, OptPtr<const Node> opt) {\n",
                    "    nodes.front().mark();\n",
                    "    auto &last = nodes.back();\n",
                    "    last.reset();\n",
                    "    by_id.at(1).mark();\n",
                    "    opt->mark();\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "use.cpp::run", "types.hpp::Node.mark");
    assert_edge(&dag, "use.cpp::run", "types.hpp::Node.reset");
}

/// Object-like `#define alias target` macros redirect bare calls without shadowing same-file functions.
#[test]
fn object_like_function_alias_macros() {
    let dag = build_calls_dag(
        "object_like_function_alias_macros",
        &[
            (
                "buf.c",
                "void make_buffer(void) {}\nvoid reset_buffer(void) {}\n",
            ),
            (
                "main.c",
                concat!(
                    "#define local_make make_buffer\n",
                    "#define local_reset reset_buffer\n",
                    "#define own_fn other_fn\n",
                    "static void own_fn(void) {}\n",
                    "void run(void) {\n",
                    "    local_make();\n",
                    "    local_reset();\n",
                    "    own_fn();\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "main.c::run", "buf.c::make_buffer");
    assert_edge(&dag, "main.c::run", "buf.c::reset_buffer");
    assert_edge(&dag, "main.c::run", "main.c::own_fn");
}

/// Standalone attribute macros, split `#ifndef` blocks, `operator new`, and soft default construction.
#[test]
fn attributes_split_conditionals_keyword_operators_and_default_ctors() {
    let dag = build_calls_dag(
        "attributes_split_conditionals_keyword_operators_and_default_ctors",
        &[(
            "engine.cpp",
            concat!(
                "class Guard {\n",
                "public:\n",
                "    Guard() {}\n",
                "    void ping() {}\n",
                "};\n",
                "class Pool {\n",
                "public:\n",
                "    static void *alloc_bytes(int n) { return nullptr; }\n",
                "    void *operator new(unsigned long n) {\n",
                "        return alloc_bytes(1);\n",
                "    }\n",
                "};\n",
                "extern \"C\" NOINLINE void inspect(bool flag) {\n",
                "    Guard g;\n",
                "    if (flag) {\n",
                "        g.ping();\n",
                "#ifndef RELEASE\n",
                "    } else {\n",
                "        g.ping();\n",
                "#endif\n",
                "    }\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "engine.cpp::inspect", "engine.cpp::Guard.Guard");
    assert_edge(&dag, "engine.cpp::inspect", "engine.cpp::Guard.ping");
    assert_edge(
        &dag,
        "engine.cpp::Pool.operator new",
        "engine.cpp::Pool.alloc_bytes",
    );
}

/// Namespace macros (`namespace DEMO_NAMESPACE`, `DEMO_NAMESPACE::fn`), parameterized record
/// attribute macros (`class ALIGN_ATTR(64) Foo`), and two-arg definition macros.
#[test]
fn namespace_macros_record_attr_macros_and_two_arg_def_macros() {
    let dag = build_calls_dag(
        "namespace_macros_record_attr_macros_and_two_arg_def_macros",
        &[
            (
                "util.h",
                concat!(
                    "namespace DEMO_NAMESPACE {\n",
                    "class BaseLock {\n",
                    "public:\n",
                    "    void acquire() {}\n",
                    "};\n",
                    "class ALIGN_ATTR(64) AlignedLock : public BaseLock {};\n",
                    "void helper_fn() {}\n",
                    "class Worker {\n",
                    "public:\n",
                    "    void execute(bool flag);\n",
                    "};\n",
                    "}\n",
                ),
            ),
            (
                "worker_impl.h",
                concat!(
                    "#include \"util.h\"\n",
                    "namespace DEMO_NAMESPACE {\n",
                    "DEFINE_METHOD(void, Worker::execute)(bool flag) {\n",
                    "    if (flag) { helper_fn(); }\n",
                    "}\n",
                    "}\n",
                ),
            ),
            (
                "caller.cc",
                concat!(
                    "#include \"util.h\"\n",
                    "#include \"worker_impl.h\"\n",
                    "namespace DEMO_NAMESPACE {\n",
                    "class Runner {\n",
                    "    AlignedLock lock_;\n",
                    "    Worker worker_;\n",
                    "public:\n",
                    "    void run() {\n",
                    "        lock_.acquire();\n",
                    "        DEMO_NAMESPACE::helper_fn();\n",
                    "        worker_.execute(true);\n",
                    "    }\n",
                    "};\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "caller.cc::Runner.run", "util.h::BaseLock.acquire");
    assert_edge(&dag, "caller.cc::Runner.run", "util.h::demo.helper_fn");
    assert_edge(
        &dag,
        "caller.cc::Runner.run",
        "worker_impl.h::Worker.execute",
    );
    assert_edge(
        &dag,
        "worker_impl.h::Worker.execute",
        "util.h::demo.helper_fn",
    );
}

/// Nested types inside template arguments, transitive member aliases to type params,
/// container-base member aliases, and nested template records inheriting outer type params.
#[test]
fn template_arg_nested_qualification_and_container_member_aliases() {
    let dag = build_calls_dag(
        "template_arg_nested_qualification_and_container_member_aliases",
        &[(
            "containers.cc",
            concat!(
                "template <class T>\n",
                "class SmallVec {\n",
                "public:\n",
                "    using value_type = T;\n",
                "    using reference = value_type&;\n",
                "    reference operator[](unsigned long i) { return data_[i]; }\n",
                "private:\n",
                "    T* data_;\n",
                "};\n",
                "template <class E>\n",
                "class BoxVec : public std::vector<E> {\n",
                "public:\n",
                "    using original = std::vector<E>;\n",
                "    typename original::reference operator[](unsigned long i) { return original::operator[](i); }\n",
                "};\n",
                "class Token {\n",
                "public:\n",
                "    void mark() {}\n",
                "};\n",
                "template <class T>\n",
                "class Seq {\n",
                "public:\n",
                "    struct Entry {\n",
                "        T read() const { return val_; }\n",
                "        T val_;\n",
                "    };\n",
                "    Entry head() const { return Entry{}; }\n",
                "};\n",
                "class Driver {\n",
                "    struct Item {\n",
                "        void touch() {}\n",
                "    };\n",
                "    using TokenList = BoxVec<Token>;\n",
                "    std::vector<Item> items_;\n",
                "    SmallVec<Token*> small_;\n",
                "    TokenList tokens_;\n",
                "    TokenList& get_tokens() { return tokens_; }\n",
                "public:\n",
                "    void step(Seq<Token>& seq) {\n",
                "        items_[0].touch();\n",
                "        small_[0]->mark();\n",
                "        for (auto& tok : get_tokens()) {\n",
                "            tok.mark();\n",
                "        }\n",
                "        seq.head().read().mark();\n",
                "    }\n",
                "};\n",
            ),
        )],
    );
    assert_edge(
        &dag,
        "containers.cc::Driver.step",
        "containers.cc::Driver.Item.touch",
    );
    assert_edge(
        &dag,
        "containers.cc::Driver.step",
        "containers.cc::Token.mark",
    );
    assert_edge(
        &dag,
        "containers.cc::Driver.step",
        "containers.cc::Seq.Entry.read",
    );
}

/// Dependent trait-alias factory returns, anonymous inline struct fields, member-field `auto&`
/// aliases, and `std::move` type preservation.
#[test]
fn trait_alias_factories_anon_inline_structs_and_std_move() {
    let dag = build_calls_dag(
        "trait_alias_factories_anon_inline_structs_and_std_move",
        &[(
            "factory.cc",
            concat!(
                "template <class T, bool Safe = true>\n",
                "struct UniqueTrait {\n",
                "    typedef std::unique_ptr<T> single_t;\n",
                "};\n",
                "template <class T>\n",
                "typename UniqueTrait<T, true>::single_t make_item() {\n",
                "    return std::unique_ptr<T>();\n",
                "}\n",
                "class Target {\n",
                "public:\n",
                "    void fire() {}\n",
                "    void finish() {}\n",
                "};\n",
                "class Host {\n",
                "    struct {\n",
                "        std::unique_ptr<Target> inner;\n",
                "    } state_;\n",
                "public:\n",
                "    void run(Target input) {\n",
                "        auto created = make_item<Target>();\n",
                "        created->fire();\n",
                "        auto& ref = state_;\n",
                "        ref.inner->finish();\n",
                "        auto moved = std::move(input);\n",
                "        moved.fire();\n",
                "    }\n",
                "};\n",
            ),
        )],
    );
    assert_edge(&dag, "factory.cc::Host.run", "factory.cc::Target.fire");
    assert_edge(&dag, "factory.cc::Host.run", "factory.cc::Target.finish");
}

/// A translation unit guarded by a leading `#ifndef FLAG` / `#error` directive only builds in an
/// alternate configuration and must not shadow or make ambiguous default-build free functions.
#[test]
fn guarded_tu_does_not_shadow_default_build_definitions() {
    let dag = build_calls_dag(
        "guarded_tu_does_not_shadow_default_build_definitions",
        &[
            (
                "common/alt_alloc.c",
                concat!(
                    "#ifndef ALT_BUILD\n",
                    "#error \"alt_alloc.c is not for default builds\"\n",
                    "#endif\n",
                    "void *alloc_mem(int n) { return 0; }\n",
                    "void free_mem(void *p) {}\n",
                ),
            ),
            (
                "core/mem.c",
                concat!(
                    "void *alloc_mem(int n) { return 0; }\n",
                    "void free_mem(void *p) {}\n",
                ),
            ),
            (
                "common/worker.c",
                concat!(
                    "void run_worker(void) {\n",
                    "    void *p = alloc_mem(16);\n",
                    "    free_mem(p);\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "common/worker.c::run_worker", "core/mem.c::alloc_mem");
    assert_edge(&dag, "common/worker.c::run_worker", "core/mem.c::free_mem");
    assert_no_certain_edge(
        &dag,
        "common/worker.c::run_worker",
        "common/alt_alloc.c::alloc_mem",
    );
}

/// Including `"util/naming.h"` links overloaded free functions to their companion `"util/naming.cc"`.
#[test]
fn companion_header_impl_overloaded_free_calls() {
    let dag = build_calls_dag(
        "companion_header_impl_overloaded_free_calls",
        &[
            (
                "util/naming.h",
                concat!(
                    "#pragma once\n",
                    "int format_name(int id);\n",
                    "int format_name(const char *dir, int id);\n",
                ),
            ),
            (
                "util/naming.cc",
                concat!(
                    "#include \"util/naming.h\"\n",
                    "int format_name(int id) { return id; }\n",
                    "int format_name(const char *dir, int id) { return id + 1; }\n",
                ),
            ),
            (
                "app/runner.cc",
                concat!(
                    "#include \"util/naming.h\"\n",
                    "int run() {\n",
                    "    return format_name(\"/tmp\", 7);\n",
                    "}\n",
                ),
            ),
        ],
    );
    assert_edge(&dag, "app/runner.cc::run", "util/naming.cc::format_name#3");
}

/// User-defined `unique_ptr<T>` preserves its own `.reset()` method while still dereferencing
/// `->work()` via `operator*` (`std::add_lvalue_reference<T>::type`), and `std::optional<T>`
/// `.value()` passes through to `T`.
#[test]
fn user_defined_unique_ptr_preserves_own_methods_and_deref() {
    let dag = build_calls_dag(
        "user_defined_unique_ptr_preserves_own_methods_and_deref",
        &[(
            "smart.cc",
            concat!(
                "namespace app {\n",
                "template <class T>\n",
                "class unique_ptr {\n",
                "public:\n",
                "    typename std::add_lvalue_reference<T>::type operator*() const { return *p_; }\n",
                "    void reset() {}\n",
                "private:\n",
                "    T *p_;\n",
                "};\n",
                "class Worker {\n",
                "public:\n",
                "    void work() {}\n",
                "};\n",
                "class Config {\n",
                "public:\n",
                "    void apply() {}\n",
                "};\n",
                "class Runner {\n",
                "    unique_ptr<Worker> worker_;\n",
                "    std::optional<Config> cfg_;\n",
                "public:\n",
                "    void run() {\n",
                "        worker_->work();\n",
                "        worker_.reset();\n",
                "        cfg_.value().apply();\n",
                "    }\n",
                "};\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "smart.cc::Runner.run", "smart.cc::Worker.work");
    assert_edge(&dag, "smart.cc::Runner.run", "smart.cc::unique_ptr.reset");
    assert_edge(&dag, "smart.cc::Runner.run", "smart.cc::Config.apply");
}

/// C++ non-keyword `self` parameters, double-pointer fields (`T**`), nested `static_cast<A::B*>`,
/// and constructor function-try-blocks (`try : Base(...) { ... } catch (...) { ... }`).
#[test]
fn cpp_self_param_double_pointer_nested_cast_and_function_try_block() {
    let dag = build_calls_dag(
        "cpp_self_param_double_pointer_nested_cast_and_function_try_block",
        &[(
            "misc.cc",
            concat!(
                "class Thread {\n",
                "public:\n",
                "    bool is_ready() { return true; }\n",
                "};\n",
                "class Slot {\n",
                "public:\n",
                "    void ping() {}\n",
                "};\n",
                "class Outer {\n",
                "public:\n",
                "    struct Inner {\n",
                "        void unref() {}\n",
                "    };\n",
                "};\n",
                "class Lock {\n",
                "    Slot **slots_;\n",
                "public:\n",
                "    void acquire(Thread *self, void *raw) {\n",
                "        if (self->is_ready()) {\n",
                "            slots_[0]->ping();\n",
                "            static_cast<Outer::Inner *>(raw)->unref();\n",
                "        }\n",
                "    }\n",
                "};\n",
                "class Handle {\n",
                "public:\n",
                "    int flags() { return 0; }\n",
                "    void abort_op() {}\n",
                "};\n",
                "class Base {\n",
                "public:\n",
                "    Base(int f) {}\n",
                "};\n",
                "class Derived : public Base {\n",
                "public:\n",
                "    Derived(Handle *h);\n",
                "};\n",
                "Derived::Derived(Handle *h) try : Base(h->flags()) {\n",
                "} catch (...) {\n",
                "    h->abort_op();\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "misc.cc::Lock.acquire", "misc.cc::Thread.is_ready");
    assert_edge(&dag, "misc.cc::Lock.acquire", "misc.cc::Slot.ping");
    assert_edge(&dag, "misc.cc::Lock.acquire", "misc.cc::Outer.Inner.unref");
    assert_edge(&dag, "misc.cc::Derived.Derived", "misc.cc::Handle.flags");
    assert_edge(&dag, "misc.cc::Derived.Derived", "misc.cc::Handle.abort_op");
}

/// Iterating over `std::vector<std::pair<Key, Val>>` resolves `.first` and `.second`, and a
/// forward-declared primary template links to its partial specialization's methods.
#[test]
fn pair_elements_and_forward_declared_template_specialization() {
    let dag = build_calls_dag(
        "pair_elements_and_forward_declared_template_specialization",
        &[(
            "pairs.cc",
            concat!(
                "class Key {\n",
                "public:\n",
                "    void check() {}\n",
                "};\n",
                "class Val {\n",
                "public:\n",
                "    void apply() {}\n",
                "};\n",
                "template <typename T, typename Tag = void>\n",
                "class Cell;\n",
                "template <typename T>\n",
                "class Cell<T, void> {\n",
                "public:\n",
                "    T load_val() { return T(); }\n",
                "};\n",
                "void process(const std::vector<std::pair<Key, Val>> &items, Cell<int> &cell) {\n",
                "    for (auto &entry : items) {\n",
                "        entry.first.check();\n",
                "        entry.second.apply();\n",
                "    }\n",
                "    cell.load_val();\n",
                "}\n",
            ),
        )],
    );
    assert_edge(&dag, "pairs.cc::process", "pairs.cc::Key.check");
    assert_edge(&dag, "pairs.cc::process", "pairs.cc::Val.apply");
    assert_edge(&dag, "pairs.cc::process", "pairs.cc::Cell$T,void.load_val");
}

/// CPP-3 / RES-6: a `static` function of a sibling `.cc` has internal linkage; it never
/// takes a bare call from another translation unit, which falls through to the header's
/// external definition (or, with none, stays an honest unresolved call).
#[test]
fn cpp_static_sibling_does_not_swallow_bare_call() {
    let dag = build_calls_dag(
        "cpp_static_sibling_does_not_swallow_bare_call",
        &[
            (
                "util/coding.h",
                "bool GetSlice(const char** in, int* out);\n",
            ),
            (
                "util/coding.cc",
                "#include \"util/coding.h\"\nbool GetSlice(const char** in, int* out) { return true; }\n",
            ),
            (
                "db/memtable.cc",
                "static bool GetSlice(const char** in, int* out) { return false; }\n\
                 static int parse_cfg(const char* p) { return 0; }\n",
            ),
            (
                "db/version_edit.cc",
                "#include \"util/coding.h\"\nbool Decode(const char** in) { int v; return GetSlice(in, &v); }\n\
                 int Load() { return parse_cfg(\"a.ini\"); }\n",
            ),
        ],
    );
    assert_edge(
        &dag,
        "db/version_edit.cc::Decode",
        "util/coding.cc::GetSlice",
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(
        &dag,
        "db/version_edit.cc::Decode",
        "db/memtable.cc::GetSlice",
    );
    uhdiff_test_harness::assert_unresolved_call(&dag, "db/version_edit.cc", "parse_cfg()");
}

/// RES-6: a `static` function of an included header is pasted into the including file, so
/// it is visible there: the call links (it used to be dropped as invisible).
#[test]
fn cpp_static_header_function_is_visible_to_includer() {
    use uhdiff_hir::edge::Confidence;
    let dag = build_calls_dag(
        "cpp_static_header_function_is_visible_to_includer",
        &[
            (
                "lib/util.h",
                "static inline int clamp_it(int x) { return x; }\n",
            ),
            (
                "app/a.c",
                "#include \"../lib/util.h\"\nint run(void) { return clamp_it(3); }\n",
            ),
        ],
    );
    uhdiff_test_harness::assert_edge_confidence(
        &dag,
        "app/a.c::run",
        "lib/util.h::clamp_it",
        Confidence::Certain,
    );
}

/// RES-2: a pointer or value receiver named like a namespace (`Widget* util`) is a value:
/// `util->reset()` never names `namespace util`'s free function `reset`.
#[test]
fn cpp_value_receiver_named_like_namespace_is_no_namespace() {
    let dag = build_calls_dag(
        "cpp_value_receiver_named_like_namespace_is_no_namespace",
        &[
            ("util.cpp", "namespace util {\nvoid reset() {}\n}\n"),
            (
                "main.cpp",
                "#include \"thirdparty/widget.h\"\n\nvoid f(Widget* util) {\n    util->reset();\n}\n\
                 void g() {\n    util::reset();\n}\n",
            ),
        ],
    );
    uhdiff_test_harness::assert_no_edge_any_confidence(&dag, "main.cpp::f", "util.cpp::util.reset");
    assert_edge(&dag, "main.cpp::g", "util.cpp::util.reset");
}
