//! Canonical type keys: resolves Java type names to package-qualified, `.`-free keys.

use crate::ast::{AstNode, fields, for_each_named_child, kinds, two_fields};
use crate::extract::Lowerer;

/// Key of `java.lang.Object`, the implicit superclass.
pub(crate) const OBJECT: &str = "java/lang/Object";
/// Methods every class inherits from `java.lang.Object`.
pub(crate) const OBJECT_METHODS: &[&str] = &[
    "clone",
    "equals",
    "finalize",
    "getClass",
    "hashCode",
    "notify",
    "notifyAll",
    "toString",
    "wait",
];
/// Key of `java.lang.Enum`, the implicit superclass of enums.
pub(crate) const ENUM: &str = "java/lang/Enum";
/// Key of `java.lang.Record`, the implicit superclass of records.
pub(crate) const RECORD: &str = "java/lang/Record";
/// Key of `java.lang.String`, the type of string literals.
pub(crate) const STRING: &str = "java/lang/String";
/// Key of `java.lang.Class`, the type of class literals.
pub(crate) const CLASS: &str = "java/lang/Class";

/// Returns `true` if `key` names a JDK type (`java/...` or `javax/...`).
pub(crate) fn is_jdk(key: &str) -> bool {
    key.starts_with("java/") || key.starts_with("javax/")
}

/// Public `java.lang` types, which every compilation unit imports implicitly.
const JAVA_LANG: &[&str] = &[
    "AbstractMethodError",
    "Appendable",
    "ArithmeticException",
    "ArrayIndexOutOfBoundsException",
    "ArrayStoreException",
    "AssertionError",
    "AutoCloseable",
    "Boolean",
    "Byte",
    "CharSequence",
    "Character",
    "Class",
    "ClassCastException",
    "ClassLoader",
    "ClassNotFoundException",
    "CloneNotSupportedException",
    "Cloneable",
    "Comparable",
    "Deprecated",
    "Double",
    "Enum",
    "Error",
    "Exception",
    "ExceptionInInitializerError",
    "Float",
    "FunctionalInterface",
    "IllegalAccessException",
    "IllegalArgumentException",
    "IllegalMonitorStateException",
    "IllegalStateException",
    "IndexOutOfBoundsException",
    "InheritableThreadLocal",
    "InstantiationException",
    "Integer",
    "InternalError",
    "InterruptedException",
    "Iterable",
    "LinkageError",
    "Long",
    "Math",
    "Module",
    "NegativeArraySizeException",
    "NoClassDefFoundError",
    "NoSuchFieldException",
    "NoSuchMethodException",
    "NullPointerException",
    "Number",
    "NumberFormatException",
    "Object",
    "OutOfMemoryError",
    "Override",
    "Package",
    "Process",
    "ProcessBuilder",
    "ProcessHandle",
    "Readable",
    "Record",
    "ReflectiveOperationException",
    "Runnable",
    "Runtime",
    "RuntimeException",
    "SafeVarargs",
    "SecurityException",
    "Short",
    "StackOverflowError",
    "StackTraceElement",
    "StackWalker",
    "StrictMath",
    "String",
    "StringBuffer",
    "StringBuilder",
    "StringIndexOutOfBoundsException",
    "SuppressWarnings",
    "System",
    "Thread",
    "ThreadDeath",
    "ThreadGroup",
    "ThreadLocal",
    "Throwable",
    "TypeNotPresentException",
    "UnsatisfiedLinkError",
    "UnsupportedOperationException",
    "VirtualMachineError",
    "Void",
];

/// Returns `true` if `name` is a fundamental `java.lang` type (root types, primitive
/// wrappers, standard exceptions/errors, or types inspected directly by the adapter) that
/// should keep its canonical `java/lang/<name>` key rather than deferring to same-package
/// lookup.
fn is_core_java_lang(name: &str) -> bool {
    matches!(
        name,
        "AutoCloseable"
            | "Boolean"
            | "Byte"
            | "CharSequence"
            | "Character"
            | "Class"
            | "Cloneable"
            | "Comparable"
            | "Double"
            | "Enum"
            | "Error"
            | "Exception"
            | "Float"
            | "IllegalArgumentException"
            | "Integer"
            | "Iterable"
            | "Long"
            | "Math"
            | "Number"
            | "Object"
            | "Runnable"
            | "RuntimeException"
            | "Short"
            | "StrictMath"
            | "String"
            | "StringBuffer"
            | "StringBuilder"
            | "System"
            | "Thread"
            | "ThreadLocal"
            | "Throwable"
            | "Void"
    )
}

/// Public types of the JDK packages most often imported on demand (`import java.util.*;`).
const JDK_GLOB_PACKAGES: &[(&str, &[&str])] = &[
    (
        "java.io",
        &[
            "BufferedInputStream",
            "BufferedOutputStream",
            "BufferedReader",
            "BufferedWriter",
            "ByteArrayInputStream",
            "ByteArrayOutputStream",
            "Closeable",
            "DataInput",
            "DataInputStream",
            "DataOutput",
            "DataOutputStream",
            "EOFException",
            "File",
            "FileFilter",
            "FileInputStream",
            "FileNotFoundException",
            "FileOutputStream",
            "FileReader",
            "FileWriter",
            "FilenameFilter",
            "FilterInputStream",
            "FilterOutputStream",
            "Flushable",
            "IOException",
            "InputStream",
            "InputStreamReader",
            "InterruptedIOException",
            "ObjectInputStream",
            "ObjectOutputStream",
            "OutputStream",
            "OutputStreamWriter",
            "PrintStream",
            "PrintWriter",
            "PushbackInputStream",
            "PushbackReader",
            "RandomAccessFile",
            "Reader",
            "Serializable",
            "StringReader",
            "StringWriter",
            "UncheckedIOException",
            "UnsupportedEncodingException",
            "Writer",
        ],
    ),
    (
        "java.lang.reflect",
        &[
            "AccessibleObject",
            "AnnotatedElement",
            "Array",
            "Constructor",
            "Executable",
            "Field",
            "GenericArrayType",
            "InvocationHandler",
            "InvocationTargetException",
            "Member",
            "Method",
            "Modifier",
            "Parameter",
            "ParameterizedType",
            "Proxy",
            "Type",
            "TypeVariable",
            "WildcardType",
        ],
    ),
    (
        "java.nio.file",
        &[
            "DirectoryStream",
            "FileSystem",
            "FileSystems",
            "FileVisitResult",
            "Files",
            "LinkOption",
            "NoSuchFileException",
            "OpenOption",
            "Path",
            "PathMatcher",
            "Paths",
            "SimpleFileVisitor",
            "StandardCopyOption",
            "StandardOpenOption",
        ],
    ),
    (
        "java.util",
        &[
            "AbstractCollection",
            "AbstractList",
            "AbstractMap",
            "AbstractQueue",
            "AbstractSequentialList",
            "AbstractSet",
            "ArrayDeque",
            "ArrayList",
            "Arrays",
            "BitSet",
            "Calendar",
            "Collection",
            "Collections",
            "Comparator",
            "ConcurrentModificationException",
            "Date",
            "Deque",
            "Dictionary",
            "EnumMap",
            "EnumSet",
            "Enumeration",
            "EventListener",
            "EventObject",
            "Formatter",
            "HashMap",
            "HashSet",
            "Hashtable",
            "IdentityHashMap",
            "Iterator",
            "LinkedHashMap",
            "LinkedHashSet",
            "LinkedList",
            "List",
            "ListIterator",
            "Locale",
            "Map",
            "MissingResourceException",
            "NavigableMap",
            "NavigableSet",
            "NoSuchElementException",
            "Objects",
            "Optional",
            "OptionalDouble",
            "OptionalInt",
            "OptionalLong",
            "PriorityQueue",
            "Properties",
            "Queue",
            "Random",
            "RandomAccess",
            "ResourceBundle",
            "Scanner",
            "ServiceLoader",
            "Set",
            "SortedMap",
            "SortedSet",
            "Spliterator",
            "Spliterators",
            "Stack",
            "StringJoiner",
            "StringTokenizer",
            "TimeZone",
            "Timer",
            "TimerTask",
            "TreeMap",
            "TreeSet",
            "UUID",
            "Vector",
            "WeakHashMap",
        ],
    ),
    (
        "java.util.concurrent",
        &[
            "BlockingDeque",
            "BlockingQueue",
            "Callable",
            "CompletableFuture",
            "CompletionException",
            "CompletionStage",
            "ConcurrentHashMap",
            "ConcurrentLinkedDeque",
            "ConcurrentLinkedQueue",
            "ConcurrentMap",
            "ConcurrentSkipListMap",
            "ConcurrentSkipListSet",
            "CopyOnWriteArrayList",
            "CopyOnWriteArraySet",
            "CountDownLatch",
            "CyclicBarrier",
            "Executor",
            "ExecutorService",
            "Executors",
            "ExecutionException",
            "ForkJoinPool",
            "ForkJoinTask",
            "Future",
            "LinkedBlockingDeque",
            "LinkedBlockingQueue",
            "Phaser",
            "RejectedExecutionException",
            "ScheduledExecutorService",
            "ScheduledFuture",
            "Semaphore",
            "ThreadFactory",
            "ThreadLocalRandom",
            "ThreadPoolExecutor",
            "TimeUnit",
            "TimeoutException",
        ],
    ),
    (
        "java.util.function",
        &[
            "BiConsumer",
            "BiFunction",
            "BiPredicate",
            "BinaryOperator",
            "BooleanSupplier",
            "Consumer",
            "DoubleFunction",
            "DoubleSupplier",
            "DoubleUnaryOperator",
            "Function",
            "IntBinaryOperator",
            "IntConsumer",
            "IntFunction",
            "IntPredicate",
            "IntSupplier",
            "IntUnaryOperator",
            "LongFunction",
            "LongSupplier",
            "LongUnaryOperator",
            "ObjIntConsumer",
            "Predicate",
            "Supplier",
            "ToDoubleFunction",
            "ToIntFunction",
            "ToLongFunction",
            "UnaryOperator",
        ],
    ),
    (
        "java.util.regex",
        &[
            "MatchResult",
            "Matcher",
            "Pattern",
            "PatternSyntaxException",
        ],
    ),
    (
        "java.util.stream",
        &[
            "Collector",
            "Collectors",
            "DoubleStream",
            "IntStream",
            "LongStream",
            "Stream",
            "StreamSupport",
        ],
    ),
];

/// Returns the index in [`JDK_GLOB_PACKAGES`] for `pkg`, if it is a tracked JDK package.
pub(crate) fn jdk_glob_package_index(pkg: &str) -> Option<usize> {
    JDK_GLOB_PACKAGES
        .iter()
        .position(|(candidate, _types)| *candidate == pkg)
}

/// Converts a dotted package name (`a.b.c`) into key form (`a/b/c`).
pub(crate) fn dotted_to_path(dotted: &str) -> String {
    dotted
        .split('.')
        .map(str::trim)
        .filter(|seg| !seg.is_empty())
        .collect::<Vec<_>>()
        .join("/")
}

/// Converts a fully qualified name (`a.b.Outer.Inner`) into a key (`a/b/Outer$Inner`).
///
/// Lowercase leading segments are the package; the first capitalized segment starts the
/// class nest. A name without capitalized segments treats its last segment as the class.
pub(crate) fn fqn_to_key(dotted: &str) -> String {
    let segs: Vec<&str> = dotted
        .split('.')
        .map(str::trim)
        .filter(|seg| !seg.is_empty())
        .collect();
    let class_start = segs
        .iter()
        .position(|seg| seg.starts_with(|ch: char| ch.is_ascii_uppercase()))
        .unwrap_or_else(|| segs.len().saturating_sub(1));
    let (pkg, classes) = segs.split_at(class_start.min(segs.len()));
    let class_part = classes.join("$");
    if pkg.is_empty() {
        class_part
    } else {
        format!("{}/{class_part}", pkg.join("/"))
    }
}

/// Converts a key (`a/b/Outer$Inner`) back into its dotted name (`a.b.Outer.Inner`).
pub(crate) fn key_to_dotted(key: &str) -> String {
    key.replace(['/', '$'], ".")
}

/// Strips generic arguments and array dimensions (`a/List<a/Foo>[]` to `a/List`) without allocating.
pub(crate) fn strip_generics_str(ty: &str) -> &str {
    ty.split(['<', '[']).next().unwrap_or(ty).trim()
}

/// Strips generic arguments and array dimensions (`a/List<a/Foo>[]` to `a/List`).
pub(crate) fn strip_generics(ty: &str) -> String {
    strip_generics_str(ty).to_owned()
}

/// Returns `true` if `name` reads like a class name (`CamelCase`, not `ALL_CAPS`).
fn is_camel_case(name: &str) -> bool {
    name.starts_with(|ch: char| ch.is_ascii_uppercase()) && name.chars().any(char::is_lowercase)
}

impl<'src> Lowerer<'src> {
    /// Returns `true` if `name` is a generic type parameter in scope.
    pub(crate) fn is_type_param(&self, name: &str) -> bool {
        self.call
            .as_ref()
            .is_some_and(|call| call.type_params.iter().any(|param| param == name))
            || self
                .frames
                .iter()
                .any(|frame| frame.type_params.iter().any(|param| param == name))
    }

    /// Returns `true` if `key` may be a class of this repository: a class declared in this
    /// file, or a type not declared here whose package shares this file's first three
    /// package segments (all of them for shorter packages).
    pub(crate) fn may_be_repo_class(&self, key: &str) -> bool {
        if let Some(members) = self.declared.get(key) {
            return members.is_class;
        }
        let own: Vec<&str> = self.package.split('/').take(3).collect();
        let theirs: Vec<&str> = key.split('/').collect();
        !self.package.is_empty()
            && theirs.len() > own.len()
            && theirs
                .iter()
                .zip(&own)
                .all(|(theirs_seg, own_seg)| theirs_seg == own_seg)
    }

    /// Records `key` as referenced so a synthetic alias import is emitted for it.
    pub(crate) fn use_key(&mut self, key: &str) {
        if !self.used.contains(key) {
            let _inserted = self.used.insert(key.to_owned());
        }
    }

    /// Returns the key of a type nested in an enclosing class or declared at top level.
    pub(crate) fn declared_key(&self, name: &str) -> Option<String> {
        if !self.declared_simple_names.contains(name) {
            return None;
        }
        for frame in self.frames.iter().rev() {
            let nested = format!("{}${name}", frame.key);
            if self
                .declared
                .get(&nested)
                .is_some_and(|members| !members.is_constant_body)
            {
                return Some(nested);
            }
        }
        let top = self.top_level_key(name);
        self.declared.contains_key(&top).then_some(top)
    }

    /// Returns `true` if `name` is a type that is declared, imported, or in `java.lang`.
    pub(crate) fn is_known_type(&self, name: &str) -> bool {
        self.is_type_param(name)
            || self.declared_key(name).is_some()
            || self.imports.contains_key(name)
            || JAVA_LANG.binary_search(&name).is_ok()
            || self.jdk_glob_package(name).is_some()
    }

    /// Returns the JDK package of an on-demand import (`import java.util.*;`) that has a
    /// public type named `name`, if exactly one such import does.
    pub(crate) fn jdk_glob_package(&self, name: &str) -> Option<&'static str> {
        if self.jdk_glob_imports.is_empty() {
            return None;
        }
        let mut found = None;
        for &pkg_idx in &self.jdk_glob_imports {
            if let Some(&(pkg, types)) = JDK_GLOB_PACKAGES.get(pkg_idx)
                && types.contains(&name)
            {
                if found.is_some() {
                    return None;
                }
                found = Some(pkg);
            }
        }
        found
    }

    /// Returns `true` if an identifier in expression position likely denotes a type.
    pub(crate) fn is_type_like(&self, name: &str) -> bool {
        self.is_known_type(name) || is_camel_case(name)
    }

    /// Resolves a simple type name to its key, following Java's scoping order.
    pub(crate) fn resolve_simple(&mut self, name: &str) -> String {
        if self.is_type_param(name) {
            return name.to_owned();
        }
        if let Some(key) = self.declared_key(name) {
            return key;
        }
        let key = self.imports.get(name).cloned().unwrap_or_else(|| {
            if JAVA_LANG.binary_search(&name).is_ok() {
                if self.package.is_empty() || is_core_java_lang(name) {
                    format!("java/lang/{name}")
                } else {
                    let pkg_key = self.top_level_key(name);
                    let _prev = self
                        .java_lang_fallbacks
                        .insert(pkg_key.clone(), name.to_owned());
                    pkg_key
                }
            } else if let Some(pkg) = self.jdk_glob_package(name) {
                format!("{}/{name}", pkg.replace('.', "/"))
            } else {
                self.top_level_key(name)
            }
        });
        self.use_key(&key);
        key
    }

    /// Resolves a dotted type reference (`Outer.Inner`, `java.util.Map.Entry`) to its key.
    pub(crate) fn resolve_dotted(&mut self, segs: &[&str]) -> String {
        let Some((first, rest)) = segs.split_first() else {
            return String::new();
        };
        if rest.is_empty() {
            return self.resolve_simple(first);
        }
        let mut key = if self.is_known_type(first) || is_camel_case(first) {
            let base = self.resolve_simple(first);
            rest.iter().fold(base, |acc, seg| format!("{acc}${seg}"))
        } else {
            fqn_to_key(&segs.join("."))
        };
        if key.is_empty() {
            key = segs.join("/");
        }
        self.use_key(&key);
        key
    }

    /// Collects the class types named inside the type arguments of `node`
    /// (`CodeBlock` for `Map<String, List<CodeBlock>>`), skipping type parameters in scope.
    pub(crate) fn type_arg_components(&mut self, node: AstNode<'_>, out: &mut Vec<String>) {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.type_arguments {
            for_each_named_child(node, |arg| self.type_arg_leaf(arg, out));
        } else if kind == ks.generic_type
            || kind == ks.array_type
            || kind == ks.wildcard
            || kind == ks.annotated_type
        {
            for_each_named_child(node, |child| self.type_arg_components(child, out));
        } else {
            // Other type nodes have no nested type arguments.
        }
    }

    /// Records one type argument and recurses into its own type arguments.
    fn type_arg_leaf(&mut self, arg: AstNode<'_>, out: &mut Vec<String>) {
        let ks = kinds();
        let kind = arg.kind_id();
        if kind == ks.type_identifier || kind == ks.scoped_type_identifier {
            if !self.is_type_param(self.text(arg)) {
                let ty = self.type_str(arg);
                if !out.contains(&ty) {
                    out.push(ty);
                }
            }
        } else if kind == ks.generic_type {
            if let Some(base) = arg.named_child(0) {
                self.type_arg_leaf(base, out);
            }
            self.type_arg_components(arg, out);
        } else if kind == ks.array_type {
            if let Some(elem) = arg.child_by_field_id(fields().element) {
                self.type_arg_leaf(elem, out);
            }
        } else if kind == ks.wildcard || kind == ks.annotated_type {
            for_each_named_child(arg, |child| self.type_arg_leaf(child, out));
        } else {
            // Primitive or other non-reference type argument.
        }
    }

    /// Lowers a type node into its canonical type string (generic arguments included).
    pub(crate) fn type_str(&mut self, node: AstNode<'_>) -> String {
        let ks = kinds();
        let kind = node.kind_id();
        if kind == ks.type_identifier || kind == ks.identifier {
            let name = self.text(node);
            self.resolve_simple(name)
        } else if kind == ks.scoped_type_identifier || kind == ks.scoped_identifier {
            let mut segs = Vec::new();
            self.scoped_segments(node, &mut segs);
            self.resolve_dotted(&segs)
        } else if kind == ks.generic_type {
            let mut base = String::new();
            let mut args = Vec::new();
            for_each_named_child(node, |child| {
                if child.kind_id() == ks.type_arguments {
                    for_each_named_child(child, |arg| {
                        args.push(self.type_str(arg));
                    });
                } else if base.is_empty() {
                    base = self.type_str(child);
                } else {
                    // Annotations on the generic type carry no type information.
                }
            });
            if args.is_empty() {
                base
            } else {
                format!("{base}<{}>", args.join(", "))
            }
        } else if kind == ks.array_type {
            let fs = fields();
            let (elem_node, dims_node) = two_fields(node, fs.element, fs.dimensions);
            if let Some(elem) = elem_node {
                // `T[][]` is one `array_type` whose `dimensions` holds every `[]`.
                let depth = dims_node.map_or(1, |dims| self.text(dims).matches('[').count().max(1));
                format!("{}{}", self.type_str(elem), "[]".repeat(depth))
            } else {
                self.text(node).to_owned()
            }
        } else if kind == ks.wildcard || kind == ks.annotated_type {
            let mut inner = None;
            for_each_named_child(node, |child| {
                let child_kind = child.kind_id();
                if child_kind != ks.annotation
                    && child_kind != ks.marker_annotation
                    && child_kind != ks.super_kw
                {
                    inner = Some(child);
                }
            });
            inner.map_or_else(|| "?".to_owned(), |child| self.type_str(child))
        } else {
            self.text(node).split_whitespace().collect()
        }
    }

    /// Collects the identifier segments of a scoped type, skipping generics and annotations.
    pub(crate) fn scoped_segments(&self, node: AstNode<'_>, out: &mut Vec<&'src str>) {
        let ks = kinds();
        for_each_named_child(node, |child| {
            let kind = child.kind_id();
            if kind == ks.type_identifier || kind == ks.identifier {
                out.push(self.text(child));
            } else if kind == ks.scoped_type_identifier || kind == ks.scoped_identifier {
                self.scoped_segments(child, out);
            } else if kind == ks.generic_type {
                if let Some(base) = child.named_child(0) {
                    let base_kind = base.kind_id();
                    if base_kind == ks.type_identifier || base_kind == ks.identifier {
                        out.push(self.text(base));
                    } else {
                        self.scoped_segments(base, out);
                    }
                }
            } else {
                // Annotations and other trivia carry no path segment.
            }
        });
    }
}
