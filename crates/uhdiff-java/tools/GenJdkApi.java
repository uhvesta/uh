import java.lang.reflect.*;
import java.net.URI;
import java.nio.file.*;
import java.util.*;
import java.util.stream.*;

/**
 * Dumps the public API of the running JDK for uh's Java adapter (crates/uhdiff-java/src/jdk_api.rs).
 *
 * Usage (from crates/uhdiff-java): java tools/GenJdkApi.java > /tmp/jdk_api.txt, then
 *        python3 tools/jdk_api_rs.py /tmp/jdk_api.txt > src/jdk_api.rs
 *
 * One line per type, fields separated by '|':
 *   key | flags | type params | supertypes | methods | fields
 * preceded by "#jdk <feature version>" and "#packages <every package listed in full>": a type of
 * another package is present only as a supertype of a listed one (its own line is complete,
 * its package's list is not).
 * key         java/util/Map$Entry
 * flags       c class, i interface, e enum, a annotation, r record; then any of
 *             f final, b abstract, h hidden (not public API: a non-exported supertype kept so
 *             inherited members resolve), and "=name" for a functional interface's single
 *             abstract method.
 * type params T:bound,U   (bound omitted when java/lang/Object)
 * supertypes  ';'-separated generic supertypes, superclass first
 * methods     ' '-separated: [flags:]name[<T:bound,..>](param;param;..)ret  with flags
 *             s static, v varargs, a abstract, p protected
 * fields      ' '-separated: [s]name:type  (public and protected)
 * Types are written as keys with type arguments (java/util/List<T>), arrays as T[], a
 * wildcard as its bound ("?" when unbounded).
 */
public class GenJdkApi {
    static final String[] MODULE_PREFIXES = {"java.", "jdk.httpserver", "jdk.compiler", "jdk.net", "jdk.jfr"};
    static final String[] PACKAGE_PREFIXES = {"java/", "javax/", "org/w3c/dom", "org/xml/sax", "org/ietf/jgss",
        "com/sun/net/httpserver", "com/sun/source", "jdk/jfr", "jdk/net"};

    /** Exported JDK packages left out (rarely extended or chained on; their types are "unknown"). */
    static final String[] DROPPED = {"javax/swing/plaf", "javax/swing/text/html", "javax/swing/text/rtf",
        "javax/swing/colorchooser", "javax/print", "javax/management", "javax/naming", "javax/sound", "javax/imageio",
        "javax/accessibility", "java/rmi", "javax/rmi", "javax/sql/rowset", "java/beans/beancontext",
        "com/sun/source/doctree", "javax/xml/crypto", "java/lang/foreign", "java/lang/constant", "java/lang/classfile",
        "javax/smartcardio", "javax/security", "java/awt/dnd", "java/awt/im", "java/awt/print", "java/awt/datatransfer",
        "java/awt/desktop", "java/awt/font", "java/awt/color", "java/awt/image/renderable", "org/ietf/jgss", "java/applet",
        "javax/xml/transform", "javax/xml/validation", "javax/xml/xpath", "javax/xml/datatype", "javax/xml/catalog",
        "javax/xml/stream", "org/w3c/dom/bootstrap", "org/w3c/dom/events", "org/w3c/dom/ls", "org/w3c/dom/ranges",
        "org/w3c/dom/traversal", "org/w3c/dom/views", "org/xml/sax", "java/security/cert", "java/security/spec",
        "java/security/interfaces", "javax/crypto", "java/lang/invoke", "java/lang/module", "java/lang/instrument",
        "java/lang/management", "java/lang/runtime", "java/nio/channels/spi", "java/nio/charset/spi", "java/nio/file/spi",
        "java/time/chrono", "java/time/zone", "java/util/spi", "java/text/spi", "java/net/spi", "javax/script",
        "javax/transaction", "java/util/prefs", "java/util/jar", "java/util/zip", "jdk/jfr", "jdk/net", "javax/tools",
        "javax/net", "java/security/acl"};

    static final Map<String, Class<?>> types = new TreeMap<>();
    static final Set<String> packages = new TreeSet<>();
    static final Set<String> exported = new HashSet<>();

    public static void main(String[] args) throws Exception {
        FileSystem jrt = FileSystems.getFileSystem(URI.create("jrt:/"));
        List<String> names = new ArrayList<>();
        try (DirectoryStream<Path> mods = Files.newDirectoryStream(jrt.getPath("/modules"))) {
            for (Path mod : mods) {
                String modName = mod.getFileName().toString();
                if (Arrays.stream(MODULE_PREFIXES).noneMatch(modName::startsWith)) continue;
                Optional<Module> module = ModuleLayer.boot().findModule(modName);
                if (module.isEmpty()) continue;
                Set<String> exports = module.get().getDescriptor().exports().stream()
                    .filter(e -> !e.isQualified()).map(e -> e.source().replace('.', '/')).collect(Collectors.toSet());
                try (Stream<Path> walk = Files.walk(mod)) {
                    walk.filter(p -> p.toString().endsWith(".class")).forEach(p -> {
                        String rel = mod.relativize(p).toString();
                        String cls = rel.substring(0, rel.length() - 6);
                        int slash = cls.lastIndexOf('/');
                        if (slash < 0) return;
                        String pkg = cls.substring(0, slash);
                        if (!exports.contains(pkg)) return;
                        if (Arrays.stream(PACKAGE_PREFIXES).noneMatch(pkg::startsWith)) return;
                        if (Arrays.stream(DROPPED).anyMatch(d -> pkg.equals(d) || pkg.startsWith(d + "/"))) return;
                        names.add(cls.replace('/', '.'));
                    });
                }
            }
        }
        ClassLoader loader = ClassLoader.getPlatformClassLoader();
        Deque<Class<?>> pending = new ArrayDeque<>();
        for (String name : names) {
            Class<?> cls;
            try { cls = Class.forName(name, false, loader); } catch (Throwable t) { continue; }
            if (!isApi(cls)) continue;
            exported.add(key(cls));
            packages.add(key(cls).substring(0, key(cls).lastIndexOf('/')));
            pending.add(cls);
        }
        while (!pending.isEmpty()) {
            Class<?> cls = pending.poll();
            if (types.putIfAbsent(key(cls), cls) != null) continue;
            if (cls.getSuperclass() != null) pending.add(cls.getSuperclass());
            pending.addAll(Arrays.asList(cls.getInterfaces()));
        }
        StringBuilder out = new StringBuilder();
        out.append("#jdk ").append(Runtime.version().feature()).append('\n');
        out.append("#packages ").append(String.join(" ", packages)).append('\n');
        for (Map.Entry<String, Class<?>> entry : types.entrySet()) {
            line(out, entry.getKey(), entry.getValue());
        }
        System.out.print(out);
    }

    /** Public or protected, and so are all its enclosing classes; not anonymous or local. */
    static boolean isApi(Class<?> cls) {
        for (Class<?> c = cls; c != null; c = c.getEnclosingClass()) {
            int m = c.getModifiers();
            if (!(Modifier.isPublic(m) || Modifier.isProtected(m))) return false;
            if (c.isAnonymousClass() || c.isLocalClass()) return false;
        }
        return true;
    }

    static String key(Class<?> cls) {
        return cls.getName().replace('.', '/');
    }

    static void line(StringBuilder out, String key, Class<?> cls) {
        int mods = cls.getModifiers();
        out.append(key).append('|');
        out.append(cls.isAnnotation() ? 'a' : cls.isInterface() ? 'i' : cls.isEnum() ? 'e' : cls.isRecord() ? 'r' : 'c');
        if (Modifier.isFinal(mods)) out.append('f');
        if (Modifier.isAbstract(mods) && !cls.isInterface()) out.append('b');
        if (!isApi(cls)) out.append('h');
        String sam = cls.isInterface() && !cls.isAnnotation() ? sam(cls) : null;
        if (sam != null) out.append('=').append(sam);
        out.append('|');
        out.append(typeParams(cls.getTypeParameters()));
        out.append('|');
        List<String> supers = new ArrayList<>();
        if (cls.getGenericSuperclass() != null && cls.getSuperclass() != Object.class) supers.add(type(cls.getGenericSuperclass()));
        for (Type iface : cls.getGenericInterfaces()) supers.add(type(iface));
        out.append(String.join(";", supers));
        out.append('|');
        TreeSet<String> methods = new TreeSet<>();
        for (Method m : cls.getDeclaredMethods()) {
            int mm = m.getModifiers();
            if (m.isSynthetic() || m.isBridge()) continue;
            if (!(Modifier.isPublic(mm) || Modifier.isProtected(mm))) continue;
            StringBuilder sig = new StringBuilder();
            StringBuilder flags = new StringBuilder();
            if (Modifier.isStatic(mm)) flags.append('s');
            if (m.isVarArgs()) flags.append('v');
            if (Modifier.isAbstract(mm)) flags.append('a');
            if (Modifier.isProtected(mm)) flags.append('p');
            if (flags.length() > 0) sig.append(flags).append(':');
            sig.append(m.getName());
            if (m.getTypeParameters().length > 0) sig.append('<').append(typeParams(m.getTypeParameters())).append('>');
            sig.append('(');
            sig.append(Arrays.stream(m.getGenericParameterTypes()).map(GenJdkApi::type).collect(Collectors.joining(";")));
            sig.append(')').append(type(m.getGenericReturnType()));
            methods.add(sig.toString());
        }
        // Sort by name then arity then text, deterministically.
        List<String> sorted = new ArrayList<>(methods);
        sorted.sort(Comparator.comparing(GenJdkApi::methodName).thenComparing(s -> s));
        out.append(String.join(" ", sorted));
        out.append('|');
        TreeSet<String> fields = new TreeSet<>();
        for (Field f : cls.getDeclaredFields()) {
            int fm = f.getModifiers();
            if (f.isSynthetic()) continue;
            if (!(Modifier.isPublic(fm) || Modifier.isProtected(fm))) continue;
            fields.add((Modifier.isStatic(fm) ? "s:" : "") + f.getName() + ":" + type(f.getGenericType()));
        }
        out.append(String.join(" ", fields));
        out.append('\n');
    }

    static String methodName(String sig) {
        int colon = sig.indexOf(':');
        boolean flagged = colon > 0 && sig.substring(0, colon).chars().allMatch(c -> "svap".indexOf(c) >= 0);
        String rest = flagged ? sig.substring(colon + 1) : sig;
        int end = rest.indexOf('(');
        int lt = rest.indexOf('<');
        return rest.substring(0, lt >= 0 && lt < end ? lt : end);
    }

    /** The single abstract method of a functional interface (JLS 9.8), or null. */
    static String sam(Class<?> iface) {
        Set<String> seen = new HashSet<>();
        String found = null;
        for (Method m : iface.getMethods()) {
            if (!Modifier.isAbstract(m.getModifiers())) continue;
            if (isObjectMethod(m)) continue;
            String sig = m.getName() + Arrays.toString(m.getParameterTypes());
            if (!seen.add(sig)) continue;
            if (found != null && !found.equals(m.getName())) return null;
            if (found != null) {
                // Two abstract methods of one name with different erased parameters (a generic
                // override counts once only when the erasures agree): not functional.
                return null;
            }
            found = m.getName();
        }
        return found;
    }

    static boolean isObjectMethod(Method m) {
        try {
            Method o = Object.class.getMethod(m.getName(), m.getParameterTypes());
            return Modifier.isPublic(o.getModifiers());
        } catch (NoSuchMethodException e) {
            return false;
        }
    }

    static String typeParams(TypeVariable<?>[] vars) {
        List<String> parts = new ArrayList<>();
        for (TypeVariable<?> var : vars) {
            Type[] bounds = var.getBounds();
            String bound = bounds.length > 0 && bounds[0] != Object.class ? ":" + type(bounds[0]) : "";
            parts.add(var.getName() + bound);
        }
        return String.join(",", parts);
    }

    static String type(Type t) {
        if (t instanceof Class<?> c) {
            if (c.isArray()) return type(c.getComponentType()) + "[]";
            return c.isPrimitive() ? c.getName() : key(c);
        }
        if (t instanceof ParameterizedType p) {
            String raw = type(p.getRawType());
            return raw + "<" + Arrays.stream(p.getActualTypeArguments()).map(GenJdkApi::type).collect(Collectors.joining(",")) + ">";
        }
        if (t instanceof GenericArrayType g) return type(g.getGenericComponentType()) + "[]";
        if (t instanceof TypeVariable<?> v) return v.getName();
        if (t instanceof WildcardType w) {
            if (w.getLowerBounds().length > 0) return type(w.getLowerBounds()[0]);
            Type[] upper = w.getUpperBounds();
            if (upper.length > 0 && upper[0] != Object.class) return type(upper[0]);
            return "?";
        }
        return "?";
    }
}
