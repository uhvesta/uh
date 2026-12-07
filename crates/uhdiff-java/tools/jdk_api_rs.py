"""Wraps the dump of GenJdkApi.java as crates/uhdiff-java/src/jdk_api.rs.

Usage (from crates/uhdiff-java, with the `java` of the JDK to describe on the PATH):

    java tools/GenJdkApi.java > /tmp/jdk_api.txt
    python3 tools/jdk_api_rs.py /tmp/jdk_api.txt > src/jdk_api.rs

The dump is embedded verbatim as one string constant; the header below is the module
documentation of the generated file, so edit it here, never there.
"""

import sys

src = open(sys.argv[1]).read()
# The dump goes into a plain string literal: it may hold neither quotes nor escapes.
assert '"' not in src and "\\" not in src
jdk = src.split("\n", 1)[0].removeprefix("#jdk ").strip()
assert jdk.isdigit(), "the dump starts with `#jdk <feature version>`"
head = f"""//! The public API of the JDK's most used packages, as data: every public and protected type,
//! its supertypes, methods (with generic signatures) and fields. Read through [`crate::jdk`].
//!
//! GENERATED from JDK {jdk}; do not edit by hand. To regenerate, with the `java` of a JDK {jdk} (or
//! of the newer release the table should describe) on the `PATH`:
//!
//! ```text
//! cd crates/uhdiff-java
//! java tools/GenJdkApi.java > /tmp/jdk_api.txt
//! python3 tools/jdk_api_rs.py /tmp/jdk_api.txt > src/jdk_api.rs
//! ```
//!
//! The first line of the table names the feature version of the JDK that ran the generator
//! (`jdk::tests::table_is_sorted_unique_and_true_to_the_jdk` pins it), the second every
//! package listed in full; then one line per type, sorted by key:
//!
//! ```text
//! key|flags|type params|supertypes|methods|fields
//! ```
//!
//! - `key`: `java/util/Map$Entry`.
//! - `flags`: `c` class, `i` interface, `e` enum, `a` annotation or `r` record; then any of
//!   `f` final, `b` abstract, `h` hidden (not public API: a supertype kept so that inherited
//!   members resolve), and `=name` for a functional interface's single abstract method.
//! - `type params`: `T:bound,U` (no bound when it is `java/lang/Object`).
//! - `supertypes`: `;`-separated, with type arguments, superclass first.
//! - `methods`: space-separated `[flags:]name[<T:bound,..>](param;param;..)ret`, with flags
//!   `s` static, `v` varargs, `a` abstract, `p` protected.
//! - `fields`: space-separated `[s:]name:type`.
//!
//! Types are keys with type arguments (`java/util/List<T>`), arrays `T[]`, and a wildcard is
//! written as its bound (`?` when it has none).

/// The table (see the module documentation for its format).
pub(crate) const JDK_API: &str = \""""
sys.stdout.write(head + src + '";\n')
