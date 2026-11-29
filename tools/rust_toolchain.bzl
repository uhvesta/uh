"""Register the Bazel Rust toolchain directly from `Cargo.toml` (`[workspace.package]`).

`Cargo.toml` is the single source of truth for `edition` and `rust-version`;
nothing is duplicated in `MODULE.bazel` or crate `BUILD.bazel` files.
"""

# buildifier: disable=bzl-visibility
load("@rules_rust//rust/private:repositories.bzl", "rust_register_toolchains")
load("@toml.bzl//toml:toml.bzl", "decode")

# Host Rust/rustfmt toolchains registered with Bazel toolchain resolution.
# Bazel lazily fetches only the repo matching the current exec platform.
_HOST_TOOLCHAIN_TRIPLES = {
    "x86_64-apple-darwin": "rust_darwin_amd64",
    "aarch64-apple-darwin": "rust_darwin_arm64",
    "x86_64-unknown-linux-gnu": "rust_linux_amd64",
    "aarch64-unknown-linux-gnu": "rust_linux_arm64",
}

# Cross-compilation targets matching //bazel/platforms. The musl toolchains
# require @llvm//constraints/libc:musl so they never match glibc platforms.
# The glibc toolchains leave libc unconstrained so they also serve
# @platforms//host on Linux (exec-configuration builds such as proc-macros).
# Registration order in MODULE.bazel makes musl win for musl platforms.
_CROSS_TARGETS = {
    "aarch64-apple-darwin": ["@platforms//os:macos", "@platforms//cpu:aarch64"],
    "x86_64-apple-darwin": ["@platforms//os:macos", "@platforms//cpu:x86_64"],
    "aarch64-unknown-linux-gnu": ["@platforms//os:linux", "@platforms//cpu:aarch64"],
    "aarch64-unknown-linux-musl": ["@platforms//os:linux", "@platforms//cpu:aarch64", "@llvm//constraints/libc:musl"],
    "x86_64-unknown-linux-gnu": ["@platforms//os:linux", "@platforms//cpu:x86_64"],
    "x86_64-unknown-linux-musl": ["@platforms//os:linux", "@platforms//cpu:x86_64", "@llvm//constraints/libc:musl"],
}

def _parse_workspace_package_fields(cargo_toml):
    """Extracts `edition` and `rust-version` from `[workspace.package]` in `Cargo.toml`."""
    pkg = decode(cargo_toml).get("workspace", {}).get("package", {})
    edition = pkg.get("edition")
    rust_version = pkg.get("rust-version")
    if not edition or not rust_version:
        fail("Cargo.toml [workspace.package] must define both `edition` and `rust-version`")
    return edition, rust_version

def _rust_from_cargo_impl(module_ctx):
    edition, rust_version = _parse_workspace_package_fields(
        module_ctx.read(Label("//:Cargo.toml")),
    )
    rust_register_toolchains(
        hub_name = "rust_toolchains",
        edition = edition,
        versions = [rust_version],
        toolchain_triples = _HOST_TOOLCHAIN_TRIPLES,
        extra_target_triples = _CROSS_TARGETS,
        rustfmt_toolchain_triples = _HOST_TOOLCHAIN_TRIPLES,
    )
    return module_ctx.extension_metadata(reproducible = True)

rust_from_cargo = module_extension(
    implementation = _rust_from_cargo_impl,
)
