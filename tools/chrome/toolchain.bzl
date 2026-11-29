"""Bazel toolchain rules for hermetic `chrome-headless-shell`."""

ChromeInfo = provider(
    doc = "Resolved `chrome-headless-shell` executable and supporting runtime files.",
    fields = {
        "binary": "The `chrome-headless-shell` executable File.",
        "files": "Depset of all files needed to run `chrome-headless-shell`.",
    },
)

def _chrome_toolchain_impl(ctx):
    return [
        platform_common.ToolchainInfo(
            chrome = ChromeInfo(
                binary = ctx.file.binary,
                files = depset(ctx.files.files),
            ),
        ),
    ]

chrome_toolchain = rule(
    implementation = _chrome_toolchain_impl,
    attrs = {
        "binary": attr.label(
            allow_single_file = True,
            executable = True,
            cfg = "exec",
            mandatory = True,
        ),
        "files": attr.label(
            allow_files = True,
            mandatory = True,
        ),
    },
)

def _current_chrome_toolchain_impl(ctx):
    chrome = ctx.toolchains["//tools/chrome:toolchain_type"].chrome
    return [
        DefaultInfo(
            files = depset([chrome.binary]),
            runfiles = ctx.runfiles(
                files = [chrome.binary],
                transitive_files = chrome.files,
            ),
        ),
        platform_common.TemplateVariableInfo({
            "CHROME_BIN": chrome.binary.short_path,
        }),
    ]

current_chrome_toolchain = rule(
    implementation = _current_chrome_toolchain_impl,
    toolchains = ["//tools/chrome:toolchain_type"],
)
