//! Unified global configuration (`~/.config/uhdiff/config.toml`) and `uhdiff config` CLI.
//!
//! Older installs wrote `config.json` / `settings.json`; those are still read when no
//! `config.toml` exists, and the next save writes TOML.

#![expect(
    clippy::exhaustive_enums,
    clippy::exhaustive_structs,
    clippy::module_name_repetitions,
    reason = "internal workspace config types shared with uhdiff CLI"
)]

use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process;

use serde::de::DeserializeOwned;
use serde::{Deserialize, Serialize};

/// Unified persistent `uhdiff` configuration stored on disk.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GlobalConfig {
    /// Preferred GitHub CLI login when multiple accounts are authenticated.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub default_gh_account: Option<String>,
    /// Preferred UI color theme (`"light"`, `"dark"`, or `"auto"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub theme: Option<String>,
    /// Override directory for cached cloned repositories.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub repo_cache_dir: Option<PathBuf>,
    /// Whether the on-disk incremental cache is enabled (defaults to `true`).
    #[serde(default = "default_true", skip_serializing_if = "is_true")]
    pub parse_cache_enabled: bool,
    /// Override directory for the on-disk incremental cache.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub parse_cache_dir: Option<PathBuf>,
    /// Progress bar display override (`None` = auto on TTY, `Some(false)` disables).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub progress: Option<bool>,
}

impl Default for GlobalConfig {
    fn default() -> Self {
        Self {
            default_gh_account: None,
            theme: None,
            repo_cache_dir: None,
            parse_cache_enabled: true,
            parse_cache_dir: None,
            progress: None,
        }
    }
}

/// CLI arguments for `uhdiff config`.
#[derive(Debug, Clone, clap::Args)]
pub struct ConfigArgs {
    /// Override path to the config file (defaults to `$UHDIFF_CONFIG` or `~/.config/uhdiff/config.toml`).
    #[arg(long, global = true)]
    pub config: Option<PathBuf>,
    /// Configuration subcommand to execute.
    #[command(subcommand)]
    pub action: ConfigAction,
}

/// Subcommands for `uhdiff config`.
#[derive(Debug, Clone, PartialEq, Eq, clap::Subcommand)]
pub enum ConfigAction {
    /// Print the resolved config file path.
    Path,
    /// List all configuration keys and their effective values.
    List,
    /// Print the value of a single configuration key.
    Get {
        /// Configuration key name.
        key: String,
    },
    /// Set a configuration key to a new value and save.
    Set {
        /// Configuration key name.
        key: String,
        /// New value for the key.
        value: String,
    },
    /// Reset a configuration key to its default value and save.
    Unset {
        /// Configuration key name.
        key: String,
    },
}

/// File name of the global config inside the `uhdiff` config directory.
const CONFIG_FILE_NAME: &str = "config.toml";

/// Older config file names, tried in order when `config.toml` does not exist yet.
const LEGACY_FILE_NAMES: [&str; 2] = ["config.json", "settings.json"];

/// Serde default for booleans enabled by default.
const fn default_true() -> bool {
    true
}

/// Serde predicate that skips serializing `true` booleans.
#[expect(
    clippy::trivially_copy_pass_by_ref,
    reason = "serde skip_serializing_if requires &bool"
)]
const fn is_true(value: &bool) -> bool {
    *value
}

/// Resolves the global config path from an optional override, `UHDIFF_CONFIG`,
/// `XDG_CONFIG_HOME`, or `HOME`.
///
/// # Errors
///
/// Returns [`io::ErrorKind::NotFound`] if no override, `UHDIFF_CONFIG`, `XDG_CONFIG_HOME`, or `HOME` is set.
pub fn resolve_config_path(override_path: Option<&Path>) -> io::Result<PathBuf> {
    if let Some(custom) = override_path {
        return Ok(custom.to_path_buf());
    }
    if let Some(env_path) = env::var_os("UHDIFF_CONFIG")
        && !env_path.is_empty()
    {
        return Ok(PathBuf::from(env_path));
    }
    if let Some(xdg) = env::var_os("XDG_CONFIG_HOME")
        && !xdg.is_empty()
    {
        return Ok(PathBuf::from(xdg).join("uhdiff").join(CONFIG_FILE_NAME));
    }
    let home = env::var_os("HOME")
        .filter(|val| !val.is_empty())
        .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "HOME is not set"))?;
    Ok(PathBuf::from(home)
        .join(".config")
        .join("uhdiff")
        .join(CONFIG_FILE_NAME))
}

/// Resolves the base `uhdiff` cache directory from `XDG_CACHE_HOME` or `HOME`.
fn resolve_base_cache_dir() -> io::Result<PathBuf> {
    if let Some(xdg) = env::var_os("XDG_CACHE_HOME")
        && !xdg.is_empty()
    {
        return Ok(PathBuf::from(xdg).join("uhdiff"));
    }
    let home = env::var_os("HOME")
        .filter(|val| !val.is_empty())
        .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "HOME is not set"))?;
    Ok(PathBuf::from(home).join(".cache").join("uhdiff"))
}

/// Returns the effective repository cache directory from `cfg` or the default cache path.
#[cfg(test)]
pub(crate) fn default_repo_cache_dir(cfg: &GlobalConfig) -> io::Result<PathBuf> {
    if let Some(dir) = &cfg.repo_cache_dir {
        return Ok(dir.clone());
    }
    Ok(resolve_base_cache_dir()?.join("repos"))
}

/// Returns the effective parse cache directory from `cfg` or the default cache path.
///
/// # Errors
///
/// Returns an error if neither `parse_cache_dir`, `XDG_CACHE_HOME`, nor `HOME` is set.
pub fn default_parse_cache_dir(cfg: &GlobalConfig) -> io::Result<PathBuf> {
    if let Some(dir) = &cfg.parse_cache_dir {
        return Ok(dir.clone());
    }
    Ok(resolve_base_cache_dir()?.join("parse"))
}

/// Returns `true` when `path` has a `.json` extension (an explicit `--config x.json` override).
fn is_json_path(path: &Path) -> bool {
    path.extension().is_some_and(|ext| ext == "json")
}

/// Parses `raw` as JSON or TOML depending on the extension of `path`.
pub(crate) fn parse_config_text<T>(path: &Path, raw: &str) -> io::Result<T>
where
    T: DeserializeOwned,
{
    let parsed = if is_json_path(path) {
        serde_json::from_str(raw).map_err(|err| err.to_string())
    } else {
        toml::from_str(raw).map_err(|err| err.to_string())
    };
    parsed.map_err(|err| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("invalid config at '{}': {err}", path.display()),
        )
    })
}

/// Reads and parses the config at `path`. When `path` is the default `config.toml` and is
/// missing, falls back to a sibling `config.json`, then `settings.json`. Returns `None` if
/// none of them exist.
pub(crate) fn read_config_file<T>(path: &Path) -> io::Result<Option<T>>
where
    T: DeserializeOwned,
{
    match fs::read_to_string(path) {
        Ok(raw) => parse_config_text(path, &raw).map(Some),
        Err(err) if err.kind() == io::ErrorKind::NotFound => {
            if path.file_name().is_none_or(|name| name != CONFIG_FILE_NAME) {
                return Ok(None);
            }
            for legacy_name in LEGACY_FILE_NAMES {
                let legacy = path.with_file_name(legacy_name);
                match fs::read_to_string(&legacy) {
                    Ok(raw) => return parse_config_text(&legacy, &raw).map(Some),
                    Err(legacy_err) if legacy_err.kind() == io::ErrorKind::NotFound => {}
                    Err(legacy_err) => return Err(legacy_err),
                }
            }
            Ok(None)
        }
        Err(err) => Err(err),
    }
}

/// Loads [`GlobalConfig`] from `path`, or the defaults if no config file exists.
///
/// # Errors
///
/// Returns an error if reading or parsing an existing config file fails.
pub fn load_config(path: &Path) -> io::Result<GlobalConfig> {
    Ok(read_config_file(path)?.unwrap_or_default())
}

/// Builds a temporary sibling path next to `path` for atomic writes.
fn temp_sibling_path(path: &Path) -> PathBuf {
    let mut name = path
        .file_name()
        .map_or_else(|| OsString::from(CONFIG_FILE_NAME), OsStr::to_os_string);
    name.push(format!(".tmp.{}", process::id()));
    path.with_file_name(name)
}

/// Atomically writes `value` to `path` (TOML, or JSON for a `.json` path), creating parent
/// directories as needed.
pub(crate) fn write_config_file<T>(path: &Path, value: &T) -> io::Result<()>
where
    T: Serialize,
{
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)?;
    }
    let mut text = if is_json_path(path) {
        serde_json::to_string_pretty(value).map_err(io::Error::other)?
    } else {
        toml::to_string_pretty(value).map_err(io::Error::other)?
    };
    if !text.ends_with('\n') {
        text.push('\n');
    }
    let tmp = temp_sibling_path(path);
    fs::write(&tmp, text)?;
    fs::rename(&tmp, path)?;
    Ok(())
}

/// Keys owned by [`GlobalConfig`]; everything else in the file (such as `ui_settings`,
/// which the review UI writes) is left alone when saving.
const GLOBAL_CONFIG_KEYS: [&str; 6] = [
    "default_gh_account",
    "theme",
    "repo_cache_dir",
    "parse_cache_enabled",
    "parse_cache_dir",
    "progress",
];

/// Persists [`GlobalConfig`] atomically to `path`, creating parent directories as needed.
/// Keys that `GlobalConfig` doesn't own are preserved.
pub(crate) fn save_config(path: &Path, cfg: &GlobalConfig) -> io::Result<()> {
    let mut table: toml::Table = read_config_file(path)?.unwrap_or_default();
    for key in GLOBAL_CONFIG_KEYS {
        drop(table.remove(key));
    }
    let owned = toml::Table::try_from(cfg).map_err(io::Error::other)?;
    table.extend(owned);
    write_config_file(path, &table)
}

/// Looks up the string value of `key` in `cfg`.
pub(crate) fn get_key(cfg: &GlobalConfig, key: &str) -> Result<Option<String>, String> {
    match key {
        "default_gh_account" => Ok(cfg.default_gh_account.clone()),
        "theme" => Ok(cfg.theme.clone()),
        "repo_cache_dir" => Ok(cfg
            .repo_cache_dir
            .as_ref()
            .map(|dir| dir.display().to_string())),
        "parse_cache_enabled" => Ok(Some(cfg.parse_cache_enabled.to_string())),
        "parse_cache_dir" => Ok(cfg
            .parse_cache_dir
            .as_ref()
            .map(|dir| dir.display().to_string())),
        "progress" => Ok(cfg.progress.map(|val| val.to_string())),
        _ => Err(format!("unknown config key '{key}'")),
    }
}

/// Validates and updates `key` in `cfg` to `value`.
pub(crate) fn set_key(cfg: &mut GlobalConfig, key: &str, value: &str) -> Result<(), String> {
    match key {
        "default_gh_account" => {
            if value.trim().is_empty() {
                return Err(
                    "invalid value for 'default_gh_account': must be non-empty (use 'unset' to clear)"
                        .to_owned(),
                );
            }
            cfg.default_gh_account = Some(value.to_owned());
            Ok(())
        }
        "theme" => match value {
            "light" | "dark" | "auto" => {
                cfg.theme = Some(value.to_owned());
                Ok(())
            }
            _ => Err(format!(
                "invalid value '{value}' for 'theme': expected 'light', 'dark', or 'auto'"
            )),
        },
        "repo_cache_dir" => {
            if value.trim().is_empty() {
                return Err(
                    "invalid value for 'repo_cache_dir': must be a non-empty path (use 'unset' to clear)"
                        .to_owned(),
                );
            }
            cfg.repo_cache_dir = Some(PathBuf::from(value));
            Ok(())
        }
        "parse_cache_enabled" => match value {
            "true" => {
                cfg.parse_cache_enabled = true;
                Ok(())
            }
            "false" => {
                cfg.parse_cache_enabled = false;
                Ok(())
            }
            _ => Err(format!(
                "invalid value '{value}' for 'parse_cache_enabled': expected 'true' or 'false'"
            )),
        },
        "parse_cache_dir" => {
            if value.trim().is_empty() {
                return Err(
                    "invalid value for 'parse_cache_dir': must be a non-empty path (use 'unset' to clear)"
                        .to_owned(),
                );
            }
            cfg.parse_cache_dir = Some(PathBuf::from(value));
            Ok(())
        }
        "progress" => match value {
            "true" => {
                cfg.progress = Some(true);
                Ok(())
            }
            "false" => {
                cfg.progress = Some(false);
                Ok(())
            }
            "auto" => {
                cfg.progress = None;
                Ok(())
            }
            _ => Err(format!(
                "invalid value '{value}' for 'progress': expected 'true', 'false', or 'auto'"
            )),
        },
        _ => Err(format!("unknown config key '{key}'")),
    }
}

/// Resets `key` in `cfg` back to its default value.
pub(crate) fn unset_key(cfg: &mut GlobalConfig, key: &str) -> Result<(), String> {
    match key {
        "default_gh_account" => {
            cfg.default_gh_account = None;
            Ok(())
        }
        "theme" => {
            cfg.theme = None;
            Ok(())
        }
        "repo_cache_dir" => {
            cfg.repo_cache_dir = None;
            Ok(())
        }
        "parse_cache_enabled" => {
            cfg.parse_cache_enabled = true;
            Ok(())
        }
        "parse_cache_dir" => {
            cfg.parse_cache_dir = None;
            Ok(())
        }
        "progress" => {
            cfg.progress = None;
            Ok(())
        }
        _ => Err(format!("unknown config key '{key}'")),
    }
}

/// Returns all configuration keys and their display values in canonical order.
pub(crate) fn list_keys(cfg: &GlobalConfig) -> Vec<(&'static str, String)> {
    vec![
        (
            "default_gh_account",
            cfg.default_gh_account
                .clone()
                .unwrap_or_else(|| "(unset)".to_owned()),
        ),
        (
            "theme",
            cfg.theme.clone().unwrap_or_else(|| "(unset)".to_owned()),
        ),
        (
            "repo_cache_dir",
            cfg.repo_cache_dir
                .as_ref()
                .map_or_else(|| "(default)".to_owned(), |dir| dir.display().to_string()),
        ),
        ("parse_cache_enabled", cfg.parse_cache_enabled.to_string()),
        (
            "parse_cache_dir",
            cfg.parse_cache_dir
                .as_ref()
                .map_or_else(|| "(default)".to_owned(), |dir| dir.display().to_string()),
        ),
        (
            "progress",
            cfg.progress
                .map_or_else(|| "auto".to_owned(), |val| val.to_string()),
        ),
    ]
}

/// Executes a `uhdiff config` action and writes output to `out`.
///
/// # Errors
///
/// Returns an error if resolving, reading, validating, writing config, or writing to `out` fails.
pub fn run_config<W>(
    action: &ConfigAction,
    path_override: Option<&Path>,
    out: &mut W,
) -> io::Result<()>
where
    W: io::Write,
{
    let path = resolve_config_path(path_override)?;
    match action {
        ConfigAction::Path => writeln!(out, "{}", path.display()),
        ConfigAction::List => {
            let cfg = load_config(&path)?;
            for (key, val) in list_keys(&cfg) {
                writeln!(out, "{key}={val}")?;
            }
            Ok(())
        }
        ConfigAction::Get { key } => {
            let cfg = load_config(&path)?;
            match get_key(&cfg, key) {
                Ok(Some(val)) => writeln!(out, "{val}"),
                Ok(None) => Ok(()),
                Err(msg) => Err(io::Error::new(io::ErrorKind::InvalidInput, msg)),
            }
        }
        ConfigAction::Set { key, value } => {
            let mut cfg = load_config(&path)?;
            set_key(&mut cfg, key, value)
                .map_err(|msg| io::Error::new(io::ErrorKind::InvalidInput, msg))?;
            save_config(&path, &cfg)
        }
        ConfigAction::Unset { key } => {
            let mut cfg = load_config(&path)?;
            unset_key(&mut cfg, key)
                .map_err(|msg| io::Error::new(io::ErrorKind::InvalidInput, msg))?;
            save_config(&path, &cfg)
        }
    }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::{env, fs, process};

    use super::{
        ConfigAction, GlobalConfig, default_parse_cache_dir, default_repo_cache_dir, get_key,
        list_keys, load_config, resolve_config_path, run_config, save_config, set_key, unset_key,
    };

    fn temp_config_dir(tag: &str) -> PathBuf {
        env::temp_dir().join(format!("uhdiff_config_{tag}_{}", process::id()))
    }

    #[test]
    fn config_round_trip_creates_dirs_and_persists_all_fields() {
        let dir = temp_config_dir("roundtrip");
        drop(fs::remove_dir_all(&dir));
        let path = dir.join("nested").join("config.toml");

        let empty = load_config(&path).expect("missing file yields default");
        assert_eq!(empty, GlobalConfig::default());

        let updated = GlobalConfig {
            default_gh_account: Some("alice".to_owned()),
            theme: Some("dark".to_owned()),
            repo_cache_dir: Some(PathBuf::from("/tmp/uhdiff-repos")),
            parse_cache_enabled: true,
            parse_cache_dir: Some(PathBuf::from("/tmp/uhdiff-parse")),
            progress: Some(false),
        };
        save_config(&path, &updated).expect("save config");

        let reloaded = load_config(&path).expect("reload config");
        assert_eq!(reloaded, updated);

        let resolved = resolve_config_path(Some(&path)).expect("override resolves");
        assert_eq!(resolved, path);

        assert_eq!(
            default_repo_cache_dir(&reloaded).expect("repo cache override"),
            PathBuf::from("/tmp/uhdiff-repos")
        );
        assert_eq!(
            default_parse_cache_dir(&reloaded).expect("parse cache override"),
            PathBuf::from("/tmp/uhdiff-parse")
        );

        drop(fs::remove_dir_all(&dir));
    }

    #[test]
    fn load_config_falls_back_to_legacy_json_files() {
        let dir = temp_config_dir("legacy");
        drop(fs::remove_dir_all(&dir));
        fs::create_dir_all(&dir).expect("create temp dir");

        let legacy_path = dir.join("settings.json");
        fs::write(
            &legacy_path,
            "{\n  \"default_gh_account\": \"legacy-user\",\n  \"theme\": \"light\"\n}\n",
        )
        .expect("write legacy settings");

        let config_path = dir.join("config.toml");
        let loaded = load_config(&config_path).expect("load falls back to legacy settings");
        assert_eq!(loaded.default_gh_account.as_deref(), Some("legacy-user"));
        assert_eq!(loaded.theme.as_deref(), Some("light"));
        assert!(loaded.parse_cache_enabled, "parse cache defaults to true");
        assert_eq!(loaded.progress, None);

        // Once config.toml exists, it takes precedence over the legacy files.
        let newer = GlobalConfig {
            default_gh_account: Some("new-user".to_owned()),
            ..GlobalConfig::default()
        };
        save_config(&config_path, &newer).expect("save new config");
        let reloaded = load_config(&config_path).expect("config.toml wins");
        assert_eq!(reloaded.default_gh_account.as_deref(), Some("new-user"));
        assert_eq!(reloaded.theme, None);

        let written = fs::read_to_string(&config_path).expect("read toml");
        assert!(
            written.contains("default_gh_account = \"new-user\""),
            "saved file must be TOML, got:\n{written}"
        );

        drop(fs::remove_dir_all(&dir));
    }

    #[test]
    fn load_config_prefers_config_json_over_settings_json_when_toml_is_missing() {
        let dir = temp_config_dir("legacy_order");
        drop(fs::remove_dir_all(&dir));
        fs::create_dir_all(&dir).expect("create temp dir");
        fs::write(dir.join("settings.json"), "{\"theme\": \"light\"}").expect("write settings");
        fs::write(dir.join("config.json"), "{\"theme\": \"dark\"}").expect("write config");

        let loaded = load_config(&dir.join("config.toml")).expect("load");
        assert_eq!(loaded.theme.as_deref(), Some("dark"));

        drop(fs::remove_dir_all(&dir));
    }

    #[test]
    fn save_config_preserves_keys_it_does_not_own() {
        let dir = temp_config_dir("preserve");
        drop(fs::remove_dir_all(&dir));
        fs::create_dir_all(&dir).expect("create temp dir");
        let path = dir.join("config.toml");
        fs::write(
            &path,
            "theme = \"light\"\n\n[ui_settings]\nscroll_align = \"top\"\n",
        )
        .expect("write config");

        let mut out = Vec::new();
        run_config(
            &ConfigAction::Set {
                key: "theme".to_owned(),
                value: "dark".to_owned(),
            },
            Some(&path),
            &mut out,
        )
        .expect("set theme");
        run_config(
            &ConfigAction::Unset {
                key: "theme".to_owned(),
            },
            Some(&path),
            &mut out,
        )
        .expect("unset theme");

        let raw = fs::read_to_string(&path).expect("read");
        assert!(raw.contains("scroll_align = \"top\""), "got:\n{raw}");
        assert!(
            !raw.contains("theme"),
            "unset must remove theme, got:\n{raw}"
        );

        drop(fs::remove_dir_all(&dir));
    }

    #[test]
    fn explicit_json_path_stays_json() {
        let dir = temp_config_dir("json_override");
        drop(fs::remove_dir_all(&dir));
        let path = dir.join("custom.json");
        let cfg = GlobalConfig {
            theme: Some("dark".to_owned()),
            ..GlobalConfig::default()
        };
        save_config(&path, &cfg).expect("save");
        let raw = fs::read_to_string(&path).expect("read");
        assert!(raw.trim_start().starts_with('{'), "got:\n{raw}");
        assert_eq!(load_config(&path).expect("load"), cfg);

        drop(fs::remove_dir_all(&dir));
    }

    #[test]
    fn get_set_unset_and_list_cover_all_keys() {
        let mut cfg = GlobalConfig::default();

        set_key(&mut cfg, "default_gh_account", "octocat").expect("set default_gh_account");
        set_key(&mut cfg, "theme", "dark").expect("set theme");
        set_key(&mut cfg, "repo_cache_dir", "/var/cache/repos").expect("set repo_cache_dir");
        set_key(&mut cfg, "parse_cache_enabled", "true").expect("set parse_cache_enabled");
        set_key(&mut cfg, "parse_cache_dir", "/var/cache/parse").expect("set parse_cache_dir");
        set_key(&mut cfg, "progress", "false").expect("set progress");

        assert_eq!(
            get_key(&cfg, "default_gh_account").expect("get default_gh_account"),
            Some("octocat".to_owned())
        );
        assert_eq!(
            get_key(&cfg, "theme").expect("get theme"),
            Some("dark".to_owned())
        );
        assert_eq!(
            get_key(&cfg, "repo_cache_dir").expect("get repo_cache_dir"),
            Some("/var/cache/repos".to_owned())
        );
        assert_eq!(
            get_key(&cfg, "parse_cache_enabled").expect("get parse_cache_enabled"),
            Some("true".to_owned())
        );
        assert_eq!(
            get_key(&cfg, "parse_cache_dir").expect("get parse_cache_dir"),
            Some("/var/cache/parse".to_owned())
        );
        assert_eq!(
            get_key(&cfg, "progress").expect("get progress"),
            Some("false".to_owned())
        );

        let listed = list_keys(&cfg);
        assert_eq!(listed.len(), 6);
        assert_eq!(listed[0], ("default_gh_account", "octocat".to_owned()));
        assert_eq!(listed[1], ("theme", "dark".to_owned()));
        assert_eq!(listed[2], ("repo_cache_dir", "/var/cache/repos".to_owned()));
        assert_eq!(listed[3], ("parse_cache_enabled", "true".to_owned()));
        assert_eq!(
            listed[4],
            ("parse_cache_dir", "/var/cache/parse".to_owned())
        );
        assert_eq!(listed[5], ("progress", "false".to_owned()));

        for key in [
            "default_gh_account",
            "theme",
            "repo_cache_dir",
            "parse_cache_enabled",
            "parse_cache_dir",
            "progress",
        ] {
            unset_key(&mut cfg, key).expect("unset key");
        }
        assert_eq!(cfg, GlobalConfig::default());
        assert_eq!(
            get_key(&cfg, "parse_cache_enabled").expect("get bool default"),
            Some("true".to_owned())
        );
        assert_eq!(get_key(&cfg, "progress").expect("get unset progress"), None);
    }

    #[test]
    fn invalid_keys_and_values_return_errors() {
        let mut cfg = GlobalConfig::default();

        assert!(
            get_key(&cfg, "nonexistent").is_err(),
            "unknown key must error on get"
        );
        assert!(
            set_key(&mut cfg, "nonexistent", "x").is_err(),
            "unknown key must error on set"
        );
        assert!(
            unset_key(&mut cfg, "nonexistent").is_err(),
            "unknown key must error on unset"
        );
        assert!(
            set_key(&mut cfg, "theme", "sepia").is_err(),
            "invalid theme must error"
        );
        assert!(
            set_key(&mut cfg, "parse_cache_enabled", "yes").is_err(),
            "invalid bool must error"
        );
        assert!(
            set_key(&mut cfg, "progress", "maybe").is_err(),
            "invalid progress must error"
        );
        assert!(
            set_key(&mut cfg, "default_gh_account", "   ").is_err(),
            "blank account must error"
        );
        assert!(
            set_key(&mut cfg, "repo_cache_dir", "").is_err(),
            "blank repo_cache_dir must error"
        );
        assert!(
            set_key(&mut cfg, "parse_cache_dir", "").is_err(),
            "blank parse_cache_dir must error"
        );
    }

    #[test]
    fn run_config_cli_actions_work_end_to_end() {
        let dir = temp_config_dir("cli");
        drop(fs::remove_dir_all(&dir));
        let path = dir.join("config.toml");

        let mut out = Vec::new();
        run_config(&ConfigAction::Path, Some(&path), &mut out).expect("path action");
        assert_eq!(
            String::from_utf8(out).expect("utf8"),
            format!("{}\n", path.display())
        );

        let mut out_set = Vec::new();
        run_config(
            &ConfigAction::Set {
                key: "theme".to_owned(),
                value: "light".to_owned(),
            },
            Some(&path),
            &mut out_set,
        )
        .expect("set action");
        assert!(out_set.is_empty(), "set prints nothing");

        let mut out_get = Vec::new();
        run_config(
            &ConfigAction::Get {
                key: "theme".to_owned(),
            },
            Some(&path),
            &mut out_get,
        )
        .expect("get action");
        assert_eq!(String::from_utf8(out_get).expect("utf8"), "light\n");

        let mut out_list = Vec::new();
        run_config(&ConfigAction::List, Some(&path), &mut out_list).expect("list action");
        let list_text = String::from_utf8(out_list).expect("utf8");
        assert!(
            list_text.contains("theme=light\n"),
            "list output must contain theme=light, got:\n{list_text}"
        );
        assert!(
            list_text.contains("parse_cache_enabled=true\n"),
            "list output must contain parse_cache_enabled=true"
        );

        let mut out_unset = Vec::new();
        run_config(
            &ConfigAction::Unset {
                key: "theme".to_owned(),
            },
            Some(&path),
            &mut out_unset,
        )
        .expect("unset action");

        let mut out_get_after = Vec::new();
        run_config(
            &ConfigAction::Get {
                key: "theme".to_owned(),
            },
            Some(&path),
            &mut out_get_after,
        )
        .expect("get after unset");
        assert!(out_get_after.is_empty(), "unset key prints nothing on get");

        drop(fs::remove_dir_all(&dir));
    }
}
