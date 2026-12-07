//! Persistent user settings backed by the unified global config (`~/.config/uhdiff/config.toml`),
//! with read fallback to the legacy `config.json` / `settings.json`.

use std::io;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};
use toml::{Table, Value};

use crate::config;

/// Persistent review web UI preferences stored under `"ui_settings"` in global `config.toml`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct UiSettings {
    /// Scroll alignment when focusing a changed hunk or symbol (`"center"` or `"top"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub scroll_align: Option<String>,
    /// Whether to auto-hide the top bar when scrolling down in the code reader.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub auto_hide_topbar: Option<bool>,
    /// Whether to dedent nested symbol indentation in the reader.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dedent_symbols: Option<bool>,
    /// Whether to show the caller/callee breadcrumb bar.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub show_place_strip: Option<bool>,
    /// Whether to show the Internals summary bar.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub show_internals_bar: Option<bool>,
    /// Whether opt-in scoped structural AST diff highlighting is enabled.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ast_diff: Option<bool>,
    /// Whether to open the review in Classic flat file-order diff mode with inline peeks.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub classic: Option<bool>,
    /// Whether opt-in inline LSP-style type/call diff inlays are enabled.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub inlay_diffs: Option<bool>,
    /// Screen a review opens on: `"advanced"` or `"classic"` (unset opens the simple screen).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub default_view: Option<String>,
}

impl UiSettings {
    /// Returns `true` when no UI preference overrides are set.
    pub(crate) const fn is_empty(&self) -> bool {
        self.scroll_align.is_none()
            && self.auto_hide_topbar.is_none()
            && self.dedent_symbols.is_none()
            && self.show_place_strip.is_none()
            && self.show_internals_bar.is_none()
            && self.ast_diff.is_none()
            && self.classic.is_none()
            && self.inlay_diffs.is_none()
            && self.default_view.is_none()
    }

    /// Merges any `Some(...)` fields from `update` into `self`, normalizing untouched defaults
    /// back to `None` so `config.toml` only stores explicitly non-default overrides.
    pub(crate) fn merge_from(&mut self, update: Self) {
        if let Some(val) = update.scroll_align {
            self.scroll_align = if val.is_empty() || val == "center" {
                None
            } else {
                Some(val)
            };
        }
        if let Some(val) = update.auto_hide_topbar {
            self.auto_hide_topbar = (!val).then_some(false);
        }
        if let Some(val) = update.dedent_symbols {
            self.dedent_symbols = (!val).then_some(false);
        }
        if let Some(val) = update.show_place_strip {
            self.show_place_strip = val.then_some(true);
        }
        if let Some(val) = update.show_internals_bar {
            self.show_internals_bar = val.then_some(true);
        }
        if let Some(val) = update.ast_diff {
            self.ast_diff = val.then_some(true);
        }
        if let Some(val) = update.classic {
            self.classic = val.then_some(true);
        }
        if let Some(val) = update.inlay_diffs {
            self.inlay_diffs = (!val).then_some(false);
        }
        if let Some(val) = update.default_view {
            self.default_view = matches!(val.as_str(), "advanced" | "classic").then_some(val);
            self.classic = None;
        }
    }
}

/// Persistent `uhdiff` review UI settings stored in the unified global config.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub(crate) struct Settings {
    /// Preferred GitHub CLI login when multiple accounts are authenticated.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub default_gh_account: Option<String>,
    /// Preferred UI color theme (`"auto"`, `"light"`, or `"dark"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub theme: Option<String>,
    /// Persistent review web UI preferences.
    #[serde(
        rename = "ui_settings",
        default,
        skip_serializing_if = "UiSettings::is_empty"
    )]
    pub ui: UiSettings,
}

/// Resolves the config file path (same rules as `uhdiff config path`).
pub(crate) fn resolve_settings_path(override_path: Option<&Path>) -> io::Result<PathBuf> {
    config::resolve_config_path(override_path)
}

/// Loads [`Settings`] from `path`, falling back to legacy JSON files when `config.toml`
/// does not exist yet.
pub(crate) fn load_settings(path: &Path) -> io::Result<Settings> {
    Ok(config::read_config_file(path)?.unwrap_or_default())
}

/// Persists [`Settings`] atomically to `path`, creating parent directories as needed
/// and preserving any other global config keys already present in the file.
pub(crate) fn save_settings(path: &Path, settings: &Settings) -> io::Result<()> {
    let mut table: Table = config::read_config_file(path)?.unwrap_or_default();
    match &settings.default_gh_account {
        Some(account) => {
            drop(table.insert(
                "default_gh_account".to_owned(),
                Value::String(account.clone()),
            ));
        }
        None => {
            drop(table.remove("default_gh_account"));
        }
    }
    match &settings.theme {
        Some(theme) => {
            drop(table.insert("theme".to_owned(), Value::String(theme.clone())));
        }
        None => {
            drop(table.remove("theme"));
        }
    }
    if settings.ui.is_empty() {
        drop(table.remove("ui_settings"));
    } else {
        let ui_val = Value::try_from(&settings.ui).map_err(io::Error::other)?;
        drop(table.insert("ui_settings".to_owned(), ui_val));
    }
    config::write_config_file(path, &table)
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;
    use std::{env, fs, process};

    use super::{Settings, load_settings, resolve_settings_path, save_settings};

    fn temp_settings_dir(tag: &str) -> PathBuf {
        env::temp_dir().join(format!("uhdiff_settings_{tag}_{}", process::id()))
    }

    #[test]
    fn settings_round_trip_creates_dirs_and_persists_default_account() {
        let dir = temp_settings_dir("roundtrip");
        drop(fs::remove_dir_all(&dir));
        let path = dir.join("config.toml");

        let loaded_empty = load_settings(&path).expect("missing file yields default");
        assert_eq!(loaded_empty, Settings::default());

        let updated = Settings {
            default_gh_account: Some("bob".to_owned()),
            theme: Some("dark".to_owned()),
            ui: super::UiSettings {
                scroll_align: Some("top".to_owned()),
                auto_hide_topbar: Some(false),
                dedent_symbols: Some(true),
                show_place_strip: None,
                show_internals_bar: None,
                ast_diff: Some(true),
                classic: None,
                inlay_diffs: None,
                default_view: Some("advanced".to_owned()),
            },
        };
        save_settings(&path, &updated).expect("save settings");

        let reloaded = load_settings(&path).expect("reload settings");
        assert_eq!(reloaded, updated);

        let mut merged = super::UiSettings {
            classic: Some(true),
            ..super::UiSettings::default()
        };
        merged.merge_from(super::UiSettings {
            default_view: Some("advanced".to_owned()),
            ..super::UiSettings::default()
        });
        assert_eq!(merged.default_view.as_deref(), Some("advanced"));
        assert_eq!(
            merged.classic, None,
            "default_view replaces the legacy flag"
        );
        merged.merge_from(super::UiSettings {
            default_view: Some("simple".to_owned()),
            ..super::UiSettings::default()
        });
        assert!(
            merged.is_empty(),
            "the default simple screen is stored as nothing"
        );

        let resolved = resolve_settings_path(Some(&path)).expect("override resolves");
        assert_eq!(resolved, path);

        drop(fs::remove_dir_all(&dir));
    }

    #[test]
    fn settings_falls_back_to_legacy_file_and_preserves_other_global_keys() {
        let dir = temp_settings_dir("legacy_and_preserve");
        drop(fs::remove_dir_all(&dir));
        fs::create_dir_all(&dir).expect("create temp dir");

        let legacy = dir.join("settings.json");
        fs::write(
            &legacy,
            "{\n  \"default_gh_account\": \"legacy-acc\",\n  \"theme\": \"light\"\n}\n",
        )
        .expect("write legacy");

        let config_path = dir.join("config.toml");
        let loaded = load_settings(&config_path).expect("load falls back to legacy");
        assert_eq!(loaded.default_gh_account.as_deref(), Some("legacy-acc"));
        assert_eq!(loaded.theme.as_deref(), Some("light"));

        // Write a full global config JSON with extra keys, then update only settings.
        fs::write(
            &config_path,
            "default_gh_account = \"old\"\nparse_cache_enabled = true\nprogress = false\n",
        )
        .expect("write global config");

        let updated = Settings {
            default_gh_account: Some("new-acc".to_owned()),
            theme: Some("dark".to_owned()),
            ui: super::UiSettings::default(),
        };
        save_settings(&config_path, &updated).expect("save settings");

        let raw = fs::read_to_string(&config_path).expect("read saved config");
        let val: toml::Table = toml::from_str(&raw).expect("valid toml");
        assert_eq!(val["default_gh_account"].as_str(), Some("new-acc"));
        assert_eq!(val["theme"].as_str(), Some("dark"));
        assert_eq!(val["parse_cache_enabled"].as_bool(), Some(true));
        assert_eq!(val["progress"].as_bool(), Some(false));

        drop(fs::remove_dir_all(&dir));
    }
}
