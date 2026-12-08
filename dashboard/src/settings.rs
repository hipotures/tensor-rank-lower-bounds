//! Runtime settings with precedence `CLI flags > FRONTIER_DASH_* env vars > optional TOML file`.
//!
//! Nothing here assumes a host, account, path, or project: every location comes from
//! the caller. See `dashboard.example.toml` for the file format.

use std::net::SocketAddr;
use std::path::{Path, PathBuf};

use anyhow::{Context, Result, bail};
use clap::Parser;
use serde::Deserialize;

pub const DEFAULT_BIND: &str = "127.0.0.1:8787";
pub const DEFAULT_POLL_MS: u64 = 5000;

/// Command-line flags. Each flag can also come from a `FRONTIER_DASH_*` variable.
#[derive(Debug, Default, Parser)]
#[command(name = "frontier-dash", version, about = "Live JSONL telemetry dashboard (SQLite WAL read-model + ECharts)")]
pub struct Cli {
    /// Optional TOML config file (lowest precedence).
    #[arg(long, env = "FRONTIER_DASH_CONFIG")]
    pub config: Option<PathBuf>,

    /// Listen address, e.g. 127.0.0.1:8787 or 0.0.0.0:8787.
    #[arg(long, env = "FRONTIER_DASH_BIND")]
    pub bind: Option<String>,

    /// Explicit run: `<label>=<dir>` (repeatable; env: comma-separated).
    #[arg(long = "run", env = "FRONTIER_DASH_RUN", value_delimiter = ',')]
    pub runs: Vec<String>,

    /// Directory whose subdirectories are auto-discovered as runs on every poll.
    #[arg(long, env = "FRONTIER_DASH_RUNS_ROOT")]
    pub runs_root: Option<PathBuf>,

    /// SQLite cache path. Default: $XDG_CACHE_HOME/frontier-dash/cache.db, else ./frontier-dash.db.
    #[arg(long, env = "FRONTIER_DASH_DB")]
    pub db: Option<PathBuf>,

    /// Poll interval for JSONL ingest, in milliseconds.
    #[arg(long, env = "FRONTIER_DASH_POLL_MS")]
    pub poll_ms: Option<u64>,

    /// Require this token (Bearer header or HttpOnly cookie set by `/?token=...`).
    #[arg(long, env = "FRONTIER_DASH_AUTH_TOKEN", hide_env_values = true)]
    pub auth_token: Option<String>,
}

/// Optional TOML file, same keys as the flags (`run` is a table `label = "dir"`).
#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FileConfig {
    pub bind: Option<String>,
    #[serde(default)]
    pub run: std::collections::BTreeMap<String, PathBuf>,
    pub runs_root: Option<PathBuf>,
    pub db: Option<PathBuf>,
    pub poll_ms: Option<u64>,
    pub auth_token: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RunSource {
    pub id: String,
    pub path: PathBuf,
}

#[derive(Debug, Clone)]
pub struct Settings {
    pub bind: SocketAddr,
    pub runs: Vec<RunSource>,
    pub runs_root: Option<PathBuf>,
    pub db: PathBuf,
    pub poll_ms: u64,
    pub auth_token: Option<String>,
}

/// Restrict run ids to URL- and log-safe characters.
pub fn sanitize_id(raw: &str) -> String {
    let s: String = raw
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.') { c } else { '_' })
        .collect();
    if s.is_empty() { "run".into() } else { s }
}

fn parse_run(spec: &str) -> Result<RunSource> {
    let (label, path) = spec
        .split_once('=')
        .with_context(|| format!("--run expects <label>=<dir>, got `{spec}`"))?;
    if label.trim().is_empty() || path.trim().is_empty() {
        bail!("--run expects <label>=<dir>, got `{spec}`");
    }
    Ok(RunSource { id: sanitize_id(label.trim()), path: PathBuf::from(path.trim()) })
}

fn default_db_path() -> PathBuf {
    match std::env::var_os("XDG_CACHE_HOME").filter(|v| !v.is_empty()) {
        Some(cache) => PathBuf::from(cache).join("frontier-dash").join("cache.db"),
        None => PathBuf::from("frontier-dash.db"),
    }
}

impl Settings {
    pub fn from_cli(cli: Cli) -> Result<Self> {
        let file: FileConfig = match &cli.config {
            Some(p) => toml::from_str(
                &std::fs::read_to_string(p).with_context(|| format!("reading config {}", p.display()))?,
            )
            .with_context(|| format!("parsing config {}", p.display()))?,
            None => FileConfig::default(),
        };

        let bind_raw = cli.bind.or(file.bind).unwrap_or_else(|| DEFAULT_BIND.to_string());
        let bind: SocketAddr = bind_raw.parse().with_context(|| format!("invalid --bind `{bind_raw}`"))?;

        let runs = if cli.runs.is_empty() {
            file.run
                .into_iter()
                .map(|(label, path)| RunSource { id: sanitize_id(&label), path })
                .collect()
        } else {
            cli.runs.iter().map(|s| parse_run(s)).collect::<Result<Vec<_>>>()?
        };
        let runs_root = cli.runs_root.or(file.runs_root);
        if runs.is_empty() && runs_root.is_none() {
            bail!("nothing to watch: pass --run <label>=<dir> and/or --runs-root <dir>");
        }

        Ok(Self {
            bind,
            runs,
            runs_root,
            db: cli.db.or(file.db).unwrap_or_else(default_db_path),
            poll_ms: cli.poll_ms.or(file.poll_ms).unwrap_or(DEFAULT_POLL_MS).max(200),
            auth_token: cli.auth_token.or(file.auth_token).filter(|t| !t.is_empty()),
        })
    }

    /// Explicit runs plus every subdirectory of `runs_root` that looks like a run.
    /// Called on every poll, so newly started runs appear without a restart.
    pub fn discover_runs(&self) -> Vec<RunSource> {
        let mut out = self.runs.clone();
        if let Some(root) = &self.runs_root
            && let Ok(rd) = std::fs::read_dir(root)
        {
            let mut found: Vec<RunSource> = rd
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.is_dir() && looks_like_run(p))
                .filter_map(|p| {
                    let name = p.file_name()?.to_string_lossy().to_string();
                    Some(RunSource { id: sanitize_id(&name), path: p })
                })
                // Skip ids already taken and directories already watched under another
                // label (e.g. `--run active=<dir>` plus `--runs-root` containing `<dir>`).
                .filter(|r| !out.iter().any(|o| o.id == r.id || same_dir(&o.path, &r.path)))
                .collect();
            found.sort_by(|a, b| a.id.cmp(&b.id));
            out.extend(found);
        }
        out
    }

    /// `--runs-root` as an absolute path plus whether it is an existing directory
    /// (`None` when no runs root is configured). Relative roots resolve against the cwd,
    /// so the absolute form makes a wrong `../runs` obvious.
    pub fn runs_root_status(&self) -> Option<(PathBuf, bool)> {
        let root = self.runs_root.as_ref()?;
        let abs = std::path::absolute(root).unwrap_or_else(|_| root.clone());
        let is_dir = abs.is_dir();
        Some((abs, is_dir))
    }
}

fn same_dir(a: &Path, b: &Path) -> bool {
    match (std::fs::canonicalize(a), std::fs::canonicalize(b)) {
        (Ok(x), Ok(y)) => x == y,
        _ => a == b,
    }
}

pub fn looks_like_run(dir: &Path) -> bool {
    if dir.join("state.json").is_file() || dir.join("status_history.jsonl").is_file() {
        return true;
    }
    std::fs::read_dir(dir).is_ok_and(|rd| {
        rd.flatten().any(|e| {
            let n = e.file_name().to_string_lossy().to_string();
            n.starts_with("verified_") && n.ends_with(".jsonl")
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cli_beats_file_and_defaults_apply() {
        let dir = std::env::temp_dir().join(format!("fdash-settings-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let cfg = dir.join("d.toml");
        std::fs::write(&cfg, "bind = \"0.0.0.0:9000\"\npoll_ms = 1000\n[run]\nfromfile = \"/x\"\n").unwrap();
        let s = Settings::from_cli(Cli {
            config: Some(cfg.clone()),
            bind: Some("127.0.0.1:9100".into()),
            runs: vec!["a=/data/a".into()],
            db: Some(dir.join("c.db")),
            ..Default::default()
        })
        .unwrap();
        assert_eq!(s.bind.port(), 9100);
        assert_eq!(s.poll_ms, 1000);
        assert_eq!(s.runs, vec![RunSource { id: "a".into(), path: "/data/a".into() }]);
        let s2 = Settings::from_cli(Cli { config: Some(cfg), ..Default::default() }).unwrap();
        assert_eq!(s2.bind.port(), 9000);
        assert_eq!(s2.runs[0].id, "fromfile");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
