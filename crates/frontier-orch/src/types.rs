use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

pub fn utc_now_iso() -> String {
    utc_iso(false)
}

pub fn utc_iso(millis: bool) -> String {
    let now = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default();
    let secs = now.as_secs() as libc::time_t;
    let mut tm: libc::tm = unsafe { std::mem::zeroed() };
    unsafe {
        libc::gmtime_r(&secs, &mut tm);
    }
    format!(
        "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}{}Z",
        tm.tm_year + 1900,
        tm.tm_mon + 1,
        tm.tm_mday,
        tm.tm_hour,
        tm.tm_min,
        tm.tm_sec,
        if millis {
            format!(".{:03}", now.subsec_millis())
        } else {
            String::new()
        }
    )
}

pub fn parse_iso_epoch(ts: &str) -> f64 {
    // Format: YYYY-MM-DDTHH:MM:SSZ
    if ts.len() < 19 {
        return 0.0;
    }
    let b = ts.as_bytes();
    let parse_i32 = |s: &str| s.parse::<i32>().unwrap_or(0);
    let year = parse_i32(&ts[0..4]);
    let mon = parse_i32(&ts[5..7]);
    let day = parse_i32(&ts[8..10]);
    let hour = parse_i32(&ts[11..13]);
    let min = parse_i32(&ts[14..16]);
    let sec = parse_i32(&ts[17..19]);
    if b[4] != b'-' || b[7] != b'-' || b[10] != b'T' {
        return 0.0;
    }
    let mut tm: libc::tm = unsafe { std::mem::zeroed() };
    tm.tm_year = year - 1900;
    tm.tm_mon = mon - 1;
    tm.tm_mday = day;
    tm.tm_hour = hour;
    tm.tm_min = min;
    tm.tm_sec = sec;
    let t = unsafe { libc::timegm(&mut tm) };
    t as f64
}

pub fn atomic_write_json<T: Serialize>(
    path: &Path,
    data: &T,
    compact: bool,
) -> std::io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let tmp = path.with_extension(format!(
        "{}.tmp",
        path.extension().and_then(|e| e.to_str()).unwrap_or("json")
    ));
    let bytes = if compact {
        serde_json::to_vec(data)
    } else {
        serde_json::to_vec_pretty(data)
    }
    .map_err(|e| std::io::Error::new(std::io::ErrorKind::Other, e))?;
    {
        let mut f = fs::File::create(&tmp)?;
        f.write_all(&bytes)?;
        f.sync_all()?;
    }
    fs::rename(&tmp, path)?;
    Ok(())
}

/// Atomically write JSON to a fresh, non-existent path inside a private `0o700`
/// sibling scratch directory (`O_CREAT | O_EXCL | O_NOFOLLOW` + `hard_link`),
/// failing if `path` already exists (even as a dangling symlink) so stale reports
/// or directory-entry swaps can never survive errors.
pub fn atomic_write_fresh_json<T: Serialize>(
    path: &Path,
    data: &T,
    compact: bool,
) -> std::io::Result<()> {
    use std::os::unix::fs::{DirBuilderExt, OpenOptionsExt};

    if fs::symlink_metadata(path).is_ok() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            format!(
                "Refusing to overwrite existing output file {}; specify a fresh output path",
                path.display()
            ),
        ));
    }
    if let Some(parent) = path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent)?;
        }
    }
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let tmp_dir = parent.join(format!(
        ".fresh-dir-{}-{:016x}",
        std::process::id(),
        rand::random::<u64>()
    ));
    fs::DirBuilder::new().mode(0o700).create(&tmp_dir)?;
    struct DirGuard(std::path::PathBuf);
    impl Drop for DirGuard {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let _guard = DirGuard(tmp_dir.clone());
    let tmp = tmp_dir.join("report.json");
    let bytes = if compact {
        serde_json::to_vec(data)
    } else {
        serde_json::to_vec_pretty(data)
    }
    .map_err(|e| std::io::Error::new(std::io::ErrorKind::Other, e))?;
    let mut f = OpenOptions::new()
        .write(true)
        .create_new(true)
        .custom_flags(libc::O_NOFOLLOW)
        .open(&tmp)?;
    f.write_all(&bytes)?;
    f.sync_all()?;
    drop(f);
    fs::hard_link(&tmp, path)?;
    drop(_guard);
    if let Ok(dir) = fs::File::open(parent) {
        let _ = dir.sync_all();
    }
    Ok(())
}

pub fn append_jsonl<T: Serialize>(path: &Path, record: &T) -> std::io::Result<()> {
    append_line(path, record, false)
}

/// Proof and tree rows must reach disk before a checkpoint can credit them.
pub fn append_durable<T: Serialize>(path: &Path, record: &T) -> std::io::Result<()> {
    append_line(path, record, true)
}

fn append_line<T: Serialize>(path: &Path, record: &T, durable: bool) -> std::io::Result<()> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    let mut line = serde_json::to_string(record)
        .map_err(|e| std::io::Error::new(std::io::ErrorKind::Other, e))?;
    line.push('\n');
    let mut f = OpenOptions::new().create(true).append(true).open(path)?;
    f.write_all(line.as_bytes())?;
    if durable {
        f.sync_data()?;
    }
    Ok(())
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeafSpec {
    pub target_id: String,
    pub branch_id: usize,
    pub branch_tag: String,
    #[serde(default)]
    pub a_orbit_idx: Option<usize>,
    #[serde(default)]
    pub b_orbit_idx: Option<usize>,
    #[serde(default = "default_true")]
    pub assume_minimal: bool,
    #[serde(default)]
    pub is_refutation: bool,
    #[serde(default)]
    pub refute_cubes: Vec<Vec<i32>>,
    #[serde(default)]
    pub rec_level: usize,
    #[serde(default)]
    pub cube_lits: Vec<i32>,
}

fn default_true() -> bool {
    true
}

impl LeafSpec {
    pub fn compact(&self) -> Self {
        Self {
            target_id: self.target_id.clone(),
            branch_id: self.branch_id,
            branch_tag: self.branch_tag.clone(),
            a_orbit_idx: self.a_orbit_idx,
            b_orbit_idx: self.b_orbit_idx,
            assume_minimal: self.assume_minimal,
            is_refutation: self.is_refutation,
            refute_cubes: if self.is_refutation {
                self.refute_cubes.clone()
            } else {
                Vec::new()
            },
            rec_level: self.rec_level,
            cube_lits: self.cube_lits.clone(),
        }
    }
}

pub fn sort_pending_specs(specs: &mut [LeafSpec]) {
    specs.sort_by(|a, b| {
        let ra = if a.is_refutation { 0u8 } else { 1u8 };
        let rb = if b.is_refutation { 0u8 } else { 1u8 };
        ra.cmp(&rb)
            .then_with(|| a.rec_level.cmp(&b.rec_level))
            .then_with(|| a.branch_id.cmp(&b.branch_id))
            .then_with(|| a.branch_tag.cmp(&b.branch_tag))
    });
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TargetState {
    pub target_id: String,
    pub status: String,
    pub q: u32,
    pub core_rank: usize,
    pub peel_cost: usize,
    pub implied_full_lb_if_unsat: usize,
    pub core_dims: Vec<usize>,
    pub mode_perm: Vec<usize>,
    pub n_base_branches: usize,
    pub aut_meta: serde_json::Value,
    #[serde(default)]
    pub imported_from: Option<String>,
    #[serde(default)]
    pub imported_verified_count: usize,
    #[serde(default)]
    pub new_verified_count: usize,
    #[serde(default)]
    pub recubed_count: usize,
    #[serde(default)]
    pub hard_timeout_count: usize,
    #[serde(default)]
    pub total_conflicts: u64,
    #[serde(default)]
    pub total_cpu_sec: f64,
    #[serde(default)]
    pub lrat_zst_bytes: u64,
    #[serde(default)]
    pub witness_file: Option<String>,
    #[serde(default)]
    pub verified_tags: Vec<String>,
    #[serde(default)]
    pub pending_specs: Vec<LeafSpec>,
    #[serde(default)]
    pub hard_timeout_specs: Vec<LeafSpec>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CampaignState {
    #[serde(default = "default_version")]
    pub version: u32,
    #[serde(default = "utc_now_iso")]
    pub created_utc: String,
    #[serde(default = "utc_now_iso")]
    pub updated_utc: String,
    #[serde(default)]
    pub target_order: Vec<String>,
    #[serde(default)]
    pub runs_count: u64,
    #[serde(default)]
    pub cumulative_wall_sec: f64,
    #[serde(default)]
    pub cumulative_cpu_sec: f64,
    #[serde(default)]
    pub cumulative_conflicts: u64,
    #[serde(rename = "final", default)]
    pub final_flag: bool,
    #[serde(default)]
    pub targets: HashMap<String, TargetState>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub adaptive_controller: Option<serde_json::Value>,
}

fn default_version() -> u32 {
    1
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerifiedRecord {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cnf_encoding: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub assume_minimal: Option<bool>,
    pub branch_tag: String,
    pub branch_id: usize,
    #[serde(default)]
    pub is_refutation: bool,
    #[serde(default)]
    pub rec_level: usize,
    #[serde(default)]
    pub solver: String,
    #[serde(default)]
    pub drat_trim_sec: f64,
    #[serde(default)]
    pub conflicts: u64,
    #[serde(default)]
    pub cpu_sec: f64,
    #[serde(default)]
    pub wall_sec: f64,
    #[serde(default)]
    pub raw_lrat_bytes: u64,
    #[serde(default)]
    pub raw_lrat_sha256: String,
    #[serde(default)]
    pub lrat_zst_bytes: u64,
    #[serde(default)]
    pub lrat_zst_sha256: String,
    #[serde(default)]
    pub lrat_zst_path: String,
    #[serde(default)]
    pub lrat_verified: bool,
    #[serde(default)]
    pub ts: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub arm_id: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RecubeTreeEdge {
    pub parent_tag: String,
    pub branch_id: usize,
    pub rec_level: usize,
    #[serde(default)]
    pub next_level: Option<usize>,
    #[serde(default)]
    pub reason: Option<String>,
    #[serde(default)]
    pub used_fallback_cubes: Option<bool>,
    pub ref_tag: String,
    pub child_tags: Vec<String>,
    pub n_cubes: usize,
    pub cubes: Vec<Vec<i32>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub cuber: Option<String>,
    #[serde(default)]
    pub ts: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VarLayout {
    pub dims_abc: [usize; 3],
    pub a_vars: Vec<[usize; 3]>,
    pub b_vars: Vec<[usize; 3]>,
    pub c_vars: Vec<[usize; 3]>,
    pub p_range: [usize; 2],
    pub fallback_cand_vars: Vec<i32>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BaseBranchMeta {
    pub target_id: String,
    pub branch_id: usize,
    pub assume_minimal: bool,
    pub q: u32,
    pub core_rank: usize,
    pub peel_cost: usize,
    pub implied_full_lb_if_unsat: usize,
    pub n_vars: usize,
    pub n_base_clauses: usize,
    pub n_total_branches: usize,
    pub layout: VarLayout,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ControllerMode {
    Off,
    Shadow,
    Active,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum CuberMode {
    Auto,
    FactorLookahead,
    /// Opt-in two-ply primary-factor lookahead (never selected by `Auto`).
    FactorLookahead2Ply,
    MarchCu,
}

impl CuberMode {
    pub fn as_str(self) -> &'static str {
        match self {
            CuberMode::Auto => "auto",
            CuberMode::FactorLookahead => "factor-lookahead",
            CuberMode::FactorLookahead2Ply => "factor-lookahead-2ply",
            CuberMode::MarchCu => "march-cu",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SolverKind {
    Kissat,
    Cadical,
    Nodus,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArmConfig {
    pub arm_id: String,
    pub solver: SolverKind,
    pub extra_flags: Vec<String>,
    pub q_filter: Option<u32>,
    pub is_anchor: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ArmDecision {
    pub arm_id: String,
    pub solver: SolverKind,
    pub extra_solver_flags: Vec<String>,
    pub timeout_sec: f64,
    pub recube_depth: usize,
    pub is_explore: bool,
    pub early_recube: bool,
    pub expected_cpu_sec: f64,
    pub p_timeout: f64,
    #[serde(default)]
    pub specialist_cap_sec: Option<f64>,
    #[serde(default)]
    pub handoff_arm: Option<ArmConfig>,
}
