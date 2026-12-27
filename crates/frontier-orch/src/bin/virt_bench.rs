//! Deterministic Bare-Metal vs. Virtualization Overhead Benchmark.
//!
//! Executes four fixed-work stages designed to expose hypervisor overhead
//! (3D V-Cache affinity loss, EPT/NPT 2D page-walk latency, VMEXIT syscall/page-fault
//! overhead, single-thread IPC/boost differences, and sustained 16-core thermal/boost
//! & CPU steal behavior) on real certified SAT/LRAT workloads (`kg3_f2_r14_m1` v4 +
//! `ss3_f2_r11` symbolic solved by `frontier-nodus --unsat` and verified 100% by
//! `lrat-check-frontier`).

use clap::Parser;
use crossbeam_channel::bounded;
use rand::rngs::{OsRng, StdRng};
use rand::{Rng, RngCore, SeedableRng};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::ffi::CStr;
use std::fmt::Write as FmtWrite;
use std::fs::{self, File};
use std::hint::black_box;
use std::io::{self, BufRead, BufReader, BufWriter, Read, Write};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::{Duration, Instant};

// ============================================================================
// Frozen Benchmark Constants (calibrated for ~9-10 min on tensor-rank VM)
// ============================================================================

const BENCH_VERSION: &str = "1.0.0";
const PTR_CHASE_SEED: u64 = 0x5452_4C42_2026_1227;
const PTR_CHASE_TRIALS: usize = 5;

/// Working-set ladder: (label, bytes, full_total_loads, smoke_total_loads)
/// Calibrated so Stage 1 takes ~90s total across 3 pinning modes on tensor-rank.
const LADDER_SPECS: &[(&str, usize, usize, usize)] = &[
    ("16 KiB", 16 * 1024, 2_200_000_000, 15_000_000),
    ("256 KiB", 256 * 1024, 1_100_000_000, 7_000_000),
    ("8 MiB", 8 * 1024 * 1024, 380_000_000, 2_400_000),
    ("24 MiB", 24 * 1024 * 1024, 100_000_000, 1_800_000),
    ("64 MiB", 64 * 1024 * 1024, 60_000_000, 900_000),
    ("256 MiB", 256 * 1024 * 1024, 55_000_000, 550_000),
];

/// Stage 1B VMEXIT probe counts (exact fixed work)
const CLOCK_GETTIME_CALLS: usize = 1_000_000;
const GETPID_CALLS: usize = 500_000;
const MMAP_TOUCH_ITERS: usize = 200;
const MMAP_TOUCH_BYTES: usize = 4 * 1024 * 1024;
const SPAWN_WAIT_ITERS: usize = 200;
const TMPFILE_IO_ITERS: usize = 100;
const TMPFILE_IO_BYTES: usize = 1024 * 1024;

/// Stage 2 single-thread fixed sequence of `kg3_f2_r14_m1` branches (v4).
/// 2 full rounds (b000..b004) + extra [b003, b000] = 12 certified UNSAT solves (~39s/mode, ~2.0 min total).
const STAGE2_BRANCH_SEQ: &[usize] = &[0, 1, 2, 3, 4, 0, 1, 2, 3, 4, 3, 0];
const STAGE2_SMOKE_SEQ: &[usize] = &[4];

/// Stage 3 sustained 16-core pass composition:
/// Each pass runs `KG3_REPS_PER_PASS` full copies of `kg3_f2_r14_m1` (5/5 roots, v4)
/// plus `SS3_REPS_PER_PASS` full copies of `ss3_f2_r11` (37/37 roots, symbolic),
/// scheduled longest-first across 16 workers for ~95%+ all-core saturation (~8.0s/pass).
const STAGE3_WORKERS: usize = 16;
const STAGE3_KG3_REPS_PER_PASS: usize = 5;
const STAGE3_SS3_REPS_PER_PASS: usize = 4;
const STAGE3A_PASSES: usize = 37; // ~300s (~5.0 min), --pin-mode physical
const STAGE3B_PASSES: usize = 8; // ~64s  (~1.1 min), --pin-mode off

const KG3_TARGET: &str = "kg3_f2_r14_m1";
const KG3_BRANCHES: usize = 5;
const KG3_ENCODING: &str = "f2-contraction-tight-v4";

const SS3_TARGET: &str = "ss3_f2_r11";
const SS3_BRANCHES: usize = 37;
const SS3_ENCODING: &str = "f2-contraction-tight-v1";

#[derive(Parser, Debug)]
#[command(
    name = "virt-bench",
    about = "Deterministic Bare-Metal vs. Virtualization Overhead Benchmark"
)]
struct Cli {
    /// Repository root directory
    #[arg(long, default_value = ".")]
    repo_root: PathBuf,

    /// Output directory for results-<hostname>.{md,json}
    #[arg(long)]
    out_dir: Option<PathBuf>,

    /// Optional hostname override for output filenames and report header
    #[arg(long)]
    hostname: Option<String>,

    /// Fast ~15s smoke mode to validate compilation, pinning, and 100% LRAT checking
    #[arg(long, default_value_t = false)]
    smoke: bool,

    /// Internal no-op flag used by the spawn+wait micro-benchmark (handled before clap)
    #[arg(long, default_value_t = false, hide = true)]
    noop: bool,
}

// ============================================================================
// Data Structures for JSON / Markdown Serialization
// ============================================================================

#[derive(Debug, Clone, Copy, Default, Serialize)]
struct CpuStatTicks {
    user: u64,
    nice: u64,
    system: u64,
    idle: u64,
    iowait: u64,
    irq: u64,
    softirq: u64,
    steal: u64,
}

impl CpuStatTicks {
    fn total(self) -> u64 {
        self.user
            + self.nice
            + self.system
            + self.idle
            + self.iowait
            + self.irq
            + self.softirq
            + self.steal
    }

    fn steal_pct_since(self, earlier: CpuStatTicks) -> f64 {
        let dt = self.total().saturating_sub(earlier.total());
        let ds = self.steal.saturating_sub(earlier.steal);
        if dt == 0 {
            0.0
        } else {
            100.0 * (ds as f64) / (dt as f64)
        }
    }
}

#[derive(Debug, Clone, Serialize)]
struct CacheLevelInfo {
    index: String,
    level: String,
    cache_type: String,
    size: String,
    shared_cpu_list: String,
}

#[derive(Debug, Clone, Serialize)]
struct CpuCacheFingerprint {
    cpu_id: usize,
    core_id: String,
    physical_package_id: String,
    thread_siblings_list: String,
    caches: Vec<CacheLevelInfo>,
}

#[derive(Debug, Clone, Serialize)]
struct IsaFlags {
    avx512f: bool,
    avx512bw: bool,
    avx512vl: bool,
    avx512vbmi: bool,
    avx512bitalg: bool,
    avx512vpopcntdq: bool,
    popcnt: bool,
    bmi2: bool,
}

#[derive(Debug, Clone, Serialize)]
struct Stage0Fingerprint {
    hostname: String,
    timestamp_utc: String,
    kernel_release: String,
    virt_detect: String,
    dmi_product_name: String,
    dmi_sys_vendor: String,
    cpu_model: String,
    physical_cores: usize,
    logical_threads: usize,
    physical_cpu_order: Vec<usize>,
    lscpu_summary: BTreeMap<String, String>,
    cpu0_cache: CpuCacheFingerprint,
    cpu8_cache: CpuCacheFingerprint,
    isa_flags: IsaFlags,
    mem_total_gib: f64,
    hugepages_total: u64,
    thp_enabled: String,
    thp_defrag: String,
    cpu_governor: String,
    idle_cpu_mhz: f64,
    freq_source: String,
    baseline_stat: CpuStatTicks,
}

#[derive(Debug, Clone, Serialize)]
struct LadderPoint {
    size_label: String,
    size_bytes: usize,
    total_loads: usize,
    median_ns: f64,
    min_ns: f64,
    max_ns: f64,
    mean_ns: f64,
    elapsed_s: f64,
}

#[derive(Debug, Clone, Serialize)]
struct LadderModeResult {
    mode: String,
    pin_cpu: Option<usize>,
    elapsed_s: f64,
    steal_pct: f64,
    points: Vec<LadderPoint>,
}

#[derive(Debug, Clone, Serialize)]
struct VmexitProbes {
    pin_cpu: Option<usize>,
    clock_gettime_calls: usize,
    clock_gettime_ns_per_call: f64,
    getpid_calls: usize,
    getpid_ns_per_call: f64,
    mmap_touch_iters: usize,
    mmap_touch_bytes: usize,
    mmap_touch_us_per_op: f64,
    mmap_touch_ns_per_4k_page: f64,
    spawn_wait_iters: usize,
    spawn_wait_us_per_spawn: f64,
    tmpfile_io_iters: usize,
    tmpfile_io_bytes: usize,
    tmpfile_io_us_per_op: f64,
    elapsed_s: f64,
    steal_pct: f64,
}

#[derive(Debug, Clone, Serialize)]
struct Stage1Result {
    elapsed_s: f64,
    steal_pct: f64,
    ladder: Vec<LadderModeResult>,
    vmexit_probes: VmexitProbes,
}

#[derive(Debug, Clone, Serialize)]
struct Stage2ModeResult {
    mode: String,
    pin_cpu: Option<usize>,
    leaves: usize,
    verified_lrat: usize,
    wall_s: f64,
    solve_wall_s: f64,
    check_wall_s: f64,
    user_cpu_s: f64,
    sys_cpu_s: f64,
    total_cpu_s: f64,
    conflicts: u64,
    conflicts_per_s: f64,
    props: u64,
    mprops_per_s: f64,
    lrat_bytes: u64,
    steal_pct: f64,
}

#[derive(Debug, Clone, Serialize)]
struct Stage2Result {
    elapsed_s: f64,
    steal_pct: f64,
    branch_seq: Vec<usize>,
    modes: Vec<Stage2ModeResult>,
}

#[derive(Debug, Clone, Serialize)]
struct PassRecord {
    pass_idx: usize,
    wall_s: f64,
    solve_cpu_s: f64,
    check_cpu_s: f64,
    total_cpu_s: f64,
    conflicts: u64,
    props: u64,
    lrat_bytes: u64,
    verified_lrat: usize,
}

#[derive(Debug, Clone, Serialize)]
struct Stage3PartResult {
    label: String,
    pin_mode: String,
    workers: usize,
    passes: usize,
    leaves_per_pass: usize,
    total_leaves: usize,
    verified_lrat: usize,
    pass1_cold_s: f64,
    p50_pass_s: f64,
    p95_pass_s: f64,
    min_pass_s: f64,
    max_pass_s: f64,
    mean_pass_s: f64,
    first_half_mean_s: f64,
    second_half_mean_s: f64,
    thermal_drift_pct: f64,
    total_wall_s: f64,
    solve_cpu_s: f64,
    check_cpu_s: f64,
    user_cpu_s: f64,
    sys_cpu_s: f64,
    total_cpu_s: f64,
    eff_par: f64,
    leaves_per_min: f64,
    total_conflicts: u64,
    conflicts_per_s: f64,
    total_props: u64,
    mprops_per_s: f64,
    total_lrat_bytes: u64,
    cpu_steal_pct: f64,
    avg_cpu_mhz: f64,
    min_cpu_mhz: f64,
    max_cpu_mhz: f64,
    freq_source: String,
    per_pass: Vec<PassRecord>,
}

#[derive(Debug, Clone, Serialize)]
struct Stage3Result {
    elapsed_s: f64,
    steal_pct: f64,
    part_3a_pinned: Stage3PartResult,
    part_3b_unpinned: Stage3PartResult,
    pinned_vs_unpinned_speedup: f64,
}

#[derive(Debug, Clone, Serialize)]
struct FullBenchReport {
    bench_version: String,
    smoke_mode: bool,
    git_commit: String,
    visualis_experiment_id: Option<String>,
    cnf_bundle_sha256: String,
    lrat_checker_sha256: String,
    total_wall_s: f64,
    total_steal_pct: f64,
    all_lrat_verified: bool,
    stage0: Stage0Fingerprint,
    stage1: Stage1Result,
    stage2: Stage2Result,
    stage3: Stage3Result,
}

// ============================================================================
// Visualis Protocol v1 Live Telemetry Producer
// ============================================================================

fn utc_iso_millis() -> String {
    let dur = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap_or_default();
    let secs = dur.as_secs() as i64;
    let millis = dur.subsec_millis();
    let days = secs.div_euclid(86_400);
    let rem = secs.rem_euclid(86_400);
    let hour = rem / 3600;
    let min = (rem % 3600) / 60;
    let sec = rem % 60;

    // Howard Hinnant civil-from-days algorithm
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = y + if m <= 2 { 1 } else { 0 };
    format!("{year:04}-{m:02}-{d:02}T{hour:02}:{min:02}:{sec:02}.{millis:03}Z")
}

fn vis_uuid() -> io::Result<String> {
    let mut b = [0u8; 16];
    OsRng.try_fill_bytes(&mut b).map_err(io::Error::other)?;
    b[6] = (b[6] & 15) | 64;
    b[8] = (b[8] & 63) | 128;
    Ok(format!("{:032x}", u128::from_be_bytes(b)))
}

fn vis_valid_id(s: &str) -> bool {
    !s.is_empty()
        && s.len() <= 80
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
}

fn vis_sanitize_id(prefix: &str, raw: &str) -> String {
    let clean: String = raw
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '-' || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    let combined = format!("{prefix}{clean}");
    combined.chars().take(80).collect()
}

fn vis_resolve_spool_dir(smoke: bool) -> Option<PathBuf> {
    if cfg!(test) {
        return env::var_os("VISUALIS_TEST_SPOOL").map(PathBuf::from);
    }
    if let Some(spool) = env::var_os("VISUALIS_SPOOL") {
        let p = PathBuf::from(spool);
        if !p.as_os_str().is_empty() {
            return Some(p);
        }
    }
    // In smoke mode, never implicitly emit to the production live spool unless VISUALIS_SPOOL is explicitly set.
    if smoke {
        return None;
    }
    let home = env::var_os("HOME").filter(|p| !p.is_empty())?;
    let cfg = PathBuf::from(home).join(".config/visualis/source.env");
    let file = File::open(cfg).ok()?;
    let mut spool = None;
    for line in BufReader::new(file).lines().map_while(Result::ok) {
        if let Some(path) = line.trim().strip_prefix("VISUALIS_SPOOL=") {
            if spool.is_some() {
                return None;
            }
            spool = Some(PathBuf::from(path));
        }
    }
    spool
}

fn vis_publish_atomic(path: &Path, doc: &Value) -> io::Result<()> {
    let bytes = serde_json::to_vec(doc)?;
    if bytes.len() > (1 << 20) {
        return Err(io::Error::other("Visualis document exceeds 1 MiB"));
    }
    let dir = path.parent().ok_or_else(|| io::Error::other("no parent"))?;
    let tmp = dir.join(format!(".{}.tmp", vis_uuid()?));
    let mut f = File::create_new(&tmp)?;
    let res = (|| {
        f.write_all(&bytes)?;
        f.sync_all()?;
        fs::hard_link(&tmp, path)?;
        File::open(dir)?.sync_all()
    })();
    let _ = fs::remove_file(&tmp);
    res
}

fn vis_register_a2(repo_root: &Path, exp_id: &str) {
    let Ok(run_id) = env::var("A2_RUN_ID") else {
        return;
    };
    let run_id = run_id.trim();
    if run_id.is_empty() || !vis_valid_id(exp_id) {
        return;
    }
    let a2_dir = repo_root.join(".a2");
    if !a2_dir.is_dir() {
        return;
    }
    let line = format!("{run_id} {exp_id}\n");
    let pid = std::process::id();
    for name in ["visualis-experiment", "mv-experiment"] {
        let dest = a2_dir.join(name);
        let tmp = a2_dir.join(format!(".{name}.{pid}.tmp"));
        if let Ok(mut f) = File::create(&tmp) {
            if f.write_all(line.as_bytes()).is_ok() && f.sync_all().is_ok() {
                let _ = fs::rename(&tmp, &dest);
            } else {
                let _ = fs::remove_file(&tmp);
            }
        }
    }
}

fn vis_validate_row(dataset: &Value, row: &Value) -> io::Result<()> {
    let dims = dataset["dimensions"]
        .as_array()
        .ok_or_else(|| io::Error::other("missing dimensions"))?;
    let obj = row
        .as_object()
        .ok_or_else(|| io::Error::other("row not object"))?;
    if dims.len() != obj.len() {
        return Err(io::Error::other("dimension count mismatch"));
    }
    for d in dims {
        let key = d["id"].as_str().unwrap();
        let v = obj
            .get(key)
            .ok_or_else(|| io::Error::other(format!("missing {key}")))?;
        if v.is_null() && d["nullable"] == true {
            continue;
        }
        let ok = match d["type"].as_str().unwrap() {
            "integer" => v.as_u64().is_some_and(|x| x <= 9_007_199_254_740_991),
            "number" => v
                .as_f64()
                .is_some_and(|x| x.is_finite() && (d["min"].is_null() || x >= 0.0)),
            "string" => v.is_string(),
            "time" => v
                .as_str()
                .is_some_and(|s| s.ends_with('Z') && s.len() >= 20),
            _ => false,
        };
        if !ok {
            return Err(io::Error::other(format!("invalid value for {key}")));
        }
    }
    Ok(())
}

struct VirtVisualisPublisher {
    dir: PathBuf,
    exp_id: String,
    def: Value,
}

fn virt_visualis_definition(exp_id: &str, hostname: &str, smoke: bool) -> Value {
    let session_id = env::var("A2_SESSION")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| vis_valid_id(s))
        .unwrap_or_else(|| "virt-overhead-bench".to_string());
    let group_id = vis_sanitize_id("host_", hostname);

    let datasets = json!([
        {
            "id": "host_info",
            "mode": "snapshot",
            "dimensions": [
                {"id": "metric", "type": "string"},
                {"id": "value", "type": "string"}
            ]
        },
        {
            "id": "ladder",
            "mode": "snapshot",
            "dimensions": [
                {"id": "size_label", "type": "string"},
                {"id": "core0_ns", "type": "number", "domain": "continuous", "unit": "ns/load", "precision": 2, "min": 0},
                {"id": "core8_ns", "type": "number", "domain": "continuous", "unit": "ns/load", "precision": 2, "min": 0},
                {"id": "unpinned_ns", "type": "number", "domain": "continuous", "unit": "ns/load", "precision": 2, "min": 0}
            ]
        },
        {
            "id": "vmexit",
            "mode": "snapshot",
            "dimensions": [
                {"id": "probe", "type": "string"},
                {"id": "latency", "type": "number", "domain": "continuous", "precision": 2, "min": 0},
                {"id": "unit", "type": "string"},
                {"id": "detail", "type": "string"}
            ]
        },
        {
            "id": "stage2",
            "mode": "snapshot",
            "dimensions": [
                {"id": "mode", "type": "string"},
                {"id": "wall_s", "type": "number", "domain": "continuous", "unit": "s", "precision": 2, "min": 0},
                {"id": "solve_s", "type": "number", "domain": "continuous", "unit": "s", "precision": 2, "min": 0},
                {"id": "check_s", "type": "number", "domain": "continuous", "unit": "s", "precision": 2, "min": 0},
                {"id": "conflicts_kps", "type": "number", "domain": "continuous", "unit": "k/s", "precision": 2, "min": 0},
                {"id": "mprops_per_s", "type": "number", "domain": "continuous", "unit": "Mprops/s", "precision": 2, "min": 0},
                {"id": "steal_pct", "type": "number", "domain": "continuous", "unit": "%", "precision": 3, "min": 0}
            ]
        },
        {
            "id": "stage3_passes",
            "mode": "append",
            "dimensions": [
                {"id": "time", "type": "time", "domain": "temporal"},
                {"id": "pass_num", "type": "integer", "domain": "discrete", "unit": "passes", "min": 1},
                {"id": "part", "type": "string"},
                {"id": "pass_wall_s", "type": "number", "domain": "continuous", "unit": "s", "precision": 2, "min": 0},
                {"id": "eff_par", "type": "number", "domain": "continuous", "unit": "cores", "precision": 2, "min": 0},
                {"id": "leaves_per_min", "type": "number", "domain": "continuous", "unit": "leaves/min", "precision": 1, "min": 0},
                {"id": "mprops_per_s", "type": "number", "domain": "continuous", "unit": "Mprops/s", "precision": 1, "min": 0},
                {"id": "conflicts_kps", "type": "number", "domain": "continuous", "unit": "k/s", "precision": 1, "min": 0},
                {"id": "cpu_steal_pct", "type": "number", "domain": "continuous", "unit": "%", "precision": 3, "min": 0},
                {"id": "cpu_mhz", "type": "number", "domain": "continuous", "unit": "MHz", "precision": 0, "nullable": true, "min": 0},
                {"id": "verified_leaves", "type": "integer", "domain": "discrete", "unit": "leaves", "min": 0}
            ]
        },
        {
            "id": "stage3_summary",
            "mode": "snapshot",
            "dimensions": [
                {"id": "part", "type": "string"},
                {"id": "pin_mode", "type": "string"},
                {"id": "passes", "type": "integer", "domain": "discrete", "unit": "passes", "min": 0},
                {"id": "p50_pass_s", "type": "number", "domain": "continuous", "unit": "s", "precision": 2, "min": 0},
                {"id": "p95_pass_s", "type": "number", "domain": "continuous", "unit": "s", "precision": 2, "min": 0},
                {"id": "drift_pct", "type": "number", "domain": "continuous", "unit": "%", "precision": 2},
                {"id": "eff_par", "type": "number", "domain": "continuous", "unit": "cores", "precision": 2, "min": 0},
                {"id": "leaves_per_min", "type": "number", "domain": "continuous", "unit": "leaves/min", "precision": 1, "min": 0},
                {"id": "steal_pct", "type": "number", "domain": "continuous", "unit": "%", "precision": 3, "min": 0},
                {"id": "avg_mhz", "type": "number", "domain": "continuous", "unit": "MHz", "precision": 0, "nullable": true, "min": 0}
            ]
        }
    ]);

    let widgets = json!([
        {"id": "kpi_pass_wall", "title": "Latest pass wall", "kind": "kpi", "datasets": ["stage3_passes"], "field": "pass_wall_s", "reduce": "last"},
        {"id": "kpi_eff_par", "title": "Effective parallelism", "kind": "kpi", "datasets": ["stage3_passes"], "field": "eff_par", "reduce": "last"},
        {"id": "kpi_lpm", "title": "Throughput", "kind": "kpi", "datasets": ["stage3_passes"], "field": "leaves_per_min", "reduce": "last"},
        {"id": "kpi_verified", "title": "Verified LRAT proofs", "kind": "kpi", "datasets": ["stage3_passes"], "field": "verified_leaves", "reduce": "last"},
        {"id": "host_tbl", "title": "Host & virtualization fingerprint", "kind": "table", "datasets": ["host_info"]},
        {
            "id": "ladder_chart",
            "title": "Pointer-chasing latency ladder (3D V-Cache / NPT-TLB)",
            "kind": "chart",
            "datasets": ["ladder"],
            "option": {
                "xAxis": {"type": "category"},
                "yAxis": [{"name": "ns/load", "type": "value", "scale": true}],
                "series": [
                    {"name": "Core 0", "type": "bar", "datasetIndex": 0, "encode": {"x": "size_label", "y": "core0_ns"}},
                    {"name": "Core 8", "type": "bar", "datasetIndex": 0, "encode": {"x": "size_label", "y": "core8_ns"}},
                    {"name": "Unpinned", "type": "bar", "datasetIndex": 0, "encode": {"x": "size_label", "y": "unpinned_ns"}}
                ]
            }
        },
        {"id": "vmexit_tbl", "title": "Syscall, page-fault & spawn probes (Core 0)", "kind": "table", "datasets": ["vmexit"]},
        {
            "id": "stage2_chart",
            "title": "Single-thread kg3_f2_r14_m1 SAT+LRAT locality",
            "kind": "chart",
            "datasets": ["stage2"],
            "option": {
                "xAxis": {"type": "category"},
                "yAxis": [
                    {"name": "Wall (s)", "type": "value", "scale": true},
                    {"name": "Mprops/s", "type": "value", "position": "right", "scale": true}
                ],
                "series": [
                    {"name": "Wall (s)", "type": "bar", "datasetIndex": 0, "yAxisIndex": 0, "encode": {"x": "mode", "y": "wall_s"}},
                    {"name": "Mprops/s", "type": "line", "datasetIndex": 0, "yAxisIndex": 1, "encode": {"x": "mode", "y": "mprops_per_s"}}
                ]
            }
        },
        {
            "id": "stage3_wall_par",
            "title": "Sustained 16-core pass wall time & parallelism",
            "kind": "chart",
            "datasets": ["stage3_passes"],
            "option": {
                "xAxis": {"type": "time"},
                "yAxis": [
                    {"name": "Pass wall (s)", "type": "value", "scale": true},
                    {"name": "Cores", "type": "value", "position": "right", "scale": true}
                ],
                "series": [
                    {"name": "Pass wall (s)", "type": "line", "datasetIndex": 0, "yAxisIndex": 0, "showSymbol": false, "encode": {"x": "time", "y": "pass_wall_s"}},
                    {"name": "Effective parallelism", "type": "line", "datasetIndex": 0, "yAxisIndex": 1, "showSymbol": false, "encode": {"x": "time", "y": "eff_par"}}
                ]
            }
        },
        {
            "id": "stage3_lpm_steal",
            "title": "Sustained throughput & CPU steal",
            "kind": "chart",
            "datasets": ["stage3_passes"],
            "option": {
                "xAxis": {"type": "time"},
                "yAxis": [
                    {"name": "Leaves/min", "type": "value", "scale": true},
                    {"name": "CPU steal (%)", "type": "value", "position": "right", "scale": true}
                ],
                "series": [
                    {"name": "Leaves/min", "type": "line", "datasetIndex": 0, "yAxisIndex": 0, "showSymbol": false, "encode": {"x": "time", "y": "leaves_per_min"}},
                    {"name": "CPU steal (%)", "type": "line", "datasetIndex": 0, "yAxisIndex": 1, "showSymbol": false, "encode": {"x": "time", "y": "cpu_steal_pct"}}
                ]
            }
        },
        {
            "id": "stage3_mprops_mhz",
            "title": "Aggregate SAT propagation rate & CPU clock",
            "kind": "chart",
            "datasets": ["stage3_passes"],
            "option": {
                "xAxis": {"type": "time"},
                "yAxis": [
                    {"name": "Mprops/s", "type": "value", "scale": true},
                    {"name": "MHz", "type": "value", "position": "right", "scale": true}
                ],
                "series": [
                    {"name": "Aggregate Mprops/s", "type": "line", "datasetIndex": 0, "yAxisIndex": 0, "showSymbol": false, "encode": {"x": "time", "y": "mprops_per_s"}},
                    {"name": "Observed CPU MHz", "type": "line", "datasetIndex": 0, "yAxisIndex": 1, "showSymbol": false, "encode": {"x": "time", "y": "cpu_mhz"}}
                ]
            }
        },
        {"id": "stage3_summary_tbl", "title": "Stage 3A (pinned) vs Stage 3B (unpinned) summary", "kind": "table", "datasets": ["stage3_summary"]}
    ]);

    json!({
        "protocol_version": 1,
        "experiment_id": exp_id,
        "version": 1,
        "title": format!("VirtBench · {hostname}{}", if smoke { " (smoke)" } else { "" }),
        "description": "Deterministic Bare-Metal vs. Virtualization Overhead Benchmark (cache/3D V-Cache/NPT ladder, VMEXIT probes, single-thread & 16-core certified SAT/LRAT).",
        "session": {
            "id": session_id,
            "title": "Virt Overhead Benchmark",
            "group_id": group_id,
            "group_title": format!("Host · {hostname}")
        },
        "run": {
            "budget_s": if smoke { 30.0 } else { 600.0 },
            "cadence_s": 7.0
        },
        "datasets": datasets,
        "widgets": widgets,
        "layout": [
            {
                "title": "Overview & 16-Core Sustained Compute",
                "panels": [
                    {"title": "Stage 3 Live KPIs", "columns": 4, "widgets": ["kpi_pass_wall", "kpi_eff_par", "kpi_lpm", "kpi_verified"]},
                    {"title": "Sustained Compute Dynamics", "columns": 2, "widgets": ["stage3_wall_par", "stage3_lpm_steal"]},
                    {"title": "SAT Propagation Rate & Clock", "columns": 1, "widgets": ["stage3_mprops_mhz"]},
                    {"title": "Pinned vs Unpinned Summary", "columns": 1, "widgets": ["stage3_summary_tbl"]}
                ]
            },
            {
                "title": "Cache / NPT-TLB, VMEXIT & Single-Thread Locality",
                "panels": [
                    {"title": "Cache Ladder & Single-Thread SAT", "columns": 2, "widgets": ["ladder_chart", "stage2_chart"]},
                    {"title": "VMEXIT Probes & Host Fingerprint", "columns": 2, "widgets": ["vmexit_tbl", "host_tbl"]}
                ]
            }
        ]
    })
}

impl VirtVisualisPublisher {
    fn open_from_env(repo_root: &Path, hostname: &str, smoke: bool) -> Option<Self> {
        let root = vis_resolve_spool_dir(smoke)?;
        match Self::open(&root, repo_root, hostname, smoke) {
            Ok(p) => {
                eprintln!(
                    "[VISUALIS] Live telemetry active: experiment_id={} spool={}",
                    p.exp_id,
                    root.display()
                );
                Some(p)
            }
            Err(e) => {
                eprintln!("[VISUALIS] Disabled: {e}");
                None
            }
        }
    }

    fn open(root: &Path, repo_root: &Path, hostname: &str, smoke: bool) -> io::Result<Self> {
        if !root.is_absolute() || !root.is_dir() {
            return Err(io::Error::other(
                "VISUALIS_SPOOL must be an existing absolute directory",
            ));
        }
        let exp_id = vis_uuid()?;
        let dir = root.join(&exp_id);
        fs::create_dir_all(dir.join("definitions"))?;
        fs::create_dir_all(dir.join("pending"))?;
        let def = virt_visualis_definition(&exp_id, hostname, smoke);
        vis_publish_atomic(&dir.join("definitions/00000001.json"), &def)?;
        vis_register_a2(repo_root, &exp_id);
        Ok(Self { dir, exp_id, def })
    }

    fn dataset_schema(&self, name: &str) -> &Value {
        self.def["datasets"]
            .as_array()
            .unwrap()
            .iter()
            .find(|d| d["id"] == name)
            .expect("known dataset")
    }

    fn emit_datasets(&self, datasets_obj: Value, status: &str) -> io::Result<()> {
        if let Some(map) = datasets_obj.as_object() {
            for (k, rows) in map {
                let schema = self.dataset_schema(k);
                if let Some(arr) = rows.as_array() {
                    for row in arr {
                        vis_validate_row(schema, row)?;
                    }
                }
            }
        }
        let mid = vis_uuid()?;
        let ts = utc_iso_millis();
        let doc = json!({
            "protocol_version": 1,
            "experiment_id": self.exp_id,
            "measurement_id": mid,
            "definition_version": 1,
            "observed_at": ts,
            "status": status,
            "datasets": datasets_obj,
        });
        vis_publish_atomic(&self.dir.join("pending").join(format!("{mid}.json")), &doc)
    }

    fn emit_stage0(&self, s0: &Stage0Fingerprint) {
        let rows = json!([
            {"metric": "Hostname", "value": s0.hostname},
            {"metric": "Kernel", "value": s0.kernel_release},
            {"metric": "Virtualization", "value": format!("{} ({} / {})", s0.virt_detect, s0.dmi_sys_vendor, s0.dmi_product_name)},
            {"metric": "CPU Model", "value": s0.cpu_model},
            {"metric": "Cores / Threads", "value": format!("{} physical / {} logical", s0.physical_cores, s0.logical_threads)},
            {"metric": "cpu0 Caches", "value": format_cache_brief(&s0.cpu0_cache)},
            {"metric": "cpu8 Caches", "value": format_cache_brief(&s0.cpu8_cache)},
            {"metric": "RAM / THP / HugePages", "value": format!("{:.1} GiB | THP={} | HP={}", s0.mem_total_gib, s0.thp_enabled, s0.hugepages_total)},
            {"metric": "Governor / Idle MHz", "value": format!("{} | {:.0} MHz ({})", s0.cpu_governor, s0.idle_cpu_mhz, s0.freq_source)}
        ]);
        if let Err(e) = self.emit_datasets(json!({"host_info": rows}), "running") {
            eprintln!("[VISUALIS] emit_stage0 failed: {e}");
        }
    }

    fn emit_stage1(&self, s1: &Stage1Result) {
        let c0 = &s1.ladder[0];
        let c8 = &s1.ladder[1];
        let un = &s1.ladder[2];
        let ladder_rows: Vec<Value> = (0..c0.points.len())
            .map(|i| {
                json!({
                    "size_label": c0.points[i].size_label,
                    "core0_ns": c0.points[i].median_ns,
                    "core8_ns": c8.points[i].median_ns,
                    "unpinned_ns": un.points[i].median_ns,
                })
            })
            .collect();
        let vp = &s1.vmexit_probes;
        let vmexit_rows = json!([
            {"probe": "clock_gettime(MONOTONIC)", "latency": vp.clock_gettime_ns_per_call, "unit": "ns/call", "detail": format!("{} calls", vp.clock_gettime_calls)},
            {"probe": "syscall(SYS_getpid)", "latency": vp.getpid_ns_per_call, "unit": "ns/call", "detail": format!("{} calls", vp.getpid_calls)},
            {"probe": "mmap(4MiB)+touch+munmap", "latency": vp.mmap_touch_us_per_op, "unit": "us/op", "detail": format!("{:.1} ns / 4KiB page fault", vp.mmap_touch_ns_per_4k_page)},
            {"probe": "spawn+wait (--noop)", "latency": vp.spawn_wait_us_per_spawn, "unit": "us/spawn", "detail": format!("{} spawns", vp.spawn_wait_iters)},
            {"probe": "tmpfile 1MiB write+read+unlink", "latency": vp.tmpfile_io_us_per_op, "unit": "us/op", "detail": format!("{} iters", vp.tmpfile_io_iters)}
        ]);
        if let Err(e) = self.emit_datasets(
            json!({"ladder": ladder_rows, "vmexit": vmexit_rows}),
            "running",
        ) {
            eprintln!("[VISUALIS] emit_stage1 failed: {e}");
        }
    }

    fn emit_stage2(&self, s2: &Stage2Result) {
        let rows: Vec<Value> = s2
            .modes
            .iter()
            .map(|m| {
                json!({
                    "mode": m.mode,
                    "wall_s": m.wall_s,
                    "solve_s": m.solve_wall_s,
                    "check_s": m.check_wall_s,
                    "conflicts_kps": m.conflicts_per_s / 1000.0,
                    "mprops_per_s": m.mprops_per_s,
                    "steal_pct": m.steal_pct,
                })
            })
            .collect();
        if let Err(e) = self.emit_datasets(json!({"stage2": rows}), "running") {
            eprintln!("[VISUALIS] emit_stage2 failed: {e}");
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_stage3_pass(
        &self,
        cum_pass_num: usize,
        part: &str,
        pass_wall_s: f64,
        eff_par: f64,
        leaves_per_min: f64,
        mprops_per_s: f64,
        conflicts_kps: f64,
        cpu_steal_pct: f64,
        cpu_mhz: f64,
        cum_verified_leaves: usize,
    ) {
        let row = json!({
            "time": utc_iso_millis(),
            "pass_num": cum_pass_num,
            "part": part,
            "pass_wall_s": pass_wall_s,
            "eff_par": eff_par,
            "leaves_per_min": leaves_per_min,
            "mprops_per_s": mprops_per_s,
            "conflicts_kps": conflicts_kps,
            "cpu_steal_pct": cpu_steal_pct,
            "cpu_mhz": if cpu_mhz > 0.0 { json!(cpu_mhz) } else { Value::Null },
            "verified_leaves": cum_verified_leaves,
        });
        if let Err(e) = self.emit_datasets(json!({"stage3_passes": [row]}), "running") {
            eprintln!("[VISUALIS] emit_stage3_pass failed: {e}");
        }
    }

    fn emit_stage3_final(&self, s3: &Stage3Result) {
        let make_row = |p: &Stage3PartResult| {
            json!({
                "part": p.label,
                "pin_mode": p.pin_mode,
                "passes": p.passes,
                "p50_pass_s": p.p50_pass_s,
                "p95_pass_s": p.p95_pass_s,
                "drift_pct": p.thermal_drift_pct,
                "eff_par": p.eff_par,
                "leaves_per_min": p.leaves_per_min,
                "steal_pct": p.cpu_steal_pct,
                "avg_mhz": if p.avg_cpu_mhz > 0.0 { json!(p.avg_cpu_mhz) } else { Value::Null },
            })
        };
        let rows = json!([make_row(&s3.part_3a_pinned), make_row(&s3.part_3b_unpinned)]);
        if let Err(e) = self.emit_datasets(json!({"stage3_summary": rows}), "completed") {
            eprintln!("[VISUALIS] emit_stage3_final failed: {e}");
        }
    }
}

// ============================================================================
// Linux Affinity, rusage, /proc & /sys Helpers
// ============================================================================

#[derive(Clone, Copy)]
struct AffinityMask(libc::cpu_set_t);

fn get_current_affinity() -> Option<AffinityMask> {
    let mut set: libc::cpu_set_t = unsafe { std::mem::zeroed() };
    let rc = unsafe { libc::sched_getaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &mut set) };
    if rc == 0 {
        Some(AffinityMask(set))
    } else {
        None
    }
}

fn restore_affinity(mask: &AffinityMask) -> bool {
    unsafe { libc::sched_setaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &mask.0) == 0 }
}

fn pin_current_thread(cpu: usize) -> bool {
    if cpu >= 1024 {
        return false;
    }
    let mut set: libc::cpu_set_t = unsafe { std::mem::zeroed() };
    unsafe {
        libc::CPU_ZERO(&mut set);
        libc::CPU_SET(cpu, &mut set);
        libc::sched_setaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &set) == 0
    }
}

fn parse_cpu_list(s: &str) -> Vec<usize> {
    let mut out = Vec::new();
    for part in s.trim().split(',') {
        let p = part.trim();
        if p.is_empty() {
            continue;
        }
        if let Some((a, b)) = p.split_once('-') {
            if let (Ok(lo), Ok(hi)) = (a.parse::<usize>(), b.parse::<usize>()) {
                for c in lo..=hi {
                    out.push(c);
                }
            }
        } else if let Ok(c) = p.parse::<usize>() {
            out.push(c);
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Discover physical-first CPU ordering (matching `frontier-orch/src/pin.rs`).
fn discover_physical_cpus() -> (usize, usize, Vec<usize>) {
    let online = fs::read_to_string("/sys/devices/system/cpu/online")
        .map(|s| parse_cpu_list(&s))
        .unwrap_or_else(|_| (0..thread::available_parallelism().map(|n| n.get()).unwrap_or(1)).collect());
    let mut phys_primaries: BTreeSet<usize> = BTreeSet::new();
    for &c in &online {
        let sib_path = format!("/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list");
        let sibs = fs::read_to_string(&sib_path)
            .map(|s| parse_cpu_list(&s))
            .unwrap_or_else(|_| vec![c]);
        let primary = sibs.first().copied().unwrap_or(c);
        phys_primaries.insert(primary);
    }
    let phys_count = phys_primaries.len();
    let logical_count = online.len();
    let mut ordered: Vec<usize> = phys_primaries.iter().copied().collect();
    for &c in &online {
        if !phys_primaries.contains(&c) {
            ordered.push(c);
        }
    }
    (phys_count, logical_count, ordered)
}

fn read_proc_stat_cpu() -> CpuStatTicks {
    let Ok(txt) = fs::read_to_string("/proc/stat") else {
        return CpuStatTicks::default();
    };
    for line in txt.lines() {
        if let Some(rest) = line.strip_prefix("cpu ") {
            let nums: Vec<u64> = rest
                .split_whitespace()
                .filter_map(|t| t.parse::<u64>().ok())
                .collect();
            return CpuStatTicks {
                user: nums.first().copied().unwrap_or(0),
                nice: nums.get(1).copied().unwrap_or(0),
                system: nums.get(2).copied().unwrap_or(0),
                idle: nums.get(3).copied().unwrap_or(0),
                iowait: nums.get(4).copied().unwrap_or(0),
                irq: nums.get(5).copied().unwrap_or(0),
                softirq: nums.get(6).copied().unwrap_or(0),
                steal: nums.get(7).copied().unwrap_or(0),
            };
        }
    }
    CpuStatTicks::default()
}

fn sample_cpu_mhz() -> (f64, String) {
    // Prefer scaling_cur_freq (true live hardware frequency on bare metal)
    let mut freqs_mhz = Vec::new();
    for c in 0..256usize {
        let p = format!("/sys/devices/system/cpu/cpu{c}/cpufreq/scaling_cur_freq");
        if let Ok(s) = fs::read_to_string(&p) {
            if let Ok(khz) = s.trim().parse::<f64>() {
                if khz > 0.0 {
                    freqs_mhz.push(khz / 1000.0);
                }
            }
        } else if c > 32 && freqs_mhz.is_empty() {
            break;
        }
    }
    if !freqs_mhz.is_empty() {
        let avg = freqs_mhz.iter().sum::<f64>() / freqs_mhz.len() as f64;
        return (avg, "cpufreq/scaling_cur_freq".to_string());
    }
    // Fallback to /proc/cpuinfo
    if let Ok(txt) = fs::read_to_string("/proc/cpuinfo") {
        let mut vals = Vec::new();
        for line in txt.lines() {
            if line.starts_with("cpu MHz") {
                if let Some((_, rhs)) = line.split_once(':') {
                    if let Ok(v) = rhs.trim().parse::<f64>() {
                        vals.push(v);
                    }
                }
            }
        }
        if !vals.is_empty() {
            let avg = vals.iter().sum::<f64>() / vals.len() as f64;
            return (avg, "/proc/cpuinfo".to_string());
        }
    }
    (0.0, "unavailable".to_string())
}

fn detect_hostname(override_name: Option<String>) -> String {
    let raw = if let Some(h) = override_name {
        h
    } else {
        let mut buf = [0u8; 256];
        let rc = unsafe { libc::gethostname(buf.as_mut_ptr() as *mut libc::c_char, buf.len()) };
        if rc == 0 {
            let cstr = unsafe { CStr::from_ptr(buf.as_ptr() as *const libc::c_char) };
            cstr.to_string_lossy().trim().to_string()
        } else {
            fs::read_to_string("/etc/hostname")
                .map(|s| s.trim().to_string())
                .unwrap_or_else(|_| "unknown-host".to_string())
        }
    };
    let short = raw.split('.').next().unwrap_or(&raw);
    let sanitized: String = short
        .chars()
        .map(|ch| {
            if ch.is_ascii_alphanumeric() || ch == '-' || ch == '_' {
                ch
            } else {
                '-'
            }
        })
        .collect();
    if sanitized.is_empty() {
        "unknown-host".to_string()
    } else {
        sanitized
    }
}

fn utc_now_iso() -> String {
    let out = Command::new("date")
        .args(["-u", "+%Y-%m-%dT%H:%M:%SZ"])
        .output();
    if let Ok(o) = out {
        if o.status.success() {
            return String::from_utf8_lossy(&o.stdout).trim().to_string();
        }
    }
    "unknown".to_string()
}

fn git_head_short(repo_root: &Path) -> String {
    let out = Command::new("git")
        .arg("-C")
        .arg(repo_root)
        .args(["rev-parse", "--short=12", "HEAD"])
        .output();
    if let Ok(o) = out {
        if o.status.success() {
            return String::from_utf8_lossy(&o.stdout).trim().to_string();
        }
    }
    "unknown".to_string()
}

fn sha256_file(path: &Path) -> Result<String, String> {
    let mut f = File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
    let mut hasher = Sha256::new();
    let mut buf = vec![0u8; 256 * 1024];
    loop {
        let n = f.read(&mut buf).map_err(|e| e.to_string())?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    Ok(hex_bytes(&hasher.finalize()))
}

fn hex_bytes(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(s, "{:02x}", b);
    }
    s
}

fn percentile_sorted(sorted: &[f64], p: f64) -> f64 {
    if sorted.is_empty() {
        return 0.0;
    }
    if sorted.len() == 1 {
        return sorted[0];
    }
    let idx = p.clamp(0.0, 1.0) * (sorted.len() - 1) as f64;
    let lo = idx.floor() as usize;
    let hi = idx.ceil() as usize;
    let frac = idx - lo as f64;
    sorted[lo] * (1.0 - frac) + sorted[hi] * frac
}

fn read_trimmed(path: &str) -> String {
    fs::read_to_string(path)
        .map(|s| s.trim().to_string())
        .unwrap_or_else(|_| "unavailable".to_string())
}

// ============================================================================
// Stage 0 — Host, Topology & Virtualization Fingerprint
// ============================================================================

fn read_cpu_cache_fingerprint(cpu_id: usize) -> CpuCacheFingerprint {
    let core_id = read_trimmed(&format!(
        "/sys/devices/system/cpu/cpu{cpu_id}/topology/core_id"
    ));
    let physical_package_id = read_trimmed(&format!(
        "/sys/devices/system/cpu/cpu{cpu_id}/topology/physical_package_id"
    ));
    let thread_siblings_list = read_trimmed(&format!(
        "/sys/devices/system/cpu/cpu{cpu_id}/topology/thread_siblings_list"
    ));
    let mut caches = Vec::new();
    for idx in 0..8 {
        let base = format!("/sys/devices/system/cpu/cpu{cpu_id}/cache/index{idx}");
        if !Path::new(&base).exists() {
            continue;
        }
        caches.push(CacheLevelInfo {
            index: format!("index{idx}"),
            level: read_trimmed(&format!("{base}/level")),
            cache_type: read_trimmed(&format!("{base}/type")),
            size: read_trimmed(&format!("{base}/size")),
            shared_cpu_list: read_trimmed(&format!("{base}/shared_cpu_list")),
        });
    }
    CpuCacheFingerprint {
        cpu_id,
        core_id,
        physical_package_id,
        thread_siblings_list,
        caches,
    }
}

fn run_stage0(hostname: &str) -> Stage0Fingerprint {
    eprintln!("[Stage 0] Collecting host, topology & virtualization fingerprint...");
    let baseline_stat = read_proc_stat_cpu();

    let kernel_release = {
        let mut uts: libc::utsname = unsafe { std::mem::zeroed() };
        if unsafe { libc::uname(&mut uts) } == 0 {
            unsafe { CStr::from_ptr(uts.release.as_ptr()) }
                .to_string_lossy()
                .to_string()
        } else {
            "unknown".to_string()
        }
    };

    let virt_detect = Command::new("systemd-detect-virt")
        .output()
        .ok()
        .map(|o| {
            let s = String::from_utf8_lossy(&o.stdout).trim().to_string();
            if s.is_empty() {
                "none".to_string()
            } else {
                s
            }
        })
        .unwrap_or_else(|| "unavailable".to_string());

    let dmi_product_name = read_trimmed("/sys/class/dmi/id/product_name");
    let dmi_sys_vendor = read_trimmed("/sys/class/dmi/id/sys_vendor");

    let cpu_model = fs::read_to_string("/proc/cpuinfo")
        .ok()
        .and_then(|txt| {
            txt.lines()
                .find(|l| l.starts_with("model name"))
                .and_then(|l| l.split_once(':'))
                .map(|(_, v)| v.trim().to_string())
        })
        .unwrap_or_else(|| "unknown".to_string());

    let (physical_cores, logical_threads, physical_cpu_order) = discover_physical_cpus();

    let mut lscpu_summary = BTreeMap::new();
    let wanted_keys = [
        "Architecture",
        "Model name",
        "CPU(s)",
        "Thread(s) per core",
        "Core(s) per socket",
        "Socket(s)",
        "Virtualization",
        "Hypervisor vendor",
        "Virtualization type",
        "L1d cache",
        "L1i cache",
        "L2 cache",
        "L3 cache",
        "NUMA node(s)",
        "NUMA node0 CPU(s)",
    ];
    if let Ok(out) = Command::new("lscpu").env("LC_ALL", "C").output() {
        let txt = String::from_utf8_lossy(&out.stdout);
        for line in txt.lines() {
            if let Some((k, v)) = line.split_once(':') {
                let kt = k.trim();
                if wanted_keys.contains(&kt) {
                    lscpu_summary.insert(kt.to_string(), v.trim().to_string());
                }
            }
        }
    }

    let cpu0_cache = read_cpu_cache_fingerprint(0);
    let cpu8_cache = read_cpu_cache_fingerprint(8);

    #[cfg(any(target_arch = "x86", target_arch = "x86_64"))]
    let isa_flags = IsaFlags {
        avx512f: std::arch::is_x86_feature_detected!("avx512f"),
        avx512bw: std::arch::is_x86_feature_detected!("avx512bw"),
        avx512vl: std::arch::is_x86_feature_detected!("avx512vl"),
        avx512vbmi: std::arch::is_x86_feature_detected!("avx512vbmi"),
        avx512bitalg: std::arch::is_x86_feature_detected!("avx512bitalg"),
        avx512vpopcntdq: std::arch::is_x86_feature_detected!("avx512vpopcntdq"),
        popcnt: std::arch::is_x86_feature_detected!("popcnt"),
        bmi2: std::arch::is_x86_feature_detected!("bmi2"),
    };
    #[cfg(not(any(target_arch = "x86", target_arch = "x86_64")))]
    let isa_flags = IsaFlags {
        avx512f: false,
        avx512bw: false,
        avx512vl: false,
        avx512vbmi: false,
        avx512bitalg: false,
        avx512vpopcntdq: false,
        popcnt: false,
        bmi2: false,
    };

    let mut mem_total_kb = 0u64;
    let mut hugepages_total = 0u64;
    if let Ok(meminfo) = fs::read_to_string("/proc/meminfo") {
        for line in meminfo.lines() {
            if let Some(rest) = line.strip_prefix("MemTotal:") {
                mem_total_kb = rest
                    .split_whitespace()
                    .next()
                    .and_then(|s| s.parse::<u64>().ok())
                    .unwrap_or(0);
            } else if let Some(rest) = line.strip_prefix("HugePages_Total:") {
                hugepages_total = rest
                    .split_whitespace()
                    .next()
                    .and_then(|s| s.parse::<u64>().ok())
                    .unwrap_or(0);
            }
        }
    }

    let thp_enabled = read_trimmed("/sys/kernel/mm/transparent_hugepage/enabled");
    let thp_defrag = read_trimmed("/sys/kernel/mm/transparent_hugepage/defrag");
    let cpu_governor = read_trimmed("/sys/devices/system/cpu/cpu0/cpufreq/scaling_governor");
    let (idle_cpu_mhz, freq_source) = sample_cpu_mhz();

    Stage0Fingerprint {
        hostname: hostname.to_string(),
        timestamp_utc: utc_now_iso(),
        kernel_release,
        virt_detect,
        dmi_product_name,
        dmi_sys_vendor,
        cpu_model,
        physical_cores,
        logical_threads,
        physical_cpu_order,
        lscpu_summary,
        cpu0_cache,
        cpu8_cache,
        isa_flags,
        mem_total_gib: mem_total_kb as f64 / (1024.0 * 1024.0),
        hugepages_total,
        thp_enabled,
        thp_defrag,
        cpu_governor,
        idle_cpu_mhz,
        freq_source,
        baseline_stat,
    }
}

// ============================================================================
// Stage 1 — Nanosecond Micro-Benchmarks (Pointer-Chase Ladder + VMEXIT Probes)
// ============================================================================

#[repr(C, align(64))]
#[derive(Clone, Copy)]
struct CacheLine {
    next: usize,
    _pad: [usize; 7],
}

const _: () = assert!(std::mem::size_of::<CacheLine>() == 64);

/// Build a single-cycle permutation of length `n` via Sattolo's algorithm.
fn build_sattolo_cycle(n: usize, seed: u64) -> Vec<CacheLine> {
    assert!(n >= 2);
    let mut perm: Vec<usize> = (0..n).collect();
    let mut rng = StdRng::seed_from_u64(seed);
    for i in (1..n).rev() {
        let j = rng.gen_range(0..i);
        perm.swap(i, j);
    }
    let mut buf = Vec::with_capacity(n);
    for next in perm {
        buf.push(CacheLine { next, _pad: [0; 7] });
    }
    buf
}

#[inline(never)]
fn chase_pointer_loads(buf: &[CacheLine], start: usize, loads: usize) -> usize {
    let ptr = buf.as_ptr();
    let mut idx = start;
    let chunks = loads / 8;
    let rem = loads % 8;
    unsafe {
        for _ in 0..chunks {
            idx = (*ptr.add(idx)).next;
            idx = (*ptr.add(idx)).next;
            idx = (*ptr.add(idx)).next;
            idx = (*ptr.add(idx)).next;
            idx = (*ptr.add(idx)).next;
            idx = (*ptr.add(idx)).next;
            idx = (*ptr.add(idx)).next;
            idx = (*ptr.add(idx)).next;
        }
        for _ in 0..rem {
            idx = (*ptr.add(idx)).next;
        }
    }
    black_box(idx)
}

fn run_ladder_mode(
    mode_name: &str,
    pin_cpu: Option<usize>,
    orig_mask: Option<&AffinityMask>,
    smoke: bool,
) -> LadderModeResult {
    if let Some(cpu) = pin_cpu {
        assert!(pin_current_thread(cpu), "Failed to pin to CPU {cpu}");
    } else if let Some(mask) = orig_mask {
        let _ = restore_affinity(mask);
    }

    let stat0 = read_proc_stat_cpu();
    let t_mode = Instant::now();
    let mut points = Vec::with_capacity(LADDER_SPECS.len());

    for &(label, size_bytes, full_loads, smoke_loads) in LADDER_SPECS {
        let n_lines = size_bytes / std::mem::size_of::<CacheLine>();
        let total_loads = if smoke { smoke_loads } else { full_loads };
        let trial_loads = (total_loads / PTR_CHASE_TRIALS).max(8);
        let actual_total = trial_loads * PTR_CHASE_TRIALS;

        let buf = build_sattolo_cycle(n_lines, PTR_CHASE_SEED ^ (size_bytes as u64));

        // Warmup pass so pages are faulted and cache/TLB reach steady state
        let warmup = (n_lines * 2).min(if smoke { 200_000 } else { 2_000_000 });
        let mut idx = chase_pointer_loads(&buf, 0, warmup);

        let mut ns_samples = Vec::with_capacity(PTR_CHASE_TRIALS);
        let t_sz = Instant::now();
        for _ in 0..PTR_CHASE_TRIALS {
            let t0 = Instant::now();
            idx = chase_pointer_loads(&buf, idx, trial_loads);
            let dt_ns = t0.elapsed().as_nanos() as f64;
            ns_samples.push(dt_ns / trial_loads as f64);
        }
        black_box(idx);
        let elapsed_s = t_sz.elapsed().as_secs_f64();
        ns_samples.sort_by(|a, b| a.total_cmp(b));
        let median_ns = percentile_sorted(&ns_samples, 0.50);
        let min_ns = ns_samples[0];
        let max_ns = *ns_samples.last().unwrap();
        let mean_ns = ns_samples.iter().sum::<f64>() / ns_samples.len() as f64;

        eprintln!(
            "  [Stage 1A | {:8}] {:>7}: median={:6.2} ns/load (min={:.2}, max={:.2}) [{:.2}s]",
            mode_name, label, median_ns, min_ns, max_ns, elapsed_s
        );

        points.push(LadderPoint {
            size_label: label.to_string(),
            size_bytes,
            total_loads: actual_total,
            median_ns,
            min_ns,
            max_ns,
            mean_ns,
            elapsed_s,
        });
    }

    let elapsed_s = t_mode.elapsed().as_secs_f64();
    let stat1 = read_proc_stat_cpu();
    LadderModeResult {
        mode: mode_name.to_string(),
        pin_cpu,
        elapsed_s,
        steal_pct: stat1.steal_pct_since(stat0),
        points,
    }
}

fn run_vmexit_probes(
    self_exe: &Path,
    tmp_dir: &Path,
    orig_mask: Option<&AffinityMask>,
    smoke: bool,
) -> Result<VmexitProbes, String> {
    let pin_cpu = Some(0usize);
    assert!(pin_current_thread(0), "Failed to pin to CPU 0 for VMEXIT probes");

    let stat0 = read_proc_stat_cpu();
    let t_all = Instant::now();

    let cg_calls = if smoke { 100_000 } else { CLOCK_GETTIME_CALLS };
    let gp_calls = if smoke { 50_000 } else { GETPID_CALLS };
    let mm_iters = if smoke { 40 } else { MMAP_TOUCH_ITERS };
    let sp_iters = if smoke { 40 } else { SPAWN_WAIT_ITERS };
    let io_iters = if smoke { 20 } else { TMPFILE_IO_ITERS };

    // 1. clock_gettime(CLOCK_MONOTONIC)
    let mut ts = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    for _ in 0..10_000 {
        unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut ts) };
    }
    let t0 = Instant::now();
    let mut acc_cg: i64 = 0;
    for _ in 0..cg_calls {
        unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut ts) };
        acc_cg ^= ts.tv_nsec as i64;
    }
    black_box(acc_cg);
    let clock_gettime_ns_per_call = t0.elapsed().as_nanos() as f64 / cg_calls as f64;

    // 2. Raw getpid syscall (bypasses any libc cache)
    for _ in 0..5_000 {
        let _ = black_box(unsafe { libc::syscall(libc::SYS_getpid) });
    }
    let t0 = Instant::now();
    let mut acc_gp: i64 = 0;
    for _ in 0..gp_calls {
        acc_gp ^= unsafe { libc::syscall(libc::SYS_getpid) } as i64;
    }
    black_box(acc_gp);
    let getpid_ns_per_call = t0.elapsed().as_nanos() as f64 / gp_calls as f64;

    // 3. Anonymous 4 MiB mmap + touch every 4 KiB page + munmap
    let t0 = Instant::now();
    let mut acc_mm: u8 = 0;
    for iter in 0..mm_iters {
        let ptr = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                MMAP_TOUCH_BYTES,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if ptr == libc::MAP_FAILED {
            return Err("mmap failed during VMEXIT page-fault probe".to_string());
        }
        let slice = unsafe { std::slice::from_raw_parts_mut(ptr as *mut u8, MMAP_TOUCH_BYTES) };
        let val = (iter & 0xff) as u8;
        let mut off = 0usize;
        while off < MMAP_TOUCH_BYTES {
            slice[off] = val;
            off += 4096;
        }
        acc_mm ^= slice[MMAP_TOUCH_BYTES - 4096];
        black_box(acc_mm);
        let rc = unsafe { libc::munmap(ptr, MMAP_TOUCH_BYTES) };
        if rc != 0 {
            return Err("munmap failed during VMEXIT page-fault probe".to_string());
        }
    }
    let mmap_dt_ns = t0.elapsed().as_nanos() as f64;
    let mmap_touch_us_per_op = (mmap_dt_ns / 1000.0) / mm_iters as f64;
    let pages_per_op = (MMAP_TOUCH_BYTES / 4096) as f64;
    let mmap_touch_ns_per_4k_page = mmap_dt_ns / (mm_iters as f64 * pages_per_op);

    // 4. Child process spawn+wait (`virt-bench --noop`)
    let t0 = Instant::now();
    for _ in 0..sp_iters {
        let st = Command::new(self_exe)
            .arg("--noop")
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .map_err(|e| format!("spawn noop failed: {e}"))?;
        if !st.success() {
            return Err(format!("noop child exited with {st}"));
        }
    }
    let spawn_wait_us_per_spawn = (t0.elapsed().as_nanos() as f64 / 1000.0) / sp_iters as f64;

    // 5. Temp file 1 MiB write + sequential read + unlink in work/virt-bench-tmp/
    let payload: Vec<u8> = (0..TMPFILE_IO_BYTES)
        .map(|i| ((i.wrapping_mul(31).wrapping_add(17)) & 0xff) as u8)
        .collect();
    let mut read_buf = vec![0u8; TMPFILE_IO_BYTES];
    let probe_file = tmp_dir.join(format!("io_probe_{}.bin", std::process::id()));
    let t0 = Instant::now();
    let mut acc_io: u8 = 0;
    for _ in 0..io_iters {
        {
            let mut f = File::create(&probe_file).map_err(|e| e.to_string())?;
            f.write_all(&payload).map_err(|e| e.to_string())?;
        }
        {
            let mut f = File::open(&probe_file).map_err(|e| e.to_string())?;
            f.read_exact(&mut read_buf).map_err(|e| e.to_string())?;
            acc_io ^= read_buf[0] ^ read_buf[TMPFILE_IO_BYTES - 1];
        }
        fs::remove_file(&probe_file).map_err(|e| e.to_string())?;
    }
    black_box(acc_io);
    let tmpfile_io_us_per_op = (t0.elapsed().as_nanos() as f64 / 1000.0) / io_iters as f64;

    let elapsed_s = t_all.elapsed().as_secs_f64();
    let stat1 = read_proc_stat_cpu();
    if let Some(mask) = orig_mask {
        let _ = restore_affinity(mask);
    }

    eprintln!(
        "  [Stage 1B | VMEXIT  ] clock_gettime={:.1}ns | getpid={:.1}ns | mmap4M={:.1}us | spawn={:.1}us | io1M={:.1}us [{:.2}s]",
        clock_gettime_ns_per_call,
        getpid_ns_per_call,
        mmap_touch_us_per_op,
        spawn_wait_us_per_spawn,
        tmpfile_io_us_per_op,
        elapsed_s
    );

    Ok(VmexitProbes {
        pin_cpu,
        clock_gettime_calls: cg_calls,
        clock_gettime_ns_per_call,
        getpid_calls: gp_calls,
        getpid_ns_per_call,
        mmap_touch_iters: mm_iters,
        mmap_touch_bytes: MMAP_TOUCH_BYTES,
        mmap_touch_us_per_op,
        mmap_touch_ns_per_4k_page,
        spawn_wait_iters: sp_iters,
        spawn_wait_us_per_spawn,
        tmpfile_io_iters: io_iters,
        tmpfile_io_bytes: TMPFILE_IO_BYTES,
        tmpfile_io_us_per_op,
        elapsed_s,
        steal_pct: stat1.steal_pct_since(stat0),
    })
}

fn run_stage1(
    self_exe: &Path,
    tmp_dir: &Path,
    orig_mask: Option<&AffinityMask>,
    smoke: bool,
) -> Result<Stage1Result, String> {
    eprintln!("[Stage 1] Running nanosecond cache/TLB ladder & VMEXIT probes...");
    let stat0 = read_proc_stat_cpu();
    let t0 = Instant::now();

    let mut ladder = Vec::with_capacity(3);
    ladder.push(run_ladder_mode("core0", Some(0), orig_mask, smoke));
    ladder.push(run_ladder_mode("core8", Some(8), orig_mask, smoke));
    ladder.push(run_ladder_mode("unpinned", None, orig_mask, smoke));

    let vmexit_probes = run_vmexit_probes(self_exe, tmp_dir, orig_mask, smoke)?;

    let elapsed_s = t0.elapsed().as_secs_f64();
    let stat1 = read_proc_stat_cpu();
    Ok(Stage1Result {
        elapsed_s,
        steal_pct: stat1.steal_pct_since(stat0),
        ladder,
        vmexit_probes,
    })
}

// ============================================================================
// Deterministic CNF Materialization & SAT/LRAT Runner
// ============================================================================

#[derive(Deserialize)]
struct BaseMeta {
    n_vars: usize,
    n_base_clauses: usize,
}

#[derive(Deserialize)]
struct ContractionJson {
    n_vars: usize,
    clauses: Vec<Vec<i32>>,
}

struct CnfBundle {
    kg3_cnfs: Vec<PathBuf>,
    ss3_cnfs: Vec<PathBuf>,
    bundle_sha256: String,
}

fn materialize_cnf_bundle(
    repo_root: &Path,
    specs_dir: &Path,
    tmp_dir: &Path,
) -> Result<CnfBundle, String> {
    eprintln!("[Setup] Materializing deterministic kg3_f2_r14_m1 (v4) & ss3_f2_r11 (symbolic) CNFs...");
    let t0 = Instant::now();
    let base_cache = tmp_dir.join("base_cache");
    let cnf_dir = tmp_dir.join("cnfs");
    fs::create_dir_all(&base_cache).map_err(|e| e.to_string())?;
    fs::create_dir_all(&cnf_dir).map_err(|e| e.to_string())?;

    let export_script = repo_root.join("tools/export_target_base_cnf.py");
    let contr_script = repo_root.join("tools/contraction_tight.py");

    // 1. Export base CNFs for kg3 (0..5) and ss3 (0..37) in parallel
    let kg3_bstr = (0..KG3_BRANCHES)
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let ss3_bstr = (0..SS3_BRANCHES)
        .map(|b| b.to_string())
        .collect::<Vec<_>>()
        .join(",");

    let export_one = |tid: &str, bstr: &str| -> Result<(), String> {
        let out = Command::new("python3")
            .arg(&export_script)
            .args([
                "export",
                "--target-id",
                tid,
                "--cache-dir",
                &specs_dir.to_string_lossy(),
                "--out-dir",
                &base_cache.to_string_lossy(),
                "--branches",
                bstr,
                "--assume-minimal",
                "1",
            ])
            .output()
            .map_err(|e| format!("export_target_base_cnf.py ({tid}): {e}"))?;
        if !out.status.success() {
            return Err(format!(
                "export_target_base_cnf.py ({tid}) failed: {}",
                String::from_utf8_lossy(&out.stderr)
            ));
        }
        Ok(())
    };

    thread::scope(|s| -> Result<(), String> {
        let h1 = s.spawn(|| export_one(KG3_TARGET, &kg3_bstr));
        let h2 = s.spawn(|| export_one(SS3_TARGET, &ss3_bstr));
        h1.join().map_err(|_| "export kg3 thread panicked".to_string())??;
        h2.join().map_err(|_| "export ss3 thread panicked".to_string())??;
        Ok(())
    })?;

    // 2. Materialize symbolic contraction CNFs in parallel across up to 16 workers
    let mut jobs: Vec<(String, usize, String)> = Vec::with_capacity(KG3_BRANCHES + SS3_BRANCHES);
    for b in 0..KG3_BRANCHES {
        jobs.push((KG3_TARGET.to_string(), b, KG3_ENCODING.to_string()));
    }
    for b in 0..SS3_BRANCHES {
        jobs.push((SS3_TARGET.to_string(), b, SS3_ENCODING.to_string()));
    }

    let (tx_job, rx_job) = bounded(jobs.len());
    let (tx_res, rx_res) = bounded::<Result<(String, usize, PathBuf, String), String>>(jobs.len());
    for job in jobs {
        let _ = tx_job.send(job);
    }
    drop(tx_job);

    let n_setup_workers = thread::available_parallelism()
        .map(|n| n.get().min(16))
        .unwrap_or(4);

    thread::scope(|s| {
        for _ in 0..n_setup_workers {
            let rx = rx_job.clone();
            let tx = tx_res.clone();
            let contr_p = &contr_script;
            let specs_p = specs_dir;
            let base_p = &base_cache;
            let cnf_p = &cnf_dir;
            s.spawn(move || {
                while let Ok((tid, bid, enc)) = rx.recv() {
                    let res = (|| -> Result<(String, usize, PathBuf, String), String> {
                        let out = Command::new("python3")
                            .arg(contr_p)
                            .args([
                                "--target-id",
                                &tid,
                                "--branch",
                                &bid.to_string(),
                                "--encoding",
                                &enc,
                                "--assume-minimal",
                                "1",
                                "--cache-dir",
                                &specs_p.to_string_lossy(),
                                "--base-cnf-cache",
                                &base_p.to_string_lossy(),
                            ])
                            .output()
                            .map_err(|e| format!("contraction_tight.py ({tid} b{bid}): {e}"))?;
                        if !out.status.success() {
                            return Err(format!(
                                "contraction_tight.py ({tid} b{bid}) failed: {}",
                                String::from_utf8_lossy(&out.stderr)
                            ));
                        }
                        let contr: ContractionJson =
                            serde_json::from_slice(&out.stdout).map_err(|e| e.to_string())?;
                        let stem = format!("{tid}_b{bid:03}_m1");
                        let meta_txt = fs::read_to_string(base_p.join(format!("{stem}.meta.json")))
                            .map_err(|e| e.to_string())?;
                        let meta: BaseMeta =
                            serde_json::from_str(&meta_txt).map_err(|e| e.to_string())?;
                        let body = fs::read(base_p.join(format!("{stem}.body")))
                            .map_err(|e| e.to_string())?;

                        let n_vars = contr.n_vars.max(meta.n_vars);
                        let n_clauses = meta.n_base_clauses + contr.clauses.len();
                        let out_cnf = cnf_p.join(format!("{tid}_b{bid:03}.cnf"));
                        {
                            let f = File::create(&out_cnf).map_err(|e| e.to_string())?;
                            let mut w = BufWriter::with_capacity(256 * 1024, f);
                            writeln!(w, "p cnf {n_vars} {n_clauses}")
                                .map_err(|e| e.to_string())?;
                            w.write_all(&body).map_err(|e| e.to_string())?;
                            for cl in &contr.clauses {
                                for &lit in cl {
                                    write!(w, "{lit} ").map_err(|e| e.to_string())?;
                                }
                                writeln!(w, "0").map_err(|e| e.to_string())?;
                            }
                            w.flush().map_err(|e| e.to_string())?;
                        }
                        let digest = sha256_file(&out_cnf)?;
                        Ok((tid, bid, out_cnf, digest))
                    })();
                    let _ = tx.send(res);
                }
            });
        }
        drop(tx_res);
    });

    let mut kg3_map: BTreeMap<usize, (PathBuf, String)> = BTreeMap::new();
    let mut ss3_map: BTreeMap<usize, (PathBuf, String)> = BTreeMap::new();
    for item in rx_res {
        let (tid, bid, path, digest) = item?;
        if tid == KG3_TARGET {
            kg3_map.insert(bid, (path, digest));
        } else {
            ss3_map.insert(bid, (path, digest));
        }
    }
    assert_eq!(kg3_map.len(), KG3_BRANCHES);
    assert_eq!(ss3_map.len(), SS3_BRANCHES);

    let mut hasher = Sha256::new();
    let mut kg3_cnfs = Vec::with_capacity(KG3_BRANCHES);
    for (bid, (p, d)) in kg3_map {
        hasher.update(format!("{KG3_TARGET}:{bid}:{d}\n").as_bytes());
        kg3_cnfs.push(p);
    }
    let mut ss3_cnfs = Vec::with_capacity(SS3_BRANCHES);
    for (bid, (p, d)) in ss3_map {
        hasher.update(format!("{SS3_TARGET}:{bid}:{d}\n").as_bytes());
        ss3_cnfs.push(p);
    }
    let bundle_sha256 = hex_bytes(&hasher.finalize());
    eprintln!(
        "[Setup] Materialized 42 CNFs in {:.2}s (bundle SHA-256: {})",
        t0.elapsed().as_secs_f64(),
        &bundle_sha256[..16]
    );

    Ok(CnfBundle {
        kg3_cnfs,
        ss3_cnfs,
        bundle_sha256,
    })
}

/// Verify `lrat-check-frontier` soundness controls (valid UNSAT passes, vacuous SAT fails).
fn verify_lrat_checker_controls(checker: &Path, tmp_dir: &Path) -> Result<(), String> {
    let sat_cnf = tmp_dir.join("ctrl_sat.cnf");
    let unsat_cnf = tmp_dir.join("ctrl_unsat.cnf");
    let bad_lrat = tmp_dir.join("ctrl_bad.lrat");
    let good_lrat = tmp_dir.join("ctrl_good.lrat");
    fs::write(&sat_cnf, "p cnf 1 1\n1 0\n").map_err(|e| e.to_string())?;
    fs::write(&unsat_cnf, "p cnf 1 2\n1 0\n-1 0\n").map_err(|e| e.to_string())?;
    fs::write(&bad_lrat, "2 0 1 0\n").map_err(|e| e.to_string())?;
    fs::write(&good_lrat, "3 0 1 2 0\n").map_err(|e| e.to_string())?;

    let good = Command::new(checker)
        .args([&unsat_cnf, &good_lrat])
        .output()
        .map_err(|e| format!("lrat-check-frontier control failed: {e}"))?;
    let good_txt = String::from_utf8_lossy(&good.stdout);
    let good_ok = good.status.success()
        && good_txt
            .lines()
            .any(|l| l.trim() == "c VERIFIED" || l.trim() == "s VERIFIED");

    let bad = Command::new(checker)
        .args([&sat_cnf, &bad_lrat])
        .output()
        .map_err(|e| format!("lrat-check-frontier negative control failed: {e}"))?;
    let bad_txt = String::from_utf8_lossy(&bad.stdout);
    let bad_ok = !bad.status.success()
        && bad_txt
            .lines()
            .any(|l| l.trim() == "c NOT VERIFIED" || l.trim() == "s NOT VERIFIED");

    let _ = fs::remove_file(&sat_cnf);
    let _ = fs::remove_file(&unsat_cnf);
    let _ = fs::remove_file(&bad_lrat);
    let _ = fs::remove_file(&good_lrat);

    if !good_ok || !bad_ok {
        return Err(format!(
            "lrat-check-frontier control check failed (good_ok={good_ok}, bad_ok={bad_ok})"
        ));
    }
    Ok(())
}

struct ChildExecResult {
    exit_code: i32,
    wall_s: f64,
    user_cpu_s: f64,
    sys_cpu_s: f64,
    stdout: String,
    stderr: String,
}

fn run_pinned_child_wait4(
    exe: &Path,
    args: &[&str],
    pin_cpu: Option<usize>,
    stdout_path: &Path,
    stderr_path: &Path,
) -> Result<ChildExecResult, String> {
    let sout = File::create(stdout_path).map_err(|e| e.to_string())?;
    let serr = File::create(stderr_path).map_err(|e| e.to_string())?;

    let mut cmd = Command::new(exe);
    cmd.args(args)
        .env_remove("VISUALIS_SPOOL")
        .stdin(Stdio::null())
        .stdout(Stdio::from(sout))
        .stderr(Stdio::from(serr));

    if let Some(cpu) = pin_cpu {
        unsafe {
            cmd.pre_exec(move || {
                let _ = pin_current_thread(cpu);
                Ok(())
            });
        }
    }

    let t0 = Instant::now();
    let child = cmd
        .spawn()
        .map_err(|e| format!("spawn {} failed: {e}", exe.display()))?;
    let pid = child.id() as libc::pid_t;

    let mut status: libc::c_int = 0;
    let mut ru: libc::rusage = unsafe { std::mem::zeroed() };
    loop {
        let ret = unsafe { libc::wait4(pid, &mut status, 0, &mut ru) };
        if ret == pid {
            break;
        }
        if ret < 0 {
            let err = std::io::Error::last_os_error();
            if err.kind() == std::io::ErrorKind::Interrupted {
                continue;
            }
            return Err(format!("wait4({pid}) failed: {err}"));
        }
    }
    let wall_s = t0.elapsed().as_secs_f64();
    let user_cpu_s = ru.ru_utime.tv_sec as f64 + (ru.ru_utime.tv_usec as f64) * 1e-6;
    let sys_cpu_s = ru.ru_stime.tv_sec as f64 + (ru.ru_stime.tv_usec as f64) * 1e-6;

    let exit_code = if libc::WIFEXITED(status) {
        libc::WEXITSTATUS(status)
    } else if libc::WIFSIGNALED(status) {
        -libc::WTERMSIG(status)
    } else {
        -1
    };

    let stdout = fs::read_to_string(stdout_path).unwrap_or_default();
    let stderr = fs::read_to_string(stderr_path).unwrap_or_default();
    let _ = fs::remove_file(stdout_path);
    let _ = fs::remove_file(stderr_path);

    Ok(ChildExecResult {
        exit_code,
        wall_s,
        user_cpu_s,
        sys_cpu_s,
        stdout,
        stderr,
    })
}

fn parse_nodus_stats(stdout: &str) -> (u64, u64) {
    let mut conflicts = 0u64;
    let mut props = 0u64;
    for line in stdout.lines() {
        if line.starts_with("c nodus time:") {
            for part in line.split('|') {
                let p = part.trim();
                if let Some(rest) = p.strip_prefix("conflicts:") {
                    conflicts = rest
                        .split_whitespace()
                        .next()
                        .and_then(|s| s.parse::<u64>().ok())
                        .unwrap_or(0);
                } else if let Some(rest) = p.strip_prefix("props:") {
                    props = rest
                        .split_whitespace()
                        .next()
                        .and_then(|s| s.parse::<u64>().ok())
                        .unwrap_or(0);
                }
            }
        }
    }
    (conflicts, props)
}

struct LeafSolveCheck {
    solve_wall_s: f64,
    check_wall_s: f64,
    solve_user_s: f64,
    solve_sys_s: f64,
    check_user_s: f64,
    check_sys_s: f64,
    conflicts: u64,
    props: u64,
    lrat_bytes: u64,
}

fn solve_and_verify_leaf(
    nodus_bin: &Path,
    checker_bin: &Path,
    cnf_path: &Path,
    tmp_dir: &Path,
    stem: &str,
    pin_cpu: Option<usize>,
) -> Result<LeafSolveCheck, String> {
    let lrat_path = tmp_dir.join(format!("{stem}.lrat"));
    let s_out = tmp_dir.join(format!("{stem}.sout"));
    let s_err = tmp_dir.join(format!("{stem}.serr"));
    let c_out = tmp_dir.join(format!("{stem}.cout"));
    let c_err = tmp_dir.join(format!("{stem}.cerr"));

    let cnf_s = cnf_path.to_string_lossy();
    let lrat_s = lrat_path.to_string_lossy();

    let solve = run_pinned_child_wait4(
        nodus_bin,
        &[&cnf_s, "--unsat", "--lrat", &lrat_s],
        pin_cpu,
        &s_out,
        &s_err,
    )?;

    if solve.exit_code != 20 {
        let _ = fs::remove_file(&lrat_path);
        return Err(format!(
            "frontier-nodus did not return UNSAT (20) on {}: code={}, stderr={}",
            cnf_path.display(),
            solve.exit_code,
            solve.stderr.trim()
        ));
    }

    let lrat_bytes = fs::metadata(&lrat_path).map(|m| m.len()).unwrap_or(0);
    let (conflicts, props) = parse_nodus_stats(&solve.stdout);

    let check = run_pinned_child_wait4(
        checker_bin,
        &[&cnf_s, &lrat_s],
        pin_cpu,
        &c_out,
        &c_err,
    )?;
    let _ = fs::remove_file(&lrat_path);

    let verified = check.exit_code == 0
        && check
            .stdout
            .lines()
            .any(|l| l.trim() == "c VERIFIED" || l.trim() == "s VERIFIED");
    if !verified {
        return Err(format!(
            "lrat-check-frontier FAILED on {}: code={}, stdout={}, stderr={}",
            cnf_path.display(),
            check.exit_code,
            check.stdout.trim(),
            check.stderr.trim()
        ));
    }

    Ok(LeafSolveCheck {
        solve_wall_s: solve.wall_s,
        check_wall_s: check.wall_s,
        solve_user_s: solve.user_cpu_s,
        solve_sys_s: solve.sys_cpu_s,
        check_user_s: check.user_cpu_s,
        check_sys_s: check.sys_cpu_s,
        conflicts,
        props,
        lrat_bytes,
    })
}

// ============================================================================
// Stage 2 — Single-Thread Real SAT + LRAT Locality Test
// ============================================================================

fn run_stage2(
    nodus_bin: &Path,
    checker_bin: &Path,
    bundle: &CnfBundle,
    tmp_dir: &Path,
    orig_mask: Option<&AffinityMask>,
    smoke: bool,
) -> Result<Stage2Result, String> {
    eprintln!("[Stage 2] Running single-thread kg3_f2_r14_m1 (v4) SAT + LRAT locality test...");
    let seq = if smoke { STAGE2_SMOKE_SEQ } else { STAGE2_BRANCH_SEQ };
    let stat0 = read_proc_stat_cpu();
    let t_stage = Instant::now();

    let modes_cfg: [(&str, Option<usize>); 3] =
        [("core0", Some(0)), ("core8", Some(8)), ("unpinned", None)];
    let mut modes = Vec::with_capacity(3);

    for (mode_name, pin_cpu) in modes_cfg {
        if let Some(mask) = orig_mask {
            let _ = restore_affinity(mask);
        }
        let m_stat0 = read_proc_stat_cpu();
        let t_mode = Instant::now();

        let mut solve_wall_s = 0.0;
        let mut check_wall_s = 0.0;
        let mut user_cpu_s = 0.0;
        let mut sys_cpu_s = 0.0;
        let mut conflicts = 0u64;
        let mut props = 0u64;
        let mut lrat_bytes = 0u64;
        let mut verified = 0usize;

        for (step, &bid) in seq.iter().enumerate() {
            let stem = format!("s2_{}_{}_{}", mode_name, step, std::process::id());
            let r = solve_and_verify_leaf(
                nodus_bin,
                checker_bin,
                &bundle.kg3_cnfs[bid],
                tmp_dir,
                &stem,
                pin_cpu,
            )?;
            solve_wall_s += r.solve_wall_s;
            check_wall_s += r.check_wall_s;
            user_cpu_s += r.solve_user_s + r.check_user_s;
            sys_cpu_s += r.solve_sys_s + r.check_sys_s;
            conflicts += r.conflicts;
            props += r.props;
            lrat_bytes += r.lrat_bytes;
            verified += 1;
        }

        let wall_s = t_mode.elapsed().as_secs_f64();
        let m_stat1 = read_proc_stat_cpu();
        let total_cpu_s = user_cpu_s + sys_cpu_s;
        let conflicts_per_s = if solve_wall_s > 0.0 {
            conflicts as f64 / solve_wall_s
        } else {
            0.0
        };
        let mprops_per_s = if solve_wall_s > 0.0 {
            (props as f64 / 1e6) / solve_wall_s
        } else {
            0.0
        };

        eprintln!(
            "  [Stage 2 | {:8}] wall={:.2}s (solve={:.2}s, chk={:.2}s) | cpu={:.2}s (u={:.2}, s={:.2}) | {:.0} conf/s | {:.2} Mprops/s | {}/{} VERIFIED",
            mode_name,
            wall_s,
            solve_wall_s,
            check_wall_s,
            total_cpu_s,
            user_cpu_s,
            sys_cpu_s,
            conflicts_per_s,
            mprops_per_s,
            verified,
            seq.len()
        );

        modes.push(Stage2ModeResult {
            mode: mode_name.to_string(),
            pin_cpu,
            leaves: seq.len(),
            verified_lrat: verified,
            wall_s,
            solve_wall_s,
            check_wall_s,
            user_cpu_s,
            sys_cpu_s,
            total_cpu_s,
            conflicts,
            conflicts_per_s,
            props,
            mprops_per_s,
            lrat_bytes,
            steal_pct: m_stat1.steal_pct_since(m_stat0),
        });
    }

    let elapsed_s = t_stage.elapsed().as_secs_f64();
    let stat1 = read_proc_stat_cpu();
    Ok(Stage2Result {
        elapsed_s,
        steal_pct: stat1.steal_pct_since(stat0),
        branch_seq: seq.to_vec(),
        modes,
    })
}

// ============================================================================
// Stage 3 — Sustained 16-Core Real Compute Workload
// ============================================================================

fn build_pass_queue(bundle: &CnfBundle, smoke: bool) -> Vec<PathBuf> {
    let kg3_reps = if smoke { 1 } else { STAGE3_KG3_REPS_PER_PASS };
    let ss3_reps = if smoke { 1 } else { STAGE3_SS3_REPS_PER_PASS };
    // Schedule longest roots first (LPT): b003 (~6.2s), b000 (~3.6s), b001 (~3.4s),
    // b002 (~1.95s), b004 (~1.58s), followed by fine-grained ss3_f2_r11 roots (~0.2s)
    // to keep all 16 cores saturated up to pass completion.
    let kg3_lpt_order = [3usize, 0, 1, 2, 4];
    let mut queue = Vec::with_capacity(kg3_reps * KG3_BRANCHES + ss3_reps * SS3_BRANCHES);
    for &bid in &kg3_lpt_order {
        for _ in 0..kg3_reps {
            queue.push(bundle.kg3_cnfs[bid].clone());
        }
    }
    for _ in 0..ss3_reps {
        for p in &bundle.ss3_cnfs {
            queue.push(p.clone());
        }
    }
    queue
}

#[allow(clippy::too_many_arguments)]
fn run_stage3_part(
    label: &str,
    pin_mode: &str,
    phys_cpus: &[usize],
    workers: usize,
    passes: usize,
    pass_num_offset: usize,
    verified_offset: usize,
    nodus_bin: &Path,
    checker_bin: &Path,
    bundle: &CnfBundle,
    tmp_dir: &Path,
    orig_mask: Option<&AffinityMask>,
    vis: Option<&VirtVisualisPublisher>,
    smoke: bool,
) -> Result<Stage3PartResult, String> {
    if let Some(mask) = orig_mask {
        let _ = restore_affinity(mask);
    }
    let pass_queue = build_pass_queue(bundle, smoke);
    let leaves_per_pass = pass_queue.len();
    let pin_enabled = pin_mode == "physical" && !phys_cpus.is_empty();

    eprintln!(
        "[Stage 3 | {}] Running {} passes x {} leaves ({} total) on {} workers (pin={})...",
        label,
        passes,
        leaves_per_pass,
        passes * leaves_per_pass,
        workers,
        pin_mode
    );

    // Background CPU frequency sampler during sustained load
    let stop_sampler = Arc::new(AtomicBool::new(false));
    let stop_c = Arc::clone(&stop_sampler);
    let sampler_handle = thread::spawn(move || {
        let mut samples = Vec::new();
        let mut src = String::new();
        while !stop_c.load(Ordering::Relaxed) {
            let (mhz, s) = sample_cpu_mhz();
            if mhz > 0.0 {
                samples.push(mhz);
                src = s;
            }
            thread::sleep(Duration::from_millis(500));
        }
        if samples.is_empty() {
            let (mhz, s) = sample_cpu_mhz();
            if mhz > 0.0 {
                samples.push(mhz);
                src = s;
            }
        }
        (samples, src)
    });

    let stat0 = read_proc_stat_cpu();
    let t_part = Instant::now();

    let mut per_pass = Vec::with_capacity(passes);
    let mut sum_solve_cpu = 0.0;
    let mut sum_check_cpu = 0.0;
    let mut sum_user_cpu = 0.0;
    let mut sum_sys_cpu = 0.0;
    let mut sum_conflicts = 0u64;
    let mut sum_props = 0u64;
    let mut sum_lrat_bytes = 0u64;
    let mut sum_verified = 0usize;

    for pass_idx in 0..passes {
        let p_stat0 = read_proc_stat_cpu();
        let t_pass = Instant::now();
        let (tx_job, rx_job) = bounded::<(usize, PathBuf)>(leaves_per_pass);
        let (tx_res, rx_res) = bounded::<Result<LeafSolveCheck, String>>(leaves_per_pass);
        for (i, p) in pass_queue.iter().enumerate() {
            let _ = tx_job.send((i, p.clone()));
        }
        drop(tx_job);

        let n_w = workers.min(leaves_per_pass).max(1);
        thread::scope(|s| {
            for w in 0..n_w {
                let rx = rx_job.clone();
                let tx = tx_res.clone();
                let pin_cpu = if pin_enabled {
                    Some(phys_cpus[w % phys_cpus.len()])
                } else {
                    None
                };
                s.spawn(move || {
                    if let Some(cpu) = pin_cpu {
                        let _ = pin_current_thread(cpu);
                    }
                    while let Ok((leaf_i, cnf_path)) = rx.recv() {
                        let stem = format!(
                            "s3_{}_{}_{}_{}",
                            label,
                            pass_idx,
                            leaf_i,
                            std::process::id()
                        );
                        let res = solve_and_verify_leaf(
                            nodus_bin,
                            checker_bin,
                            &cnf_path,
                            tmp_dir,
                            &stem,
                            pin_cpu,
                        );
                        let _ = tx.send(res);
                    }
                });
            }
            drop(tx_res);
        });

        let mut p_solve_cpu = 0.0;
        let mut p_check_cpu = 0.0;
        let mut p_user_cpu = 0.0;
        let mut p_sys_cpu = 0.0;
        let mut p_conflicts = 0u64;
        let mut p_props = 0u64;
        let mut p_lrat_bytes = 0u64;
        let mut p_verified = 0usize;

        for item in rx_res {
            let r = item?;
            p_solve_cpu += r.solve_user_s + r.solve_sys_s;
            p_check_cpu += r.check_user_s + r.check_sys_s;
            p_user_cpu += r.solve_user_s + r.check_user_s;
            p_sys_cpu += r.solve_sys_s + r.check_sys_s;
            p_conflicts += r.conflicts;
            p_props += r.props;
            p_lrat_bytes += r.lrat_bytes;
            p_verified += 1;
        }
        let pass_wall_s = t_pass.elapsed().as_secs_f64();
        let p_stat1 = read_proc_stat_cpu();
        let p_total_cpu = p_user_cpu + p_sys_cpu;
        let p_eff_par = p_total_cpu / pass_wall_s.max(1e-9);

        sum_solve_cpu += p_solve_cpu;
        sum_check_cpu += p_check_cpu;
        sum_user_cpu += p_user_cpu;
        sum_sys_cpu += p_sys_cpu;
        sum_conflicts += p_conflicts;
        sum_props += p_props;
        sum_lrat_bytes += p_lrat_bytes;
        sum_verified += p_verified;

        if let Some(vp) = vis {
            let (cur_mhz, _) = sample_cpu_mhz();
            vp.emit_stage3_pass(
                pass_num_offset + pass_idx + 1,
                label,
                pass_wall_s,
                p_eff_par,
                leaves_per_pass as f64 / (pass_wall_s / 60.0).max(1e-9),
                (p_props as f64 / 1e6) / pass_wall_s.max(1e-9),
                (p_conflicts as f64 / 1000.0) / pass_wall_s.max(1e-9),
                p_stat1.steal_pct_since(p_stat0),
                cur_mhz,
                verified_offset + sum_verified,
            );
        }

        if pass_idx == 0 || (pass_idx + 1) % 5 == 0 || pass_idx + 1 == passes {
            eprintln!(
                "  [{} | pass {:>2}/{}] wall={:.2}s | cpu={:.2}s | eff_par={:.2}x | {}/{} VERIFIED",
                label,
                pass_idx + 1,
                passes,
                pass_wall_s,
                p_total_cpu,
                p_eff_par,
                p_verified,
                leaves_per_pass
            );
        }

        per_pass.push(PassRecord {
            pass_idx: pass_idx + 1,
            wall_s: pass_wall_s,
            solve_cpu_s: p_solve_cpu,
            check_cpu_s: p_check_cpu,
            total_cpu_s: p_total_cpu,
            conflicts: p_conflicts,
            props: p_props,
            lrat_bytes: p_lrat_bytes,
            verified_lrat: p_verified,
        });
    }

    let total_wall_s = t_part.elapsed().as_secs_f64();
    let stat1 = read_proc_stat_cpu();
    stop_sampler.store(true, Ordering::Relaxed);
    let (freq_samples, freq_source) = sampler_handle.join().unwrap_or_default();

    let (avg_cpu_mhz, min_cpu_mhz, max_cpu_mhz) = if freq_samples.is_empty() {
        (0.0, 0.0, 0.0)
    } else {
        let sum: f64 = freq_samples.iter().sum();
        let min = freq_samples
            .iter()
            .copied()
            .fold(f64::INFINITY, f64::min);
        let max = freq_samples
            .iter()
            .copied()
            .fold(f64::NEG_INFINITY, f64::max);
        (sum / freq_samples.len() as f64, min, max)
    };

    let pass_walls: Vec<f64> = per_pass.iter().map(|p| p.wall_s).collect();
    let mut sorted_walls = pass_walls.clone();
    sorted_walls.sort_by(|a, b| a.total_cmp(b));

    let pass1_cold_s = pass_walls[0];
    let p50_pass_s = percentile_sorted(&sorted_walls, 0.50);
    let p95_pass_s = percentile_sorted(&sorted_walls, 0.95);
    let min_pass_s = sorted_walls[0];
    let max_pass_s = *sorted_walls.last().unwrap();
    let mean_pass_s = pass_walls.iter().sum::<f64>() / pass_walls.len() as f64;

    let half = (pass_walls.len() / 2).max(1);
    let first_half_mean_s = pass_walls[..half].iter().sum::<f64>() / half as f64;
    let second_slice = if pass_walls.len() > 1 {
        &pass_walls[pass_walls.len() - half..]
    } else {
        &pass_walls[..]
    };
    let second_half_mean_s = second_slice.iter().sum::<f64>() / second_slice.len() as f64;
    let thermal_drift_pct = if first_half_mean_s > 0.0 {
        100.0 * (second_half_mean_s - first_half_mean_s) / first_half_mean_s
    } else {
        0.0
    };

    let total_cpu_s = sum_user_cpu + sum_sys_cpu;
    let total_leaves = passes * leaves_per_pass;
    let eff_par = total_cpu_s / total_wall_s.max(1e-9);
    let leaves_per_min = total_leaves as f64 / (total_wall_s / 60.0).max(1e-9);
    let conflicts_per_s = sum_conflicts as f64 / total_wall_s.max(1e-9);
    let mprops_per_s = (sum_props as f64 / 1e6) / total_wall_s.max(1e-9);

    Ok(Stage3PartResult {
        label: label.to_string(),
        pin_mode: pin_mode.to_string(),
        workers,
        passes,
        leaves_per_pass,
        total_leaves,
        verified_lrat: sum_verified,
        pass1_cold_s,
        p50_pass_s,
        p95_pass_s,
        min_pass_s,
        max_pass_s,
        mean_pass_s,
        first_half_mean_s,
        second_half_mean_s,
        thermal_drift_pct,
        total_wall_s,
        solve_cpu_s: sum_solve_cpu,
        check_cpu_s: sum_check_cpu,
        user_cpu_s: sum_user_cpu,
        sys_cpu_s: sum_sys_cpu,
        total_cpu_s,
        eff_par,
        leaves_per_min,
        total_conflicts: sum_conflicts,
        conflicts_per_s,
        total_props: sum_props,
        mprops_per_s,
        total_lrat_bytes: sum_lrat_bytes,
        cpu_steal_pct: stat1.steal_pct_since(stat0),
        avg_cpu_mhz,
        min_cpu_mhz,
        max_cpu_mhz,
        freq_source,
        per_pass,
    })
}

#[allow(clippy::too_many_arguments)]
fn run_stage3(
    phys_cpus: &[usize],
    nodus_bin: &Path,
    checker_bin: &Path,
    bundle: &CnfBundle,
    tmp_dir: &Path,
    orig_mask: Option<&AffinityMask>,
    vis: Option<&VirtVisualisPublisher>,
    smoke: bool,
) -> Result<Stage3Result, String> {
    let stat0 = read_proc_stat_cpu();
    let t0 = Instant::now();

    let passes_3a = if smoke { 1 } else { STAGE3A_PASSES };
    let passes_3b = if smoke { 1 } else { STAGE3B_PASSES };

    let part_3a_pinned = run_stage3_part(
        "3A-pinned",
        "physical",
        phys_cpus,
        STAGE3_WORKERS,
        passes_3a,
        0,
        0,
        nodus_bin,
        checker_bin,
        bundle,
        tmp_dir,
        orig_mask,
        vis,
        smoke,
    )?;

    let part_3b_unpinned = run_stage3_part(
        "3B-unpinned",
        "off",
        phys_cpus,
        STAGE3_WORKERS,
        passes_3b,
        passes_3a,
        part_3a_pinned.verified_lrat,
        nodus_bin,
        checker_bin,
        bundle,
        tmp_dir,
        orig_mask,
        vis,
        smoke,
    )?;

    let pinned_vs_unpinned_speedup = if part_3a_pinned.p50_pass_s > 0.0 {
        part_3b_unpinned.p50_pass_s / part_3a_pinned.p50_pass_s
    } else {
        1.0
    };

    let elapsed_s = t0.elapsed().as_secs_f64();
    let stat1 = read_proc_stat_cpu();

    Ok(Stage3Result {
        elapsed_s,
        steal_pct: stat1.steal_pct_since(stat0),
        part_3a_pinned,
        part_3b_unpinned,
        pinned_vs_unpinned_speedup,
    })
}

// ============================================================================
// Markdown Report Rendering
// ============================================================================

fn format_cache_brief(fp: &CpuCacheFingerprint) -> String {
    if fp.caches.is_empty() {
        return "unavailable".to_string();
    }
    fp.caches
        .iter()
        .map(|c| {
            format!(
                "L{} {}={} (shared:{})",
                c.level,
                match c.cache_type.as_str() {
                    "Data" => "d",
                    "Instruction" => "i",
                    _ => "u",
                },
                c.size,
                c.shared_cpu_list
            )
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn render_markdown(r: &FullBenchReport) -> String {
    let mut md = String::with_capacity(8192);
    let s0 = &r.stage0;
    let s1 = &r.stage1;
    let s2 = &r.stage2;
    let s3a = &r.stage3.part_3a_pinned;
    let s3b = &r.stage3.part_3b_unpinned;

    let _ = writeln!(
        md,
        "# Bare-Metal vs. Virtualization Overhead Benchmark — `{}`\n",
        s0.hostname
    );
    let _ = writeln!(
        md,
        "- **Timestamp (UTC):** `{}` | **Git Commit:** `{}` | **Bench Version:** `{}`{}",
        s0.timestamp_utc,
        r.git_commit,
        r.bench_version,
        if r.smoke_mode { " (**SMOKE MODE**)" } else { "" }
    );
    let _ = writeln!(
        md,
        "- **Total Wall Time:** `{:.2}s` (`{:.2} min`) | **Overall CPU Steal:** `{:.3}%` | **LRAT Verification:** `{}`",
        r.total_wall_s,
        r.total_wall_s / 60.0,
        r.total_steal_pct,
        if r.all_lrat_verified {
            "100% VERIFIED"
        } else {
            "FAILED"
        }
    );
    let _ = writeln!(
        md,
        "- **CNF Bundle SHA-256:** `{}` | **LRAT Checker SHA-256:** `{}` | **Visualis ID:** `{}`\n",
        &r.cnf_bundle_sha256[..24],
        &r.lrat_checker_sha256[..24],
        r.visualis_experiment_id.as_deref().unwrap_or("disabled")
    );

    // Stage 0
    let _ = writeln!(md, "## Stage 0 — Host, Topology & Virtualization Fingerprint\n");
    let _ = writeln!(md, "| Metric | Value |");
    let _ = writeln!(md, "|---|---|");
    let _ = writeln!(md, "| Hostname | `{}` |", s0.hostname);
    let _ = writeln!(md, "| Kernel | `{}` |", s0.kernel_release);
    let _ = writeln!(
        md,
        "| Virtualization (`systemd-detect-virt`) | `{}` (DMI: `{}` / `{}`) |",
        s0.virt_detect, s0.dmi_sys_vendor, s0.dmi_product_name
    );
    let _ = writeln!(md, "| CPU Model | `{}` |", s0.cpu_model);
    let _ = writeln!(
        md,
        "| Cores / Threads | `{} physical / {} logical` |",
        s0.physical_cores, s0.logical_threads
    );
    let _ = writeln!(
        md,
        "| `lscpu` Cache Summary | L1d: `{}` · L2: `{}` · L3: `{}` · NUMA: `{}` |",
        s0.lscpu_summary
            .get("L1d cache")
            .map(String::as_str)
            .unwrap_or("n/a"),
        s0.lscpu_summary
            .get("L2 cache")
            .map(String::as_str)
            .unwrap_or("n/a"),
        s0.lscpu_summary
            .get("L3 cache")
            .map(String::as_str)
            .unwrap_or("n/a"),
        s0.lscpu_summary
            .get("NUMA node(s)")
            .map(String::as_str)
            .unwrap_or("n/a"),
    );
    let _ = writeln!(
        md,
        "| `cpu0` Cache Topology | `{}` (siblings: `{}`) |",
        format_cache_brief(&s0.cpu0_cache),
        s0.cpu0_cache.thread_siblings_list
    );
    let _ = writeln!(
        md,
        "| `cpu8` Cache Topology | `{}` (siblings: `{}`) |",
        format_cache_brief(&s0.cpu8_cache),
        s0.cpu8_cache.thread_siblings_list
    );
    let _ = writeln!(
        md,
        "| ISA Flags (runtime) | `avx512f={} avx512bw={} avx512vl={} vbmi={} bitalg={} vpopcntdq={} popcnt={} bmi2={}` |",
        s0.isa_flags.avx512f,
        s0.isa_flags.avx512bw,
        s0.isa_flags.avx512vl,
        s0.isa_flags.avx512vbmi,
        s0.isa_flags.avx512bitalg,
        s0.isa_flags.avx512vpopcntdq,
        s0.isa_flags.popcnt,
        s0.isa_flags.bmi2,
    );
    let _ = writeln!(
        md,
        "| RAM & Paging | `{:.2} GiB` · HugePages: `{}` · THP: `{}` · Defrag: `{}` |",
        s0.mem_total_gib, s0.hugepages_total, s0.thp_enabled, s0.thp_defrag
    );
    let _ = writeln!(
        md,
        "| Governor & Idle Clock | Governor: `{}` · Idle MHz: `{:.1}` (`{}`) |",
        s0.cpu_governor, s0.idle_cpu_mhz, s0.freq_source
    );
    let _ = writeln!(
        md,
        "| Baseline `/proc/stat` Steal | `{} ticks` (total: `{}`) |\n",
        s0.baseline_stat.steal,
        s0.baseline_stat.total()
    );

    // Stage 1A
    let _ = writeln!(
        md,
        "## Stage 1 — Nanosecond Cache / 3D V-Cache / NPT-TLB & VMEXIT Micro-Benchmarks (`{:.1}s`, steal `{:.3}%`)\n",
        s1.elapsed_s, s1.steal_pct
    );
    let _ = writeln!(
        md,
        "### 1A. Random Pointer-Chasing Latency Ladder (Sattolo 64B stride, median `ns/load`)\n"
    );
    let _ = writeln!(
        md,
        "| Working Set | Target Regime | Core 0 (`ns`) | Core 8 (`ns`) | Unpinned (`ns`) | Core 8 / Core 0 |"
    );
    let _ = writeln!(md, "|---|---|---:|---:|---:|---:|");
    let regimes = [
        "L1d",
        "L2",
        "Standard L3",
        "CCD1 32 MiB L3",
        "CCD0 96 MiB 3D V-Cache",
        "DRAM + NPT/TLB walk",
    ];
    let c0 = &s1.ladder[0];
    let c8 = &s1.ladder[1];
    let un = &s1.ladder[2];
    for i in 0..c0.points.len() {
        let p0 = &c0.points[i];
        let p8 = &c8.points[i];
        let pu = &un.points[i];
        let ratio = if p0.median_ns > 0.0 {
            p8.median_ns / p0.median_ns
        } else {
            1.0
        };
        let _ = writeln!(
            md,
            "| `{}` | {} | **{:.2}** | **{:.2}** | **{:.2}** | {:.3}× |",
            p0.size_label,
            regimes.get(i).copied().unwrap_or(""),
            p0.median_ns,
            p8.median_ns,
            pu.median_ns,
            ratio
        );
    }
    let _ = writeln!(md);

    // Stage 1B
    let vp = &s1.vmexit_probes;
    let _ = writeln!(
        md,
        "### 1B. Syscall, Page-Fault & Process-Spawn Latency (VMEXIT Probes, pinned Core 0)\n"
    );
    let _ = writeln!(md, "| Probe | Iterations | Latency | Detail |");
    let _ = writeln!(md, "|---|---:|---:|---|");
    let _ = writeln!(
        md,
        "| `clock_gettime(CLOCK_MONOTONIC)` | `{}` | **{:.2} ns/call** | vDSO / hypervisor clocksource |",
        vp.clock_gettime_calls, vp.clock_gettime_ns_per_call
    );
    let _ = writeln!(
        md,
        "| `syscall(SYS_getpid)` | `{}` | **{:.2} ns/call** | Raw kernel syscall boundary |",
        vp.getpid_calls, vp.getpid_ns_per_call
    );
    let _ = writeln!(
        md,
        "| `mmap(4 MiB) + touch 4 KiB + munmap` | `{}` | **{:.1} µs/op** | `{:.1} ns / 4 KiB page fault` |",
        vp.mmap_touch_iters, vp.mmap_touch_us_per_op, vp.mmap_touch_ns_per_4k_page
    );
    let _ = writeln!(
        md,
        "| Child `spawn + wait` (`virt-bench --noop`) | `{}` | **{:.1} µs/spawn** | `fork+exec+wait4` worker launch cost |",
        vp.spawn_wait_iters, vp.spawn_wait_us_per_spawn
    );
    let _ = writeln!(
        md,
        "| Scratch `1 MiB` write + read + unlink | `{}` | **{:.1} µs/op** | `work/virt-bench-tmp/` I/O |\n",
        vp.tmpfile_io_iters, vp.tmpfile_io_us_per_op
    );

    // Stage 2
    let _ = writeln!(
        md,
        "## Stage 2 — Single-Thread Real SAT + LRAT Locality Test (`{:.1}s`, steal `{:.3}%`)\n",
        s2.elapsed_s, s2.steal_pct
    );
    let _ = writeln!(
        md,
        "Workload: `kg3_f2_r14_m1` (`f2-contraction-tight-v4`), `frontier-nodus --unsat --lrat` + `lrat-check-frontier`, branch sequence `{:?}` ({} solves/mode).\n",
        s2.branch_seq,
        s2.branch_seq.len()
    );
    let _ = writeln!(
        md,
        "| Pinning | Wall (`s`) | Solve (`s`) | Check (`s`) | User/Sys CPU (`s`) | Conflicts/s | Mprops/s | LRAT (`MiB`) | Verified | Steal |"
    );
    let _ = writeln!(
        md,
        "|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|"
    );
    for m in &s2.modes {
        let _ = writeln!(
            md,
            "| `{}` | **{:.2}** | {:.2} | {:.2} | {:.2} / {:.2} | {:.0} | {:.2} | {:.1} | {}/{} | {:.3}% |",
            m.mode,
            m.wall_s,
            m.solve_wall_s,
            m.check_wall_s,
            m.user_cpu_s,
            m.sys_cpu_s,
            m.conflicts_per_s,
            m.mprops_per_s,
            m.lrat_bytes as f64 / (1024.0 * 1024.0),
            m.verified_lrat,
            m.leaves,
            m.steal_pct
        );
    }
    let _ = writeln!(md);

    // Stage 3
    let _ = writeln!(
        md,
        "## Stage 3 — Sustained 16-Core Real Compute Workload (`{:.1}s`, steal `{:.3}%`)\n",
        r.stage3.elapsed_s, r.stage3.steal_pct
    );
    let _ = writeln!(
        md,
        "Pass workload: `{}` × `kg3_f2_r14_m1` (5/5 roots, `v4`) + `{}` × `ss3_f2_r11` (37/37 roots, `symbolic`) = **{} leaves/pass** on **{} workers** (`frontier-nodus --unsat` + `lrat-check-frontier`).\n",
        if r.smoke_mode { 1 } else { STAGE3_KG3_REPS_PER_PASS },
        if r.smoke_mode { 1 } else { STAGE3_SS3_REPS_PER_PASS },
        s3a.leaves_per_pass,
        s3a.workers
    );
    let _ = writeln!(
        md,
        "| Metric | Part 3A (`--pin-mode physical`) | Part 3B (`--pin-mode off`) |"
    );
    let _ = writeln!(md, "|---|---:|---:|");
    let _ = writeln!(md, "| Passes × Leaves/pass | `{} × {} = {}` | `{} × {} = {}` |", s3a.passes, s3a.leaves_per_pass, s3a.total_leaves, s3b.passes, s3b.leaves_per_pass, s3b.total_leaves);
    let _ = writeln!(md, "| LRAT Verified | **{}/{} (100%)** | **{}/{} (100%)** |", s3a.verified_lrat, s3a.total_leaves, s3b.verified_lrat, s3b.total_leaves);
    let _ = writeln!(md, "| Total Wall Time (`s`) | **{:.2}** | **{:.2}** |", s3a.total_wall_s, s3b.total_wall_s);
    let _ = writeln!(md, "| Pass 1 Cold (`s`) | {:.2} | {:.2} |", s3a.pass1_cold_s, s3b.pass1_cold_s);
    let _ = writeln!(md, "| Pass Median p50 (`s`) | **{:.2}** | **{:.2}** |", s3a.p50_pass_s, s3b.p50_pass_s);
    let _ = writeln!(md, "| Pass p95 (`s`) | {:.2} | {:.2} |", s3a.p95_pass_s, s3b.p95_pass_s);
    let _ = writeln!(md, "| Pass Min / Max (`s`) | {:.2} / {:.2} | {:.2} / {:.2} |", s3a.min_pass_s, s3a.max_pass_s, s3b.min_pass_s, s3b.max_pass_s);
    let _ = writeln!(md, "| 1st Half vs 2nd Half Mean (`s`) | {:.2} → {:.2} ({:+.2}%) | {:.2} → {:.2} ({:+.2}%) |", s3a.first_half_mean_s, s3a.second_half_mean_s, s3a.thermal_drift_pct, s3b.first_half_mean_s, s3b.second_half_mean_s, s3b.thermal_drift_pct);
    let _ = writeln!(md, "| Total CPU (`s`, user / sys) | {:.2} ({:.2} / {:.2}) | {:.2} ({:.2} / {:.2}) |", s3a.total_cpu_s, s3a.user_cpu_s, s3a.sys_cpu_s, s3b.total_cpu_s, s3b.user_cpu_s, s3b.sys_cpu_s);
    let _ = writeln!(md, "| Solve CPU / Check CPU (`s`) | {:.2} / {:.2} | {:.2} / {:.2} |", s3a.solve_cpu_s, s3a.check_cpu_s, s3b.solve_cpu_s, s3b.check_cpu_s);
    let _ = writeln!(md, "| Effective Parallelism (`CPU/wall`) | **{:.2}×** | **{:.2}×** |", s3a.eff_par, s3b.eff_par);
    let _ = writeln!(md, "| Throughput (`leaves/min`) | **{:.1}** | **{:.1}** |", s3a.leaves_per_min, s3b.leaves_per_min);
    let _ = writeln!(md, "| Aggregate Conflicts/s | {:.0} | {:.0} |", s3a.conflicts_per_s, s3b.conflicts_per_s);
    let _ = writeln!(md, "| Aggregate Mprops/s | {:.1} | {:.1} |", s3a.mprops_per_s, s3b.mprops_per_s);
    let _ = writeln!(md, "| Total LRAT Checked (`GiB`) | {:.2} | {:.2} |", s3a.total_lrat_bytes as f64 / (1024.0 * 1024.0 * 1024.0), s3b.total_lrat_bytes as f64 / (1024.0 * 1024.0 * 1024.0));
    let _ = writeln!(md, "| CPU Steal Delta (`%`) | **{:.3}%** | **{:.3}%** |", s3a.cpu_steal_pct, s3b.cpu_steal_pct);
    let _ = writeln!(md, "| Observed CPU Clock (`MHz`, avg / min / max) | {:.0} / {:.0} / {:.0} (`{}`) | {:.0} / {:.0} / {:.0} (`{}`) |", s3a.avg_cpu_mhz, s3a.min_cpu_mhz, s3a.max_cpu_mhz, s3a.freq_source, s3b.avg_cpu_mhz, s3b.min_cpu_mhz, s3b.max_cpu_mhz, s3b.freq_source);
    let _ = writeln!(
        md,
        "\n- **Pinned vs. Unpinned p50 Ratio (`3B / 3A`):** `{:.3}×` ({:+.2}% for `--pin-mode physical`)\n",
        r.stage3.pinned_vs_unpinned_speedup,
        100.0 * (r.stage3.pinned_vs_unpinned_speedup - 1.0)
    );

    md
}

// ============================================================================
// Main Entrypoint
// ============================================================================

fn main() {
    // Ultra-fast exit for the spawn+wait micro-benchmark (zero clap/alloc overhead)
    if env::args_os().any(|a| a == "--noop") {
        std::process::exit(0);
    }

    let cli = Cli::parse();
    if let Err(e) = run_bench(cli) {
        eprintln!("ERROR: {e}");
        std::process::exit(1);
    }
}

fn run_bench(cli: Cli) -> Result<(), String> {
    let repo_root = cli
        .repo_root
        .canonicalize()
        .unwrap_or_else(|_| cli.repo_root.clone());
    let hostname = detect_hostname(cli.hostname);
    let out_dir = cli.out_dir.unwrap_or_else(|| {
        if cli.smoke {
            repo_root.join("work/virt-bench-tmp/smoke-out")
        } else {
            repo_root.join("benchmarks/virt-overhead")
        }
    });
    fs::create_dir_all(&out_dir).map_err(|e| e.to_string())?;

    let tmp_dir = repo_root.join("work/virt-bench-tmp");
    if tmp_dir.exists() && !cli.smoke {
        let _ = fs::remove_dir_all(&tmp_dir);
    }
    fs::create_dir_all(&tmp_dir).map_err(|e| e.to_string())?;

    let self_exe = env::current_exe().map_err(|e| format!("current_exe: {e}"))?;
    let exe_dir = self_exe
        .parent()
        .ok_or_else(|| "cannot resolve binary directory".to_string())?;
    let nodus_bin = exe_dir.join("frontier-nodus");
    if !nodus_bin.exists() {
        return Err(format!(
            "frontier-nodus not found at {}",
            nodus_bin.display()
        ));
    }
    let checker_bin = repo_root.join("work/bin/lrat-check-frontier");
    if !checker_bin.exists() {
        return Err(format!(
            "lrat-check-frontier not found at {} (run tools/ensure_frontier_checker.sh)",
            checker_bin.display()
        ));
    }
    let specs_dir = repo_root.join("benchmarks/virt-overhead/specs");
    if !specs_dir.join(format!("{KG3_TARGET}.json")).exists()
        || !specs_dir.join(format!("{SS3_TARGET}.json")).exists()
    {
        return Err(format!(
            "Missing committed spec JSONs in {}",
            specs_dir.display()
        ));
    }

    let orig_mask = get_current_affinity();
    let lrat_checker_sha256 = sha256_file(&checker_bin)?;
    verify_lrat_checker_controls(&checker_bin, &tmp_dir)?;

    let vis = VirtVisualisPublisher::open_from_env(&repo_root, &hostname, cli.smoke);
    let visualis_experiment_id = vis.as_ref().map(|v| v.exp_id.clone());

    let t_total = Instant::now();
    let stage0 = run_stage0(&hostname);
    let total_stat0 = stage0.baseline_stat;
    if let Some(ref vp) = vis {
        vp.emit_stage0(&stage0);
    }

    let stage1 = run_stage1(&self_exe, &tmp_dir, orig_mask.as_ref(), cli.smoke)?;
    if let Some(ref vp) = vis {
        vp.emit_stage1(&stage1);
    }

    // Materialize deterministic CNFs before starting Stage 2/3 timers
    let bundle = materialize_cnf_bundle(&repo_root, &specs_dir, &tmp_dir)?;

    let stage2 = run_stage2(
        &nodus_bin,
        &checker_bin,
        &bundle,
        &tmp_dir,
        orig_mask.as_ref(),
        cli.smoke,
    )?;
    if let Some(ref vp) = vis {
        vp.emit_stage2(&stage2);
    }

    let stage3 = run_stage3(
        &stage0.physical_cpu_order,
        &nodus_bin,
        &checker_bin,
        &bundle,
        &tmp_dir,
        orig_mask.as_ref(),
        vis.as_ref(),
        cli.smoke,
    )?;
    if let Some(ref vp) = vis {
        vp.emit_stage3_final(&stage3);
    }

    let total_wall_s = t_total.elapsed().as_secs_f64();
    let total_stat1 = read_proc_stat_cpu();
    let total_steal_pct = total_stat1.steal_pct_since(total_stat0);

    let all_lrat_verified = stage2.modes.iter().all(|m| m.verified_lrat == m.leaves)
        && stage3.part_3a_pinned.verified_lrat == stage3.part_3a_pinned.total_leaves
        && stage3.part_3b_unpinned.verified_lrat == stage3.part_3b_unpinned.total_leaves;

    if !all_lrat_verified {
        return Err("Not all SAT proofs passed 100% lrat-check-frontier verification!".to_string());
    }

    let report = FullBenchReport {
        bench_version: BENCH_VERSION.to_string(),
        smoke_mode: cli.smoke,
        git_commit: git_head_short(&repo_root),
        visualis_experiment_id,
        cnf_bundle_sha256: bundle.bundle_sha256,
        lrat_checker_sha256,
        total_wall_s,
        total_steal_pct,
        all_lrat_verified,
        stage0,
        stage1,
        stage2,
        stage3,
    };

    let md = render_markdown(&report);
    let json_bytes = serde_json::to_vec_pretty(&report).map_err(|e| e.to_string())?;

    let md_path = out_dir.join(format!("results-{hostname}.md"));
    let json_path = out_dir.join(format!("results-{hostname}.json"));
    fs::write(&md_path, &md).map_err(|e| e.to_string())?;
    fs::write(&json_path, &json_bytes).map_err(|e| e.to_string())?;

    // Clean up temporary CNF/LRAT scratch directory immediately
    if !cli.smoke {
        let _ = fs::remove_dir_all(&tmp_dir);
    }

    eprintln!(
        "[Done] Total wall={:.2}s ({:.2} min) | Wrote {} and {}",
        total_wall_s,
        total_wall_s / 60.0,
        md_path.display(),
        json_path.display()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sattolo_is_single_cycle() {
        for &n in &[2usize, 17, 256, 4096] {
            let buf = build_sattolo_cycle(n, PTR_CHASE_SEED ^ (n as u64));
            let mut visited = vec![false; n];
            let mut cur = 0usize;
            for _ in 0..n {
                assert!(!visited[cur], "Premature cycle at len {n}");
                visited[cur] = true;
                cur = buf[cur].next;
            }
            assert_eq!(cur, 0, "Did not return to 0 after {n} steps");
            assert!(visited.into_iter().all(|v| v));
        }
    }

    #[test]
    fn parse_nodus_stats_extracts_conflicts_and_props() {
        let sample = "c nodus time: 5.6625s | conflicts: 156606 | props: 123456789 (21.8 Mprops/s) | decisions: 200000\ns UNSATISFIABLE\n";
        assert_eq!(parse_nodus_stats(sample), (156606, 123456789));
    }

    #[test]
    fn visualis_publisher_emits_valid_v1_files() {
        let spool = std::env::temp_dir().join(format!("virt_vis_test_{}", vis_uuid().unwrap()));
        fs::create_dir_all(&spool).unwrap();
        let pub_ = VirtVisualisPublisher::open(&spool, Path::new("."), "test-host", true).unwrap();
        pub_.emit_stage3_pass(1, "3A-pinned", 7.8, 15.1, 1330.0, 290.0, 320.0, 0.05, 4800.0, 173);
        assert!(pub_.dir.join("definitions/00000001.json").exists());
        assert_eq!(fs::read_dir(pub_.dir.join("pending")).unwrap().count(), 1);
        fs::remove_dir_all(&spool).unwrap();
    }
}
