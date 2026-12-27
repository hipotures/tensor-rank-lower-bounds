use crate::types::SolverKind;
use sha2::{Digest, Sha256};
use std::collections::HashMap;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::{Duration, Instant};

#[derive(Debug, Clone)]
pub struct ToolPaths {
    pub repo_root: PathBuf,
    pub kissat: PathBuf,
    pub cadical: PathBuf,
    pub nodus: PathBuf,
    pub drat_trim: PathBuf,
    pub lrat_check: PathBuf,
    pub march_cu: PathBuf,
    pub zstd: PathBuf,
}

fn resolve_nodus_bin(repo_root: &Path) -> PathBuf {
    if let Some(env_bin) = std::env::var_os("FRONTIER_NODUS_BIN") {
        if !env_bin.is_empty() {
            let p = PathBuf::from(env_bin);
            if p.exists() {
                return p;
            }
        }
    }
    let explicit = repo_root.join("work/bin/nodus");
    if explicit.exists() {
        return explicit;
    }
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            let sibling = dir.join("frontier-nodus");
            if sibling.exists() {
                return sibling;
            }
        }
    }
    let rel = repo_root.join("crates/frontier-orch/target/release/frontier-nodus");
    if rel.exists() {
        return rel;
    }
    PathBuf::from("frontier-nodus")
}

impl ToolPaths {
    pub fn from_repo_root(repo_root: &Path) -> Self {
        let zstd = if Path::new("/usr/bin/zstd").exists() {
            PathBuf::from("/usr/bin/zstd")
        } else {
            PathBuf::from("zstd")
        };
        Self {
            repo_root: repo_root.to_path_buf(),
            kissat: repo_root.join("work/bin/kissat"),
            cadical: repo_root.join("work/bin/cadical"),
            nodus: resolve_nodus_bin(repo_root),
            drat_trim: repo_root.join("work/bin/drat-trim"),
            lrat_check: {
                let strict = repo_root.join("work/bin/lrat-check-frontier");
                if strict.exists() {
                    strict
                } else {
                    repo_root.join("work/bin/lrat-check")
                }
            },
            march_cu: repo_root.join("work/bin/march_cu"),
            zstd,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SolveStatus {
    Sat,
    Unsat,
    Timeout,
    ProofSizeCap,
    BudgetStop,
    CancelledSat,
    Error(i32),
}

#[derive(Debug, Clone)]
pub struct RawSolveResult {
    pub status: SolveStatus,
    pub wall_sec: f64,
    /// True kernel-measured child CPU time (`ru_utime + ru_stime` via `wait4`),
    /// falling back to solver-reported process time only if `wait4` rusage is 0.
    pub solver_sec: f64,
    #[allow(dead_code)]
    pub rusage_cpu_sec: f64,
    pub conflicts: u64,
    #[allow(dead_code)]
    pub decisions: u64,
    pub model_text: Option<String>,
    pub proof_bytes: u64,
}

#[derive(Debug, Clone)]
pub struct ProofVerifyResult {
    pub ok: bool,
    pub status: String,
    #[allow(dead_code)]
    pub detail: String,
    #[allow(dead_code)]
    pub drat_trim_sec: f64,
    /// True `rusage` CPU time of `lrat-check` (immune to wall-clock jitter).
    pub lrat_check_sec: f64,
    pub zstd_sec: f64,
    pub raw_lrat_bytes: u64,
    pub raw_lrat_sha256: String,
    pub lrat_zst_bytes: u64,
    pub lrat_zst_sha256: String,
    pub lrat_zst_path: String,
}

pub fn sha256_file(path: &Path) -> std::io::Result<String> {
    let mut f = File::open(path)?;
    let mut hasher = Sha256::new();
    let mut buf = vec![0u8; 1 << 20];
    loop {
        let n = f.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
    }
    let digest = hasher.finalize();
    let mut hex = String::with_capacity(64);
    for b in digest {
        use std::fmt::Write as _;
        let _ = write!(hex, "{:02x}", b);
    }
    Ok(hex)
}

#[inline]
fn rusage_total_cpu_sec(ru: &libc::rusage) -> f64 {
    let u = ru.ru_utime.tv_sec as f64 + (ru.ru_utime.tv_usec as f64) * 1e-6;
    let s = ru.ru_stime.tv_sec as f64 + (ru.ru_stime.tv_usec as f64) * 1e-6;
    (u + s).max(0.0)
}

#[inline]
fn decode_wait_status(status: libc::c_int) -> Option<i32> {
    if libc::WIFEXITED(status) {
        Some(libc::WEXITSTATUS(status))
    } else if libc::WIFSIGNALED(status) {
        Some(-libc::WTERMSIG(status))
    } else {
        None
    }
}

/// Non-blocking `wait4` reap returning `(exit_code_opt, rusage_cpu_sec)` when child has exited.
pub fn try_wait4_rusage(pid: libc::pid_t) -> Option<(Option<i32>, f64)> {
    let mut status: libc::c_int = 0;
    let mut ru: libc::rusage = unsafe { std::mem::zeroed() };
    let ret = unsafe { libc::wait4(pid, &mut status, libc::WNOHANG, &mut ru) };
    if ret == pid {
        Some((decode_wait_status(status), rusage_total_cpu_sec(&ru)))
    } else if ret < 0 {
        Some((Some(-1), 0.0))
    } else {
        None
    }
}

/// Terminate process group cleanly (SIGTERM -> 2s wait4 -> SIGKILL -> blocking wait4)
/// and return exact kernel `rusage` CPU time accumulated before termination.
fn kill_proc_group_wait4(child: &mut Child) -> f64 {
    let pid = child.id() as libc::pid_t;
    if pid <= 0 {
        return 0.0;
    }
    unsafe {
        libc::killpg(pid, libc::SIGTERM);
    }
    let t0 = Instant::now();
    while t0.elapsed() < Duration::from_secs(2) {
        if let Some((_, cpu)) = try_wait4_rusage(pid) {
            return cpu;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    unsafe {
        libc::killpg(pid, libc::SIGKILL);
    }
    let mut status: libc::c_int = 0;
    let mut ru: libc::rusage = unsafe { std::mem::zeroed() };
    let ret = unsafe { libc::wait4(pid, &mut status, 0, &mut ru) };
    if ret == pid {
        rusage_total_cpu_sec(&ru)
    } else {
        0.0
    }
}

pub fn spawn_in_new_session(cmd: &mut Command) -> std::io::Result<Child> {
    #[cfg(target_os = "linux")]
    let parent = std::process::id() as libc::pid_t;
    let pin_cpu = crate::pin::current_pin_cpu();
    unsafe {
        cmd.pre_exec(move || {
            // Detached solver groups must not keep writing after a fatal
            // worker error or SIGKILL. Check the fork-to-prctl race too.
            #[cfg(target_os = "linux")]
            {
                if libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) < 0 {
                    return Err(std::io::Error::last_os_error());
                }
                if libc::getppid() != parent {
                    return Err(std::io::Error::from_raw_os_error(libc::ESRCH));
                }
                if let Some(cpu) = pin_cpu {
                    let _ = crate::pin::pin_current_thread(cpu);
                }
            }
            if libc::setsid() < 0 {
                return Err(std::io::Error::last_os_error());
            }
            Ok(())
        });
    }
    cmd.spawn()
}

#[test]
fn cap_applies_even_after_process_exit() {
    let dir = crate::storage::Scratch::new(&std::env::temp_dir()).unwrap();
    let proof = dir.0.join("buffered");
    fs::write(&proof, b"abc").unwrap();
    let no = AtomicBool::new(false);
    for cap in [0, 2, 3] {
        let mut child = spawn_in_new_session(&mut Command::new("true")).unwrap();
        std::thread::sleep(Duration::from_millis(40));
        let (stop, _, _) = monitor_child_rusage(
            &mut child,
            5.,
            Instant::now() + Duration::from_secs(5),
            &no,
            &no,
            Some(&proof),
            cap,
        );
        assert_eq!(stop.is_some(), cap == 2);
    }
}

/// Monitor child process via `wait4(..., WNOHANG, &mut rusage)` to capture exact kernel
/// CPU time (`ru_utime + ru_stime`) immune to desktop wall-clock jitter.
/// Returns `(stop_reason_opt, exit_code_opt, rusage_cpu_sec)`.
pub fn monitor_child_rusage(
    child: &mut Child,
    timeout_sec: f64,
    deadline: Instant,
    cancel_flag: &AtomicBool,
    global_stop: &AtomicBool,
    proof_path: Option<&Path>,
    max_proof_bytes: u64,
) -> (Option<SolveStatus>, Option<i32>, f64) {
    let pid = child.id() as libc::pid_t;
    let t0 = Instant::now();
    let hard_limit = Duration::from_secs_f64((timeout_sec + 10.0).max(2.0));
    let mut sleep_us = 500u64;
    loop {
        if let Some((code_opt, ru_cpu)) = try_wait4_rusage(pid) {
            // The final buffered write may have crossed the cap between polls.
            let over = max_proof_bytes > 0
                && proof_path
                    .and_then(|p| p.metadata().ok())
                    .is_some_and(|md| md.len() > max_proof_bytes);
            return (over.then_some(SolveStatus::ProofSizeCap), code_opt, ru_cpu);
        }
        if cancel_flag.load(Ordering::Relaxed) {
            let ru_cpu = kill_proc_group_wait4(child);
            return (Some(SolveStatus::CancelledSat), None, ru_cpu);
        }
        if global_stop.load(Ordering::Relaxed) || Instant::now() >= deadline {
            let ru_cpu = kill_proc_group_wait4(child);
            return (Some(SolveStatus::BudgetStop), None, ru_cpu);
        }
        if t0.elapsed() >= hard_limit {
            let ru_cpu = kill_proc_group_wait4(child);
            return (Some(SolveStatus::Timeout), None, ru_cpu);
        }
        if max_proof_bytes > 0 {
            if let Some(pp) = proof_path {
                if let Ok(md) = fs::metadata(pp) {
                    if md.len() > max_proof_bytes {
                        let ru_cpu = kill_proc_group_wait4(child);
                        return (Some(SolveStatus::ProofSizeCap), None, ru_cpu);
                    }
                }
            }
        }
        std::thread::sleep(Duration::from_micros(sleep_us));
        sleep_us = (sleep_us * 2).min(20_000);
    }
}

fn parse_u64_after(line: &str, key: &str) -> Option<u64> {
    let pos = line.find(key)?;
    let rest = line[pos + key.len()..].trim_start();
    let tok = rest.split_whitespace().next()?;
    tok.parse::<u64>().ok()
}

fn parse_f64_after(line: &str, key: &str) -> Option<f64> {
    let pos = line.find(key)?;
    let rest = line[pos + key.len()..].trim_start();
    let tok = rest.split_whitespace().next()?;
    tok.parse::<f64>().ok()
}

fn parse_solver_stats(stdout: &str, kind: SolverKind) -> (u64, u64, Option<f64>) {
    let mut conflicts = 0u64;
    let mut decisions = 0u64;
    let mut solver_sec = None;
    for line in stdout.lines() {
        if !line.starts_with('c') {
            continue;
        }
        if let Some(v) = parse_u64_after(line, "conflicts:") {
            conflicts = v;
        }
        if let Some(v) = parse_u64_after(line, "decisions:") {
            decisions = v;
        }
        match kind {
            SolverKind::Cadical => {
                if let Some(v) = parse_f64_after(line, "total process time since initialization:") {
                    solver_sec = Some(v);
                }
            }
            SolverKind::Kissat => {
                if let Some(v) = parse_f64_after(line, "process-time:") {
                    solver_sec = Some(v);
                }
            }
            SolverKind::Nodus => {
                if let Some(pos) = line.find("nodus time:") {
                    let rest = line[pos + "nodus time:".len()..].trim_start();
                    if let Some(tok) = rest.split_whitespace().next() {
                        if let Ok(v) = tok.trim_end_matches('s').parse::<f64>() {
                            solver_sec = Some(v);
                        }
                    }
                }
            }
        }
    }
    (conflicts, decisions, solver_sec)
}

pub fn count_model_vars(stdout: &str) -> usize {
    let mut seen: HashMap<u32, bool> = HashMap::new();
    for line in stdout.lines() {
        if line.starts_with("v ") || line.starts_with("v\t") {
            for tok in line.split_whitespace().skip(1) {
                if let Ok(lit) = tok.parse::<i32>() {
                    if lit != 0 {
                        seen.insert(lit.unsigned_abs(), lit > 0);
                    }
                }
            }
        }
    }
    seen.len()
}

fn extract_v_lines(stdout: &str) -> String {
    let mut out = String::new();
    for line in stdout.lines() {
        if line.starts_with("v ") || line.starts_with("v\t") {
            out.push_str(line);
            out.push('\n');
        }
    }
    out
}

pub fn thread_cpu() -> f64 {
    let mut time = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut time) };
    time.tv_sec as f64 + time.tv_nsec as f64 * 1e-9
}

// wait4 isolates this worker's model repair or Python witness verification
// from other simultaneous children. Drain both pipes before joining.
fn timed_output(
    cmd: &mut Command,
    cpu: &mut f64,
) -> std::io::Result<(Option<i32>, Vec<u8>, String)> {
    let mut child = spawn_in_new_session(cmd.stdout(Stdio::piped()).stderr(Stdio::piped()))?;
    let stderr = child.stderr.take().unwrap();
    let reader = std::thread::spawn(move || stderr_tail(stderr));
    let mut stdout = Vec::new();
    let result = child.stdout.take().unwrap().read_to_end(&mut stdout);
    let mut status = 0;
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    loop {
        if unsafe { libc::wait4(child.id() as _, &mut status, 0, &mut usage) } >= 0 {
            break;
        }
        let e = std::io::Error::last_os_error();
        if e.kind() != std::io::ErrorKind::Interrupted {
            return Err(e);
        }
    }
    *cpu += rusage_total_cpu_sec(&usage);
    result?;
    Ok((
        decode_wait_status(status),
        stdout,
        reader.join().unwrap_or_default(),
    ))
}

fn ensure_complete_sat_model(
    tools: &ToolPaths,
    cnf_path: &Path,
    expected_vars: usize,
    raw_stdout: &str,
    cpu: &mut f64,
) -> String {
    if expected_vars == 0 || count_model_vars(raw_stdout) >= expected_vars {
        return extract_v_lines(raw_stdout);
    }
    // Guard against CaDiCaL 3.1.0 witness bug (arminbiere/cadical#229):
    if let Ok(out) = timed_output(
        Command::new(&tools.kissat).arg("--time=60").arg(cnf_path),
        cpu,
    ) {
        if out.0 == Some(10) {
            let txt = String::from_utf8_lossy(&out.1);
            if count_model_vars(&txt) >= expected_vars {
                return extract_v_lines(&txt);
            }
        }
    }
    if let Ok(out) = timed_output(
        Command::new(&tools.cadical)
            .arg("--compact=false")
            .arg("--modelalllits=true")
            .arg("-t")
            .arg("60")
            .arg(cnf_path),
        cpu,
    ) {
        if out.0 == Some(10) {
            let txt = String::from_utf8_lossy(&out.1);
            return extract_v_lines(&txt);
        }
    }
    extract_v_lines(raw_stdout)
}

// Keep draining stderr even when the proof filesystem cannot accept a
// single block. Retain only the tail, where solver fatal errors appear.
fn stderr_tail(mut pipe: impl Read) -> String {
    const LIMIT: usize = 2048;
    let mut tail = Vec::new();
    let mut buf = [0; 4096];
    loop {
        match pipe.read(&mut buf) {
            Ok(0) => break,
            Ok(n) => {
                tail.extend_from_slice(&buf[..n]);
                tail.drain(..tail.len().saturating_sub(LIMIT));
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        }
    }
    String::from_utf8_lossy(&tail).trim().to_owned()
}

#[allow(clippy::too_many_arguments)]
pub fn run_solver_monitored(
    tools: &ToolPaths,
    kind: SolverKind,
    extra_flags: &[String],
    cnf_path: &Path,
    proof_path: &Path,
    expected_vars: usize,
    timeout_sec: f64,
    deadline: Instant,
    cancel_flag: &AtomicBool,
    global_stop: &AtomicBool,
    max_proof_bytes: u64,
) -> RawSolveResult {
    let t0 = Instant::now();
    let rem = deadline
        .saturating_duration_since(Instant::now())
        .as_secs_f64();
    let eff_timeout = timeout_sec.min(rem);
    if eff_timeout <= 0.5 {
        return RawSolveResult {
            status: SolveStatus::BudgetStop,
            wall_sec: 0.0,
            solver_sec: 0.0,
            rusage_cpu_sec: 0.0,
            conflicts: 0,
            decisions: 0,
            model_text: None,
            proof_bytes: 0,
        };
    }

    let out_path = cnf_path.with_extension("sout");
    let fout = match File::create(&out_path) {
        Ok(f) => f,
        Err(e) => {
            errln!("[SOLVER_ERR] {}: {}", out_path.display(), e);
            return RawSolveResult {
                status: SolveStatus::Error(-2),
                wall_sec: 0.0,
                solver_sec: 0.0,
                rusage_cpu_sec: 0.0,
                conflicts: 0,
                decisions: 0,
                model_text: None,
                proof_bytes: 0,
            };
        }
    };
    let t_int = eff_timeout.round().max(1.0) as u64;
    let mut cmd = match kind {
        SolverKind::Cadical => {
            let mut c = Command::new(&tools.cadical);
            for fl in extra_flags {
                c.arg(fl);
            }
            // NON-NEGOTIABLE GUARDRAIL: always pass --modelalllits=true on CaDiCaL 3.1.0!
            c.arg("--modelalllits=true")
                .arg("--lrat")
                .arg("--binary=false")
                .arg("-t")
                .arg(t_int.to_string())
                .arg(cnf_path)
                .arg(proof_path);
            c
        }
        SolverKind::Kissat => {
            let mut c = Command::new(&tools.kissat);
            for fl in extra_flags {
                c.arg(fl);
            }
            c.arg(format!("--time={}", t_int))
                .arg(cnf_path)
                .arg(proof_path);
            c
        }
        SolverKind::Nodus => {
            let mut c = Command::new(&tools.nodus);
            c.env_remove("VISUALIS_SPOOL");
            for fl in extra_flags {
                c.arg(fl);
            }
            // Native LRAT emission directly from nodus (bypasses drat-trim);
            // --print-model guarantees full SAT witnesses when satisfiable.
            c.arg("--lrat")
                .arg(proof_path)
                .arg("--time-limit")
                .arg(t_int.to_string())
                .arg("--print-model")
                .arg(cnf_path);
            c
        }
    };
    cmd.stdout(Stdio::from(fout)).stderr(Stdio::piped());

    let mut child = match spawn_in_new_session(&mut cmd) {
        Ok(ch) => ch,
        Err(e) => {
            errln!(
                "[SOLVER_ERR] spawn {:?} {}: {}",
                kind,
                cnf_path.display(),
                e
            );
            let _ = fs::remove_file(&out_path);
            return RawSolveResult {
                status: SolveStatus::Error(-3),
                wall_sec: 0.0,
                solver_sec: 0.0,
                rusage_cpu_sec: 0.0,
                conflicts: 0,
                decisions: 0,
                model_text: None,
                proof_bytes: 0,
            };
        }
    };

    let stderr = child.stderr.take().expect("piped solver stderr");
    let reader = std::thread::spawn(move || stderr_tail(stderr));
    let (stop_opt, code_opt, ru_cpu) = monitor_child_rusage(
        &mut child,
        eff_timeout,
        deadline,
        cancel_flag,
        global_stop,
        Some(proof_path),
        max_proof_bytes,
    );

    let wall_sec = t0.elapsed().as_secs_f64();
    let stdout_txt = fs::read_to_string(&out_path).unwrap_or_default();
    let _ = fs::remove_file(&out_path);
    let detail = reader.join().unwrap_or_default();
    if stop_opt.is_none() && !matches!(code_opt, Some(0 | 10 | 20)) {
        let dir = proof_path.parent().unwrap_or(Path::new("."));
        errln!(
            "[SOLVER_ERR] {:?} cnf={} rc={:?} proof={} bytes={} available={:.3}GiB stderr={:?}",
            kind,
            cnf_path.display(),
            code_opt,
            proof_path.display(),
            proof_path.metadata().map_or(0, |m| m.len()),
            crate::storage::free_gb(dir),
            detail
        );
    }

    let (conflicts, decisions, parsed_sec) = parse_solver_stats(&stdout_txt, kind);
    // Prefer exact kernel `rusage` CPU time (`ru_utime + ru_stime`); fallback to parsed process-time
    let mut solver_sec = if ru_cpu > 0.0 {
        ru_cpu
    } else {
        parsed_sec.unwrap_or(wall_sec)
    };
    let proof_bytes = fs::metadata(proof_path).map(|m| m.len()).unwrap_or(0);

    if let Some(st) = stop_opt {
        return RawSolveResult {
            status: st,
            wall_sec,
            solver_sec,
            rusage_cpu_sec: ru_cpu,
            conflicts,
            decisions,
            model_text: None,
            proof_bytes,
        };
    }

    match code_opt {
        Some(10) => {
            let model_text = ensure_complete_sat_model(
                tools,
                cnf_path,
                expected_vars,
                &stdout_txt,
                &mut solver_sec,
            );
            RawSolveResult {
                status: SolveStatus::Sat,
                wall_sec,
                solver_sec,
                rusage_cpu_sec: ru_cpu,
                conflicts,
                decisions,
                model_text: Some(model_text),
                proof_bytes,
            }
        }
        Some(20) => RawSolveResult {
            status: SolveStatus::Unsat,
            wall_sec,
            solver_sec,
            rusage_cpu_sec: ru_cpu,
            conflicts,
            decisions,
            model_text: None,
            proof_bytes,
        },
        Some(0) => {
            let st = if Instant::now() + Duration::from_secs(2) >= deadline {
                SolveStatus::BudgetStop
            } else {
                SolveStatus::Timeout
            };
            RawSolveResult {
                status: st,
                wall_sec,
                solver_sec,
                rusage_cpu_sec: ru_cpu,
                conflicts,
                decisions,
                model_text: None,
                proof_bytes,
            }
        }
        Some(rc) => RawSolveResult {
            status: SolveStatus::Error(rc),
            wall_sec,
            solver_sec,
            rusage_cpu_sec: ru_cpu,
            conflicts,
            decisions,
            model_text: None,
            proof_bytes,
        },
        None => RawSolveResult {
            status: SolveStatus::Error(-9),
            wall_sec,
            solver_sec,
            rusage_cpu_sec: ru_cpu,
            conflicts,
            decisions,
            model_text: None,
            proof_bytes,
        },
    }
}

/// Runs `drat-trim -L` and returns `(status, rusage_cpu_sec, detail)`.
#[allow(clippy::too_many_arguments)]
pub fn run_drat_trim(
    tools: &ToolPaths,
    cnf_path: &Path,
    drat_path: &Path,
    lrat_path: &Path,
    timeout_sec: f64,
    deadline: Instant,
    cancel_flag: &AtomicBool,
    global_stop: &AtomicBool,
    max_raw_lrat_bytes: u64,
) -> (String, f64, String) {
    let t0 = Instant::now();
    // Allow brief 10s verification grace for an already-solved UNSAT proof unless SIGTERM/SIGINT
    let eff_deadline = deadline + Duration::from_secs(10);
    let rem = eff_deadline
        .saturating_duration_since(Instant::now())
        .as_secs_f64();
    let eff = timeout_sec.min(rem);
    if eff <= 2.0 || global_stop.load(Ordering::Relaxed) {
        let _ = fs::remove_file(drat_path);
        return ("BUDGET_STOP".to_string(), 0.0, "deadline".to_string());
    }

    let out_p = cnf_path.with_extension("dtout");
    let err_p = cnf_path.with_extension("dterr");
    let fout = match File::create(&out_p) {
        Ok(f) => f,
        Err(e) => {
            let _ = fs::remove_file(drat_path);
            return ("DRAT_TRIM_FAILED".to_string(), 0.0, e.to_string());
        }
    };
    let ferr = match File::create(&err_p) {
        Ok(f) => f,
        Err(e) => {
            let _ = fs::remove_file(&out_p);
            let _ = fs::remove_file(drat_path);
            return ("DRAT_TRIM_FAILED".to_string(), 0.0, e.to_string());
        }
    };

    let mut cmd = Command::new(&tools.drat_trim);
    cmd.arg(cnf_path)
        .arg(drat_path)
        .arg("-L")
        .arg(lrat_path)
        .arg("-t")
        .arg((eff.round().max(10.0) as u64).to_string())
        .stdout(Stdio::from(fout))
        .stderr(Stdio::from(ferr));

    let mut child = match spawn_in_new_session(&mut cmd) {
        Ok(c) => c,
        Err(e) => {
            let _ = fs::remove_file(&out_p);
            let _ = fs::remove_file(&err_p);
            let _ = fs::remove_file(drat_path);
            return ("DRAT_TRIM_FAILED".to_string(), 0.0, e.to_string());
        }
    };

    let (stop_opt, code_opt, ru_cpu) = monitor_child_rusage(
        &mut child,
        eff,
        eff_deadline,
        cancel_flag,
        global_stop,
        Some(lrat_path),
        max_raw_lrat_bytes,
    );
    let wall_sec = t0.elapsed().as_secs_f64();
    let cpu_sec = if ru_cpu > 0.0 { ru_cpu } else { wall_sec };
    let mut txt = fs::read_to_string(&out_p).unwrap_or_default();
    txt.push_str(&fs::read_to_string(&err_p).unwrap_or_default());
    let _ = fs::remove_file(&out_p);
    let _ = fs::remove_file(&err_p);
    let _ = fs::remove_file(drat_path);

    if let Some(st) = stop_opt {
        let _ = fs::remove_file(lrat_path);
        let label = match st {
            SolveStatus::CancelledSat => "CANCELLED_SAT",
            SolveStatus::BudgetStop => "BUDGET_STOP",
            SolveStatus::ProofSizeCap => "DRAT_TRIM_SIZE_CAP",
            _ => "DRAT_TRIM_TIMEOUT",
        };
        return (label.to_string(), cpu_sec, label.to_string());
    }

    let ok = code_opt == Some(0)
        && checker_success(&txt)
        && fs::metadata(lrat_path)
            .map(|m| m.len() > 0)
            .unwrap_or(false);
    if !ok {
        let _ = fs::remove_file(lrat_path);
        let snippet: String = txt.trim().chars().take(200).collect();
        return (
            "DRAT_TRIM_FAILED".to_string(),
            cpu_sec,
            format!("rc={:?}:{}", code_opt, snippet),
        );
    }
    ("OK".to_string(), cpu_sec, String::new())
}

#[allow(clippy::too_many_arguments)]
pub fn verify_and_compress_lrat(
    tools: &ToolPaths,
    cnf_path: &Path,
    lrat_path: &Path,
    dest_zst_path: Option<&Path>,
    archive_lrat: bool,
    timeout_sec: f64,
    deadline: Instant,
    cancel_flag: &AtomicBool,
    global_stop: &AtomicBool,
) -> ProofVerifyResult {
    verify_and_compress_lrat_opts(
        tools,
        cnf_path,
        lrat_path,
        dest_zst_path,
        archive_lrat,
        timeout_sec,
        deadline,
        cancel_flag,
        global_stop,
        true,
    )
}

#[allow(clippy::too_many_arguments)]
pub fn verify_and_compress_lrat_opts(
    tools: &ToolPaths,
    cnf_path: &Path,
    lrat_path: &Path,
    dest_zst_path: Option<&Path>,
    archive_lrat: bool,
    timeout_sec: f64,
    deadline: Instant,
    cancel_flag: &AtomicBool,
    global_stop: &AtomicBool,
    need_raw_sha: bool,
) -> ProofVerifyResult {
    let t_chk = Instant::now();
    // Allow 15s grace past soft budget for `lrat-check` on an already-solved UNSAT proof
    let eff_deadline = deadline + Duration::from_secs(15);
    let out_p = cnf_path.with_extension("lcout");
    let err_p = cnf_path.with_extension("lcerr");
    let fout = match File::create(&out_p) {
        Ok(f) => f,
        Err(e) => {
            return ProofVerifyResult {
                ok: false,
                status: "LRAT_CHECK_FAILED".to_string(),
                detail: e.to_string(),
                drat_trim_sec: 0.0,
                lrat_check_sec: 0.0,
                zstd_sec: 0.0,
                raw_lrat_bytes: 0,
                raw_lrat_sha256: String::new(),
                lrat_zst_bytes: 0,
                lrat_zst_sha256: String::new(),
                lrat_zst_path: String::new(),
            };
        }
    };
    let ferr = match File::create(&err_p) {
        Ok(f) => f,
        Err(e) => {
            let _ = fs::remove_file(&out_p);
            return ProofVerifyResult {
                ok: false,
                status: "LRAT_CHECK_FAILED".to_string(),
                detail: e.to_string(),
                drat_trim_sec: 0.0,
                lrat_check_sec: 0.0,
                zstd_sec: 0.0,
                raw_lrat_bytes: 0,
                raw_lrat_sha256: String::new(),
                lrat_zst_bytes: 0,
                lrat_zst_sha256: String::new(),
                lrat_zst_path: String::new(),
            };
        }
    };

    let mut cmd = Command::new(&tools.lrat_check);
    cmd.arg(cnf_path)
        .arg(lrat_path)
        .stdout(Stdio::from(fout))
        .stderr(Stdio::from(ferr));

    let mut child = match spawn_in_new_session(&mut cmd) {
        Ok(c) => c,
        Err(e) => {
            let _ = fs::remove_file(&out_p);
            let _ = fs::remove_file(&err_p);
            return ProofVerifyResult {
                ok: false,
                status: "LRAT_CHECK_FAILED".to_string(),
                detail: e.to_string(),
                drat_trim_sec: 0.0,
                lrat_check_sec: 0.0,
                zstd_sec: 0.0,
                raw_lrat_bytes: 0,
                raw_lrat_sha256: String::new(),
                lrat_zst_bytes: 0,
                lrat_zst_sha256: String::new(),
                lrat_zst_path: String::new(),
            };
        }
    };

    let (stop_opt, code_opt, ru_cpu) = monitor_child_rusage(
        &mut child,
        timeout_sec.max(120.0),
        eff_deadline,
        cancel_flag,
        global_stop,
        None,
        0,
    );
    let wall_chk = t_chk.elapsed().as_secs_f64();
    let chk_sec = if ru_cpu > 0.0 { ru_cpu } else { wall_chk };
    let mut txt = fs::read_to_string(&out_p).unwrap_or_default();
    txt.push_str(&fs::read_to_string(&err_p).unwrap_or_default());
    let _ = fs::remove_file(&out_p);
    let _ = fs::remove_file(&err_p);

    // Explicitly preserve BUDGET_STOP / CANCELLED_SAT so budget expiry is NEVER misclassified as a fallback!
    if let Some(st) = stop_opt {
        let label = match st {
            SolveStatus::BudgetStop => "BUDGET_STOP",
            SolveStatus::CancelledSat => "CANCELLED_SAT",
            _ => "LRAT_CHECK_TIMEOUT",
        };
        return ProofVerifyResult {
            ok: false,
            status: label.to_string(),
            detail: format!("stop={:?}", st),
            drat_trim_sec: 0.0,
            lrat_check_sec: chk_sec,
            zstd_sec: 0.0,
            raw_lrat_bytes: 0,
            raw_lrat_sha256: String::new(),
            lrat_zst_bytes: 0,
            lrat_zst_sha256: String::new(),
            lrat_zst_path: String::new(),
        };
    }

    if code_opt != Some(0) || !checker_success(&txt) {
        let snippet: String = txt.trim().chars().take(240).collect();
        return ProofVerifyResult {
            ok: false,
            status: "LRAT_CHECK_FAILED".to_string(),
            detail: format!("rc={:?}: {}", code_opt, snippet),
            drat_trim_sec: 0.0,
            lrat_check_sec: chk_sec,
            zstd_sec: 0.0,
            raw_lrat_bytes: 0,
            raw_lrat_sha256: String::new(),
            lrat_zst_bytes: 0,
            lrat_zst_sha256: String::new(),
            lrat_zst_path: String::new(),
        };
    }

    let hash_start = thread_cpu();
    let raw_bytes = fs::metadata(lrat_path).map(|m| m.len()).unwrap_or(0);
    let raw_sha = if need_raw_sha {
        sha256_file(lrat_path).unwrap_or_default()
    } else {
        String::new()
    };

    let mut zst_bytes = 0u64;
    let mut zst_sha = String::new();
    let mut zst_sec = 0.0;
    let mut zst_rel = String::new();
    let mut zst_stop: Option<SolveStatus> = None;

    if archive_lrat {
        if let Some(dest) = dest_zst_path {
            if let Some(parent) = dest.parent() {
                let _ = fs::create_dir_all(parent);
            }
            let tmp_zst = dest.with_extension(format!("{:016x}.tmp", rand::random::<u64>()));
            let tz = Instant::now();
            let mut zcmd = Command::new(&tools.zstd);
            zcmd.arg("-3")
                .arg("-f")
                .arg("-q")
                .arg(lrat_path)
                .arg("-o")
                .arg(&tmp_zst)
                .stdout(Stdio::null())
                .stderr(Stdio::null());
            let mut z_ok = false;
            if let Ok(mut zch) = spawn_in_new_session(&mut zcmd) {
                let z_dl = (Instant::now() + Duration::from_secs(120)).min(eff_deadline);
                let (z_stop, z_rc, z_ru) =
                    monitor_child_rusage(&mut zch, 120.0, z_dl, cancel_flag, global_stop, None, 0);
                zst_sec = if z_ru > 0.0 {
                    z_ru
                } else {
                    tz.elapsed().as_secs_f64()
                };
                z_ok = z_stop.is_none() && z_rc == Some(0);
                zst_stop = z_stop;
            }
            // Publish without replacing a proof from a previous session.
            // A crash between publishing and logging may leave an identical archive.
            if z_ok {
                let publish = || -> std::io::Result<(u64, String)> {
                    let file = File::open(&tmp_zst)?;
                    let bytes = file.metadata()?.len();
                    if bytes == 0 {
                        return Err(std::io::Error::other("empty compressed proof"));
                    }
                    let digest = sha256_file(&tmp_zst)?;
                    file.sync_all()?;
                    if let Err(e) = fs::hard_link(&tmp_zst, dest) {
                        if e.kind() != std::io::ErrorKind::AlreadyExists
                            || sha256_file(dest)? != digest
                        {
                            return Err(e);
                        }
                    }
                    if let Some(parent) = dest.parent() {
                        File::open(parent)?.sync_all()?;
                    }
                    Ok((bytes, digest))
                };
                match publish() {
                    Ok((bytes, digest)) => {
                        zst_bytes = bytes;
                        zst_sha = digest;
                        zst_rel = dest
                            .strip_prefix(&tools.repo_root)
                            .unwrap_or(dest)
                            .display()
                            .to_string();
                    }
                    Err(e) => errln!("[ARCHIVE_ERR] {}: {}", dest.display(), e),
                }
            }
            let _ = fs::remove_file(&tmp_zst);
        }
    }

    if let Some(st) = zst_stop {
        let label = match st {
            SolveStatus::BudgetStop => "BUDGET_STOP",
            SolveStatus::CancelledSat => "CANCELLED_SAT",
            _ => "PROOF_STORAGE_FAILED",
        };
        return ProofVerifyResult {
            ok: false,
            status: label.to_string(),
            detail: format!("zstd interrupted: stop={:?}", st),
            drat_trim_sec: 0.0,
            lrat_check_sec: chk_sec,
            zstd_sec: zst_sec + (thread_cpu() - hash_start),
            raw_lrat_bytes: raw_bytes,
            raw_lrat_sha256: raw_sha,
            lrat_zst_bytes: 0,
            lrat_zst_sha256: String::new(),
            lrat_zst_path: String::new(),
        };
    }

    let ok = raw_bytes > 0
        && (!need_raw_sha || raw_sha.len() == 64)
        && (!archive_lrat || (zst_bytes > 0 && zst_sha.len() == 64 && !zst_rel.is_empty()));
    ProofVerifyResult {
        ok,
        status: if ok {
            "VERIFIED"
        } else {
            "PROOF_STORAGE_FAILED"
        }
        .to_string(),
        detail: if ok {
            String::new()
        } else {
            format!("Cannot hash or retain proof {:?}", dest_zst_path)
        },
        drat_trim_sec: 0.0,
        lrat_check_sec: chk_sec,
        zstd_sec: zst_sec + (thread_cpu() - hash_start),
        raw_lrat_bytes: raw_bytes,
        raw_lrat_sha256: raw_sha,
        lrat_zst_bytes: zst_bytes,
        lrat_zst_sha256: zst_sha,
        lrat_zst_path: zst_rel,
    }
}

pub fn run_march_cu(
    tools: &ToolPaths,
    cnf_path: &Path,
    cubes_path: &Path,
    depth: usize,
    timeout_sec: f64,
) -> (bool, Vec<Vec<i32>>, f64) {
    let t0 = Instant::now();
    let _ = fs::remove_file(cubes_path);
    let mut cmd = Command::new(&tools.march_cu);
    cmd.arg(cnf_path)
        .arg("-d")
        .arg(depth.to_string())
        .arg("-o")
        .arg(cubes_path)
        .stdout(Stdio::null())
        .stderr(Stdio::null());

    let mut child = match spawn_in_new_session(&mut cmd) {
        Ok(c) => c,
        Err(_) => return (false, Vec::new(), t0.elapsed().as_secs_f64()),
    };
    let dummy_false = AtomicBool::new(false);
    let deadline = Instant::now() + Duration::from_secs_f64(timeout_sec);
    let (stop_opt, _, ru_cpu) = monitor_child_rusage(
        &mut child,
        timeout_sec,
        deadline,
        &dummy_false,
        &dummy_false,
        None,
        0,
    );
    let cpu_sec = if ru_cpu > 0.0 {
        ru_cpu
    } else {
        t0.elapsed().as_secs_f64()
    };
    if stop_opt.is_some() || !cubes_path.exists() {
        let _ = fs::remove_file(cubes_path);
        return (false, Vec::new(), cpu_sec);
    }

    let mut cubes = Vec::new();
    if let Ok(f) = File::open(cubes_path) {
        let reader = BufReader::new(f);
        for line in reader.lines().map_while(Result::ok) {
            let s = line.trim();
            if !s.starts_with("a ") {
                continue;
            }
            let mut lits = Vec::new();
            for tok in s.split_whitespace().skip(1) {
                if let Ok(v) = tok.parse::<i32>() {
                    if v == 0 {
                        break;
                    }
                    lits.push(v);
                }
            }
            if !lits.is_empty() {
                cubes.push(lits);
            }
        }
    }
    let _ = fs::remove_file(cubes_path);
    let ok = cubes.len() >= 2;
    (ok, cubes, cpu_sec)
}

pub fn generate_tautology_cubes(vars: &[i32]) -> Vec<Vec<i32>> {
    let k = vars.len().min(3);
    if k == 0 {
        return Vec::new();
    }
    let mut cubes = Vec::with_capacity(1 << k);
    for mask in 0..(1usize << k) {
        let mut c = Vec::with_capacity(k);
        for (i, &v) in vars[..k].iter().enumerate() {
            if (mask & (1 << i)) != 0 {
                c.push(v);
            } else {
                c.push(-v);
            }
        }
        cubes.push(c);
    }
    cubes
}

pub fn verify_sat_via_python(
    tools: &ToolPaths,
    target_id: &str,
    branch_id: usize,
    assume_minimal: bool,
    specs_cache_dir: &Path,
    branch_tag: &str,
    witness_dir: &Path,
    tmp_dir: &Path,
    model_text: &str,
    cpu: &mut f64,
) -> Result<String, String> {
    let model_path = tmp_dir.join(format!(
        "sat_model_{}_{}.txt",
        std::process::id(),
        branch_tag
    ));
    {
        let mut f =
            File::create(&model_path).map_err(|e| format!("Failed creating model file: {}", e))?;
        f.write_all(model_text.as_bytes())
            .map_err(|e| format!("Failed writing model file: {}", e))?;
    }
    let bridge = tools.repo_root.join("tools/export_target_base_cnf.py");
    let out = timed_output(
        Command::new("python3")
            .arg(&bridge)
            .arg("verify-sat")
            .arg("--target-id")
            .arg(target_id)
            .arg("--branch-id")
            .arg(branch_id.to_string())
            .arg("--assume-minimal")
            .arg(if assume_minimal { "1" } else { "0" })
            .arg("--cache-dir")
            .arg(specs_cache_dir)
            .arg("--model-file")
            .arg(&model_path)
            .arg("--branch-tag")
            .arg(branch_tag)
            .arg("--witness-dir")
            .arg(witness_dir),
        cpu,
    )
    .map_err(|e| format!("Failed spawning verify-sat: {}", e))?;
    let _ = fs::remove_file(&model_path);

    if out.0 != Some(0) {
        return Err(format!("SAT witness verification FAILED: {}", out.2));
    }
    let stdout_txt = String::from_utf8_lossy(&out.1);
    let val: serde_json::Value = serde_json::from_str(stdout_txt.trim())
        .map_err(|e| format!("Invalid verify-sat JSON '{}': {}", stdout_txt.trim(), e))?;
    if !val
        .get("verified")
        .and_then(|v| v.as_bool())
        .unwrap_or(false)
    {
        return Err("verify-sat returned verified=false".to_string());
    }
    Ok(val
        .get("witness_file")
        .and_then(|v| v.as_str())
        .unwrap_or("")
        .to_string())
}

pub fn checker_success(text: &str) -> bool {
    text.lines()
        .any(|l| matches!(l.trim(), "c VERIFIED" | "s VERIFIED"))
        && !text.contains("NOT VERIFIED")
        && !text.contains("Verification incomplete")
}

#[test]
fn negative_checker_output_is_not_success() {
    assert!(!checker_success("c NOT VERIFIED"));
    assert!(!checker_success("c VERIFIED\ns NOT VERIFIED"));
    assert!(!checker_success("c Verification incomplete\nc VERIFIED"));
    assert!(checker_success("c VERIFIED\nc time 1"));
    assert!(checker_success("s VERIFIED"));
}

#[test]
fn adaptive_poll_handles_fast_exit_and_skip_raw_sha() {
    let mut child = spawn_in_new_session(Command::new("sh").args(["-c", "exit 0"])).unwrap();
    let dl = Instant::now() + Duration::from_secs(5);
    let no = AtomicBool::new(false);
    let t0 = Instant::now();
    let (stop, rc, _cpu) = monitor_child_rusage(&mut child, 5.0, dl, &no, &no, None, 0);
    assert!(stop.is_none());
    assert_eq!(rc, Some(0));
    assert!(t0.elapsed() < Duration::from_secs(1));

    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap();
    let lrat_bin = root.join("work/bin/lrat-check-frontier");
    if !lrat_bin.exists() {
        return;
    }
    let tmp = std::env::temp_dir().join(format!("solver_opts_test_{}", std::process::id()));
    let _ = fs::create_dir_all(&tmp);
    let cnf = tmp.join("t.cnf");
    let proof = tmp.join("t.lrat");
    fs::write(&cnf, "p cnf 1 2\n1 0\n-1 0\n").unwrap();
    fs::write(&proof, "3 0 1 2 0\n").unwrap();
    let tools = ToolPaths {
        repo_root: root.to_path_buf(),
        kissat: lrat_bin.clone(),
        cadical: lrat_bin.clone(),
        nodus: lrat_bin.clone(),
        drat_trim: lrat_bin.clone(),
        lrat_check: lrat_bin,
        march_cu: root.join("work/bin/march_cu"),
        zstd: PathBuf::from("zstd"),
    };
    let v_no_sha =
        verify_and_compress_lrat_opts(&tools, &cnf, &proof, None, false, 10.0, dl, &no, &no, false);
    assert!(v_no_sha.ok, "{:?}", v_no_sha);
    assert!(v_no_sha.raw_lrat_bytes > 0);
    assert!(v_no_sha.raw_lrat_sha256.is_empty());

    let v_sha =
        verify_and_compress_lrat_opts(&tools, &cnf, &proof, None, false, 10.0, dl, &no, &no, true);
    assert!(v_sha.ok, "{:?}", v_sha);
    assert_eq!(v_sha.raw_lrat_sha256.len(), 64);
    assert_eq!(v_sha.raw_lrat_bytes, v_no_sha.raw_lrat_bytes);

    // Pre-cancelled flag interrupts verification cleanly.
    let zdest = tmp.join("out.lrat.zst");
    let v_cancel = verify_and_compress_lrat_opts(
        &tools,
        &cnf,
        &proof,
        Some(&zdest),
        true,
        10.0,
        dl,
        &AtomicBool::new(true),
        &no,
        false,
    );
    assert!(!v_cancel.ok);
    assert_eq!(v_cancel.status, "CANCELLED_SAT");
    let _ = fs::remove_dir_all(&tmp);
}
