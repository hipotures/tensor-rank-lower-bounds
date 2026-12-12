//! Batch DIMACS emission for independent, cross-host audits and paired timings.
use crate::cnf::{BaseCnfCache, KG3_ENCODING};
use crate::types::{atomic_write_json, LeafSpec};
use serde::Deserialize;
use serde_json::json;
use std::collections::HashSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

#[derive(Deserialize)]
struct Case {
    spec: LeafSpec,
    encoding: Option<String>,
}

fn usage() -> (f64, i64) {
    let mut cpu = 0.0;
    let mut rss = 0;
    for who in [libc::RUSAGE_SELF, libc::RUSAGE_CHILDREN] {
        // SAFETY: getrusage initializes the supplied instance.
        let mut r: libc::rusage = unsafe { std::mem::zeroed() };
        assert_eq!(unsafe { libc::getrusage(who, &mut r) }, 0);
        cpu += (r.ru_utime.tv_sec + r.ru_stime.tv_sec) as f64
            + (r.ru_utime.tv_usec + r.ru_stime.tv_usec) as f64 / 1e6;
        rss = rss.max(r.ru_maxrss as i64);
    }
    (cpu, rss)
}

pub fn emit(
    root: &Path,
    cases: &Path,
    specs: PathBuf,
    bases: PathBuf,
    out: &Path,
) -> Result<(), String> {
    let cases: Vec<Case> = serde_json::from_slice(&fs::read(cases).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;
    fs::create_dir(out).map_err(|e| e.to_string())?;
    let cache = BaseCnfCache::new(root.to_owned(), specs, bases);
    let mut kg = None;
    let mut seen = HashSet::new();
    let mut rows = vec![];
    for (i, case) in cases.into_iter().enumerate() {
        let spec = case.spec;
        let path = out.join(format!("{i}.cnf"));
        let start = Instant::now();
        let before = usage().0;
        let base = cache.get(&spec.target_id, spec.branch_id, spec.assume_minimal)?;
        let base_cpu = usage().0 - before;
        let encoding = case.encoding.as_deref();
        let cold = if encoding == Some(KG3_ENCODING) {
            if kg.is_none() {
                kg = Some(cache.kg3_templates()?);
                true
            } else {
                false
            }
        } else {
            encoding.is_some()
                && seen.insert((
                    spec.target_id.clone(),
                    spec.branch_id,
                    spec.assume_minimal,
                    case.encoding.clone(),
                ))
        };
        let (nv, nc) = cache
            .write_job(&base, &spec, encoding, kg.as_ref(), &path)
            .map_err(|e| e.to_string())?;
        let (cpu, rss) = usage();
        rows.push(json!({"index":i,"encoding":encoding,"cold_template":cold,
            "base_cpu_sec":base_cpu,"cpu_sec":cpu-before,"wall_sec":start.elapsed().as_secs_f64(),
            "process_peak_rss_kib":rss,"vars":nv,"clauses":nc,
            "bytes":fs::metadata(&path).map_err(|e|e.to_string())?.len(),
            "sha256":crate::solver::sha256_file(&path).map_err(|e|e.to_string())?}));
    }
    atomic_write_json(&out.join("metrics.json"), &rows, true).map_err(|e| e.to_string())
}
