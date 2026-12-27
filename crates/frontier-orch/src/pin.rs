//! Linux physical-core / CCD-aware CPU affinity discovery and pinning.
//!
//! Ported from `nodus::sat_parallel` so leaf solver and verification subprocesses
//! bind to dedicated physical CPU cores (`sched_setaffinity`) without migrating
//! across CCD0/CCD1 or contending on SMT siblings.

use serde::{Deserialize, Serialize};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum PinMode {
    /// Pin across physical cores first (one worker per physical core before SMT siblings).
    #[default]
    Physical,
    /// Pin to physical cores on the largest L3-cache domain (e.g. 3D V-Cache CCD0) first.
    Ccd0,
    /// Disable explicit CPU affinity pinning.
    Off,
}

impl PinMode {
    pub fn as_str(self) -> &'static str {
        match self {
            PinMode::Physical => "physical",
            PinMode::Ccd0 => "ccd0",
            PinMode::Off => "off",
        }
    }

    #[allow(dead_code)]
    pub fn parse(s: &str) -> Option<Self> {
        match s.trim().to_ascii_lowercase().as_str() {
            "physical" | "phys" => Some(Self::Physical),
            "ccd0" | "vcache" => Some(Self::Ccd0),
            "off" | "none" => Some(Self::Off),
            _ => None,
        }
    }
}

thread_local! {
    /// Active pinned logical CPU ID for the current worker thread.
    /// Spawned child processes inherit this pin cleanly inside `pre_exec`.
    static WORKER_PIN_CPU: Cell<Option<usize>> = const { Cell::new(None) };
}

pub fn current_pin_cpu() -> Option<usize> {
    WORKER_PIN_CPU.with(Cell::get)
}

pub fn set_worker_pin_cpu(cpu: Option<usize>) -> Option<usize> {
    WORKER_PIN_CPU.with(|cell| cell.replace(cpu))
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

fn parse_cache_size_kb(s: &str) -> u64 {
    let t = s.trim();
    if let Some(n) = t.strip_suffix('K').or_else(|| t.strip_suffix('k')) {
        n.parse::<u64>().unwrap_or(0)
    } else if let Some(n) = t.strip_suffix('M').or_else(|| t.strip_suffix('m')) {
        n.parse::<u64>().unwrap_or(0) * 1024
    } else {
        t.parse::<u64>().unwrap_or(0) / 1024
    }
}

/// Discover preferred Linux CPU IDs in priority order for `mode`.
pub fn discover_cpus(mode: PinMode) -> Vec<usize> {
    if mode == PinMode::Off {
        return Vec::new();
    }
    let online = fs::read_to_string("/sys/devices/system/cpu/online")
        .map(|s| parse_cpu_list(&s))
        .unwrap_or_default();
    if online.is_empty() {
        return Vec::new();
    }

    // Group logical CPUs into physical cores using `thread_siblings_list`.
    let mut phys_primaries: BTreeSet<usize> = BTreeSet::new();
    let mut primary_of: BTreeMap<usize, usize> = BTreeMap::new();
    for &c in &online {
        let sib_path = format!("/sys/devices/system/cpu/cpu{c}/topology/thread_siblings_list");
        let sibs = fs::read_to_string(&sib_path)
            .map(|s| parse_cpu_list(&s))
            .unwrap_or_else(|_| vec![c]);
        let primary = sibs.first().copied().unwrap_or(c);
        primary_of.insert(c, primary);
        phys_primaries.insert(primary);
    }

    let mut all_phys: Vec<usize> = phys_primaries.iter().copied().collect();
    let all_smt: Vec<usize> = online
        .iter()
        .copied()
        .filter(|c| !phys_primaries.contains(c))
        .collect();

    if mode == PinMode::Physical {
        all_phys.extend(all_smt);
        return all_phys;
    }

    // PinMode::Ccd0: prioritize the L3 cache domain with the largest cache size.
    let mut best_l3_kb = 0u64;
    let mut best_group: Vec<usize> = Vec::new();
    for &c in &all_phys {
        let size_path = format!("/sys/devices/system/cpu/cpu{c}/cache/index3/size");
        let list_path = format!("/sys/devices/system/cpu/cpu{c}/cache/index3/shared_cpu_list");
        let kb = fs::read_to_string(&size_path)
            .map(|s| parse_cache_size_kb(&s))
            .unwrap_or(0);
        if kb > best_l3_kb {
            if let Ok(list_s) = fs::read_to_string(&list_path) {
                let grp = parse_cpu_list(&list_s);
                if !grp.is_empty() {
                    best_l3_kb = kb;
                    best_group = grp;
                }
            }
        }
    }

    if best_group.is_empty() {
        all_phys.extend(all_smt);
        return all_phys;
    }

    let grp_set: BTreeSet<usize> = best_group.into_iter().collect();
    let mut ordered = Vec::with_capacity(online.len());
    for &c in &all_phys {
        if grp_set.contains(&c) {
            ordered.push(c);
        }
    }
    for &c in &all_phys {
        if !grp_set.contains(&c) {
            ordered.push(c);
        }
    }
    for &c in &all_smt {
        if grp_set.contains(&c) {
            ordered.push(c);
        }
    }
    for &c in &all_smt {
        if !grp_set.contains(&c) {
            ordered.push(c);
        }
    }
    ordered
}

/// Async-signal-safe helper to bind the calling thread/process to a single logical CPU.
/// Safe to invoke inside `CommandExt::pre_exec` (zero heap allocation, raw syscall only).
#[inline]
pub fn pin_current_thread(cpu: usize) -> bool {
    #[cfg(target_os = "linux")]
    {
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
    #[cfg(not(target_os = "linux"))]
    {
        let _ = cpu;
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_cpu_list_handles_ranges_and_singles() {
        assert_eq!(parse_cpu_list("0-3,8,10-11\n"), vec![0, 1, 2, 3, 8, 10, 11]);
        assert_eq!(parse_cpu_list(""), Vec::<usize>::new());
    }

    #[test]
    fn discover_cpus_off_is_empty_and_physical_is_unique() {
        assert!(discover_cpus(PinMode::Off).is_empty());
        let phys = discover_cpus(PinMode::Physical);
        let uniq: BTreeSet<usize> = phys.iter().copied().collect();
        assert_eq!(phys.len(), uniq.len());
        #[cfg(target_os = "linux")]
        assert!(!phys.is_empty());
    }
}
