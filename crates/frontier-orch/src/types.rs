use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::ffi::CString;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::ffi::OsStrExt;
use std::path::{Component, Path};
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

/// Verify whether `gid` is strictly a single-user User Private Group (UPG) for `euid`
/// (i.e., `euid != 0`, `gid == egid`, `euid` is the sole `/etc/passwd` user with primary `gid`,
/// and `/etc/group` lists no other user in group `gid`).
fn is_sole_member_user_private_group(euid: u32, gid: u32) -> bool {
    if euid == 0 || gid != unsafe { libc::getegid() } {
        return false;
    }
    let Ok(passwd) = fs::read_to_string("/etc/passwd") else {
        return false;
    };
    let mut my_name: Option<String> = None;
    let mut gid_users = 0usize;
    for line in passwd.lines() {
        let mut parts = line.split(':');
        let (Some(name), Some(_pw), Some(uid_s), Some(gid_s)) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        let Ok(u) = uid_s.parse::<u32>() else {
            continue;
        };
        let Ok(g) = gid_s.parse::<u32>() else {
            continue;
        };
        if u == euid {
            if g != gid {
                return false;
            }
            my_name = Some(name.to_string());
        }
        if g == gid {
            gid_users += 1;
        }
    }
    let Some(my_name) = my_name else {
        return false;
    };
    if gid_users != 1 {
        return false;
    }
    let Ok(group) = fs::read_to_string("/etc/group") else {
        return false;
    };
    for line in group.lines() {
        let mut parts = line.split(':');
        let (Some(_gname), Some(_gpw), Some(gid_s), Some(members)) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            continue;
        };
        let Ok(g) = gid_s.parse::<u32>() else {
            continue;
        };
        if g == gid {
            return members
                .split(',')
                .map(str::trim)
                .filter(|m| !m.is_empty())
                .all(|m| m == my_name);
        }
    }
    false
}

fn check_protected_stat(
    st: &libc::stat,
    path_desc: &str,
    allow_sticky_writable: bool,
) -> std::io::Result<()> {
    let euid = unsafe { libc::geteuid() };
    let egid = unsafe { libc::getegid() };
    if st.st_uid != 0 && st.st_uid != euid {
        return Err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            format!(
                "Untrusted owner uid={} on {} (expected root or euid={})",
                st.st_uid, path_desc, euid
            ),
        ));
    }
    let mode = st.st_mode & 0o7777;
    let sticky = (mode & 0o1000) != 0;
    if (mode & 0o002) != 0 && !(allow_sticky_writable && sticky) {
        return Err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            format!(
                "Unsafe world-writable non-sticky mode {:04o} on {}",
                mode, path_desc
            ),
        ));
    }
    if (mode & 0o020) != 0 {
        let safe_sticky = allow_sticky_writable && sticky;
        let safe_upg = st.st_uid == euid
            && st.st_gid == egid
            && is_sole_member_user_private_group(euid, st.st_gid);
        if !safe_sticky && !safe_upg {
            return Err(std::io::Error::new(
                std::io::ErrorKind::PermissionDenied,
                format!(
                    "Unsafe group-writable mode {:04o} (gid={}) on {}",
                    mode, st.st_gid, path_desc
                ),
            ));
        }
    }
    Ok(())
}

/// Open an existing directory by walking its canonical path component-by-component from `/`
/// via `openat(..., O_RDONLY | O_DIRECTORY | O_NOFOLLOW | O_CLOEXEC)` so no intermediate
/// symlink swap can redirect directory resolution (Audit H2/H3).
pub fn open_dir_chain_nofollow(path: &Path) -> std::io::Result<OwnedFd> {
    let canon = fs::canonicalize(path)?;
    let root_c = CString::new("/").unwrap();
    let root_fd = unsafe {
        libc::open(
            root_c.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
        )
    };
    if root_fd < 0 {
        return Err(std::io::Error::last_os_error());
    }
    let mut cur = unsafe { OwnedFd::from_raw_fd(root_fd) };
    for comp in canon.components() {
        match comp {
            Component::RootDir | Component::CurDir => continue,
            Component::Normal(name) => {
                let cname = CString::new(name.as_bytes()).map_err(|_| {
                    std::io::Error::new(
                        std::io::ErrorKind::InvalidInput,
                        "NUL byte in directory path component",
                    )
                })?;
                let next_fd = unsafe {
                    libc::openat(
                        cur.as_raw_fd(),
                        cname.as_ptr(),
                        libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                    )
                };
                if next_fd < 0 {
                    return Err(std::io::Error::last_os_error());
                }
                cur = unsafe { OwnedFd::from_raw_fd(next_fd) };
            }
            Component::ParentDir | Component::Prefix(_) => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!("Unexpected non-canonical path component in {}", canon.display()),
                ));
            }
        }
    }
    Ok(cur)
}

/// Enforce that `path` and every ancestor directory up to `/` are real directories opened
/// component-by-component (`openat(..., O_DIRECTORY | O_NOFOLLOW)`), owned by `root` or
/// current `euid`, and not world-writable or shared-group-writable unless the sticky bit
/// (`0o1000`) is set (Audit H2/H3). Returns the pinned `OwnedFd` of `path`.
pub fn verify_protected_dir_chain(path: &Path) -> std::io::Result<OwnedFd> {
    let canon = fs::canonicalize(path)?;
    let root_c = CString::new("/").unwrap();
    let root_fd = unsafe {
        libc::open(
            root_c.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_CLOEXEC,
        )
    };
    if root_fd < 0 {
        return Err(std::io::Error::last_os_error());
    }
    let mut cur = unsafe { OwnedFd::from_raw_fd(root_fd) };
    let mut walked = std::path::PathBuf::from("/");

    let mut st: libc::stat = unsafe { std::mem::zeroed() };
    if unsafe { libc::fstat(cur.as_raw_fd(), &mut st) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    check_protected_stat(&st, "/", true)?;

    for comp in canon.components() {
        match comp {
            Component::RootDir | Component::CurDir => continue,
            Component::Normal(name) => {
                walked.push(name);
                let cname = CString::new(name.as_bytes()).map_err(|_| {
                    std::io::Error::new(
                        std::io::ErrorKind::InvalidInput,
                        "NUL byte in directory path component",
                    )
                })?;
                let next_fd = unsafe {
                    libc::openat(
                        cur.as_raw_fd(),
                        cname.as_ptr(),
                        libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                    )
                };
                if next_fd < 0 {
                    return Err(std::io::Error::last_os_error());
                }
                cur = unsafe { OwnedFd::from_raw_fd(next_fd) };
                if unsafe { libc::fstat(cur.as_raw_fd(), &mut st) } != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                if (st.st_mode & libc::S_IFMT) != libc::S_IFDIR {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::PermissionDenied,
                        format!("{} is not a directory", walked.display()),
                    ));
                }
                check_protected_stat(&st, &walked.display().to_string(), true)?;
            }
            Component::ParentDir | Component::Prefix(_) => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!("Unexpected path component in {}", canon.display()),
                ));
            }
        }
    }
    Ok(cur)
}

/// Verify that a regular file (e.g. a pinned external tool binary) AND its entire ancestor
/// directory chain are protected, returning the opened `fs::File` descriptor obtained via
/// `openat(..., O_NOFOLLOW)` relative to the verified parent directory descriptor (Audit H2/H3).
pub fn verify_protected_file_and_parents(path: &Path) -> std::io::Result<fs::File> {
    let canon = fs::canonicalize(path)?;
    let parent = canon.parent().ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("Path {} has no parent directory", canon.display()),
        )
    })?;
    let fname = canon.file_name().ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("Path {} has no file name", canon.display()),
        )
    })?;
    let parent_fd = verify_protected_dir_chain(parent)?;
    let c_fname = CString::new(fname.as_bytes()).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "NUL byte in file name",
        )
    })?;
    let fd = unsafe {
        libc::openat(
            parent_fd.as_raw_fd(),
            c_fname.as_ptr(),
            libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
        )
    };
    if fd < 0 {
        return Err(std::io::Error::last_os_error());
    }
    let file = fs::File::from(unsafe { OwnedFd::from_raw_fd(fd) });
    let mut st: libc::stat = unsafe { std::mem::zeroed() };
    if unsafe { libc::fstat(file.as_raw_fd(), &mut st) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    if (st.st_mode & libc::S_IFMT) != libc::S_IFREG {
        return Err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            format!("{} is not a regular file", canon.display()),
        ));
    }
    check_protected_stat(&st, &canon.display().to_string(), false)?;
    Ok(file)
}

/// Atomically write JSON to a fresh, non-existent path inside a verified protected parent
/// directory while retaining descriptor identity through publication (Audit H2/H3):
/// - On Linux, creates an unnamed `O_TMPFILE` inode inside the pinned `parent_fd`, writes and
///   `sync_all()`s it, then atomically materializes it via `linkat("/proc/self/fd/<fd>", parent_fd,
///   fname, AT_SYMLINK_FOLLOW)` (refusing overwrite with `EEXIST`).
/// - Falls back to opening the final path directly with `O_CREAT | O_EXCL | O_NOFOLLOW` inside
///   `parent_fd` (unlinking on write error) if the filesystem does not support `O_TMPFILE`.
pub fn atomic_write_fresh_json<T: Serialize>(
    path: &Path,
    data: &T,
    compact: bool,
) -> std::io::Result<()> {
    let fname = path.file_name().ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("Output path {} has no file name", path.display()),
        )
    })?;
    let c_fname = CString::new(fname.as_bytes()).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "NUL byte in output file name",
        )
    })?;
    if fs::symlink_metadata(path).is_ok() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            format!(
                "Refusing to overwrite existing output file {}; specify a fresh output path",
                path.display()
            ),
        ));
    }
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    // Verify the deepest existing ancestor is protected BEFORE creating missing subdirectories.
    let mut existing_anc = parent;
    while !existing_anc.exists() {
        existing_anc = existing_anc.parent().unwrap_or_else(|| Path::new("/"));
    }
    let _ = verify_protected_dir_chain(existing_anc)?;
    if !parent.exists() {
        fs::create_dir_all(parent)?;
    }
    let parent_fd = verify_protected_dir_chain(parent)?;

    // Reject existing entry (including dangling symlinks) relative to pinned parent_fd.
    let mut existing_st: libc::stat = unsafe { std::mem::zeroed() };
    if unsafe {
        libc::fstatat(
            parent_fd.as_raw_fd(),
            c_fname.as_ptr(),
            &mut existing_st,
            libc::AT_SYMLINK_NOFOLLOW,
        )
    } == 0
    {
        return Err(std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            format!(
                "Refusing to overwrite existing output file {}; specify a fresh output path",
                path.display()
            ),
        ));
    }

    let bytes = if compact {
        serde_json::to_vec(data)
    } else {
        serde_json::to_vec_pretty(data)
    }
    .map_err(|e| std::io::Error::new(std::io::ErrorKind::Other, e))?;

    #[cfg(target_os = "linux")]
    {
        let dot = CString::new(".").unwrap();
        let tmp_fd = unsafe {
            libc::openat(
                parent_fd.as_raw_fd(),
                dot.as_ptr(),
                libc::O_TMPFILE | libc::O_RDWR | libc::O_CLOEXEC,
                0o600 as libc::c_uint,
            )
        };
        if tmp_fd >= 0 {
            let mut f = fs::File::from(unsafe { OwnedFd::from_raw_fd(tmp_fd) });
            f.write_all(&bytes)?;
            f.sync_all()?;
            let proc_fd = CString::new(format!("/proc/self/fd/{}", f.as_raw_fd())).unwrap();
            let rc = unsafe {
                libc::linkat(
                    libc::AT_FDCWD,
                    proc_fd.as_ptr(),
                    parent_fd.as_raw_fd(),
                    c_fname.as_ptr(),
                    libc::AT_SYMLINK_FOLLOW,
                )
            };
            if rc != 0 {
                return Err(std::io::Error::last_os_error());
            }
            drop(f);
            let _ = unsafe { libc::fsync(parent_fd.as_raw_fd()) };
            return Ok(());
        }
        let err = std::io::Error::last_os_error();
        let raw = err.raw_os_error();
        if raw != Some(libc::EOPNOTSUPP)
            && raw != Some(libc::EISDIR)
            && raw != Some(libc::EINVAL)
            && raw != Some(libc::ENOENT)
        {
            return Err(err);
        }
    }

    // Fallback: open final destination directly via O_CREAT | O_EXCL | O_NOFOLLOW inside parent_fd.
    let fd = unsafe {
        libc::openat(
            parent_fd.as_raw_fd(),
            c_fname.as_ptr(),
            libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            0o600 as libc::c_uint,
        )
    };
    if fd < 0 {
        return Err(std::io::Error::last_os_error());
    }
    let mut f = fs::File::from(unsafe { OwnedFd::from_raw_fd(fd) });
    if let Err(e) = f.write_all(&bytes).and_then(|()| f.sync_all()) {
        drop(f);
        unsafe {
            libc::unlinkat(parent_fd.as_raw_fd(), c_fname.as_ptr(), 0);
        }
        return Err(e);
    }
    drop(f);
    let _ = unsafe { libc::fsync(parent_fd.as_raw_fd()) };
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
