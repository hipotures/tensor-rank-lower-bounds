use serde::{Deserialize, Serialize};
use std::collections::{HashMap, VecDeque};
use std::ffi::{CString, OsString};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd, RawFd};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::path::{Component, Path, PathBuf};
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

const MAX_PROTECTED_SYMLINKS: usize = 40;

#[derive(Debug, Clone)]
enum PathStep {
    CurDir,
    ParentDir,
    Normal(OsString),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ProtectedWalkMode {
    /// Every component must exist and resolve to a protected directory.
    #[allow(dead_code)]
    ExistingDir,
    /// Existing prefix must be protected directories; missing tail components are created
    /// directly inside the verified parent descriptor (`mkdirat(..., 0o700)`).
    CreateDir,
    /// Existing prefix must be protected directories; stop at the first genuinely missing
    /// normal component without creating anything (and reject `..` in the missing suffix).
    ExistingPrefixOnly,
    /// Every intermediate component resolves to a protected directory and the final component
    /// resolves to a protected regular file.
    ExistingRegularFile,
}

enum ProtectedWalkResult {
    Dir {
        fd: OwnedFd,
        canon: PathBuf,
    },
    Prefix {
        fd: OwnedFd,
        canon: PathBuf,
        all_existed: bool,
    },
    File {
        file: fs::File,
        canon: PathBuf,
    },
}

fn open_verified_root() -> std::io::Result<(OwnedFd, PathBuf)> {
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
    let fd = unsafe { OwnedFd::from_raw_fd(root_fd) };
    let mut st: libc::stat = unsafe { std::mem::zeroed() };
    if unsafe { libc::fstat(fd.as_raw_fd(), &mut st) } != 0 {
        return Err(std::io::Error::last_os_error());
    }
    if (st.st_mode & libc::S_IFMT) != libc::S_IFDIR {
        return Err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            "/ is not a directory",
        ));
    }
    check_protected_stat(&st, "/", true)?;
    Ok((fd, PathBuf::from("/")))
}

fn check_protected_symlink_owner(st: &libc::stat, path_desc: &str) -> std::io::Result<()> {
    let euid = unsafe { libc::geteuid() };
    if st.st_uid != 0 && st.st_uid != euid {
        return Err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            format!(
                "Untrusted symlink owner uid={} on {} (expected root or euid={})",
                st.st_uid, path_desc, euid
            ),
        ));
    }
    Ok(())
}

fn readlinkat_os(dir_fd: RawFd, cname: &CString) -> std::io::Result<OsString> {
    let mut buf = vec![0u8; 256];
    loop {
        let n = unsafe {
            libc::readlinkat(
                dir_fd,
                cname.as_ptr(),
                buf.as_mut_ptr() as *mut libc::c_char,
                buf.len(),
            )
        };
        if n < 0 {
            return Err(std::io::Error::last_os_error());
        }
        let n = n as usize;
        if n < buf.len() {
            buf.truncate(n);
            return Ok(OsString::from_vec(buf));
        }
        let new_len = buf.len().checked_mul(2).ok_or_else(|| {
            std::io::Error::new(std::io::ErrorKind::InvalidData, "Symlink target too long")
        })?;
        if new_len > 65536 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "Symlink target exceeds 64 KiB",
            ));
        }
        buf.resize(new_len, 0);
    }
}

fn collect_path_steps(p: &Path) -> std::io::Result<(bool, Vec<PathStep>)> {
    let mut is_abs = false;
    let mut steps = Vec::new();
    for comp in p.components() {
        match comp {
            Component::RootDir => is_abs = true,
            Component::CurDir => steps.push(PathStep::CurDir),
            Component::ParentDir => steps.push(PathStep::ParentDir),
            Component::Normal(s) => steps.push(PathStep::Normal(s.to_os_string())),
            Component::Prefix(_) => {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidInput,
                    format!("Unsupported path prefix in {}", p.display()),
                ));
            }
        }
    }
    Ok((is_abs, steps))
}

/// Walk `path` component-by-component from `/` (or verified `current_dir()` if relative) WITHOUT
/// calling `fs::canonicalize` beforehand. Every ancestor along BOTH the supplied lexical alias
/// path AND every symlink target path encountered is verified for owner (`root` or `euid`) and
/// non-writable permissions (allowing sticky `0o1000` or verified sole-member UPG on directories),
/// and every symlink itself must be owned by `root` or `euid` (Audit H2/H3).
fn walk_protected_path(path: &Path, mode: ProtectedWalkMode) -> std::io::Result<ProtectedWalkResult> {
    if path.as_os_str().is_empty() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "Empty path cannot be verified",
        ));
    }

    let (mut cur_fd, mut cur_canon) = open_verified_root()?;
    let mut queue: VecDeque<PathStep> = VecDeque::new();
    let (is_abs, path_steps) = collect_path_steps(path)?;
    if !is_abs {
        let cwd = std::env::current_dir()?;
        let (_, cwd_steps) = collect_path_steps(&cwd)?;
        for s in cwd_steps {
            queue.push_back(s);
        }
    }
    for s in path_steps {
        queue.push_back(s);
    }

    let mut symlink_depth = 0usize;
    let dotdot_c = CString::new("..").unwrap();

    while let Some(step) = queue.pop_front() {
        match step {
            PathStep::CurDir => {
                if mode == ProtectedWalkMode::ExistingRegularFile && queue.is_empty() {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::PermissionDenied,
                        format!("{} is a directory, not a regular file", cur_canon.display()),
                    ));
                }
            }
            PathStep::ParentDir => {
                if mode == ProtectedWalkMode::ExistingRegularFile && queue.is_empty() {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::PermissionDenied,
                        format!("{} resolves to a directory, not a regular file", path.display()),
                    ));
                }
                let next_fd = unsafe {
                    libc::openat(
                        cur_fd.as_raw_fd(),
                        dotdot_c.as_ptr(),
                        libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                    )
                };
                if next_fd < 0 {
                    return Err(std::io::Error::last_os_error());
                }
                let next_fd = unsafe { OwnedFd::from_raw_fd(next_fd) };
                if cur_canon != Path::new("/") {
                    cur_canon.pop();
                    if cur_canon.as_os_str().is_empty() {
                        cur_canon = PathBuf::from("/");
                    }
                }
                let mut st: libc::stat = unsafe { std::mem::zeroed() };
                if unsafe { libc::fstat(next_fd.as_raw_fd(), &mut st) } != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                if (st.st_mode & libc::S_IFMT) != libc::S_IFDIR {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::PermissionDenied,
                        format!("{} is not a directory", cur_canon.display()),
                    ));
                }
                check_protected_stat(&st, &cur_canon.display().to_string(), true)?;
                cur_fd = next_fd;
            }
            PathStep::Normal(name) => {
                let cname = CString::new(name.as_bytes()).map_err(|_| {
                    std::io::Error::new(
                        std::io::ErrorKind::InvalidInput,
                        "NUL byte in path component",
                    )
                })?;
                let next_desc_path = cur_canon.join(&name);
                let is_final_file =
                    mode == ProtectedWalkMode::ExistingRegularFile && queue.is_empty();

                if is_final_file {
                    let fd = unsafe {
                        libc::openat(
                            cur_fd.as_raw_fd(),
                            cname.as_ptr(),
                            libc::O_RDONLY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                        )
                    };
                    if fd >= 0 {
                        let file = fs::File::from(unsafe { OwnedFd::from_raw_fd(fd) });
                        let mut st: libc::stat = unsafe { std::mem::zeroed() };
                        if unsafe { libc::fstat(file.as_raw_fd(), &mut st) } != 0 {
                            return Err(std::io::Error::last_os_error());
                        }
                        if (st.st_mode & libc::S_IFMT) != libc::S_IFREG {
                            return Err(std::io::Error::new(
                                std::io::ErrorKind::PermissionDenied,
                                format!("{} is not a regular file", next_desc_path.display()),
                            ));
                        }
                        check_protected_stat(&st, &next_desc_path.display().to_string(), false)?;
                        return Ok(ProtectedWalkResult::File {
                            file,
                            canon: next_desc_path,
                        });
                    }
                    let open_err = std::io::Error::last_os_error();
                    if open_err.raw_os_error() == Some(libc::ELOOP) {
                        let mut lst: libc::stat = unsafe { std::mem::zeroed() };
                        if unsafe {
                            libc::fstatat(
                                cur_fd.as_raw_fd(),
                                cname.as_ptr(),
                                &mut lst,
                                libc::AT_SYMLINK_NOFOLLOW,
                            )
                        } != 0
                        {
                            return Err(std::io::Error::last_os_error());
                        }
                        if (lst.st_mode & libc::S_IFMT) != libc::S_IFLNK {
                            return Err(open_err);
                        }
                        check_protected_symlink_owner(&lst, &next_desc_path.display().to_string())?;
                        symlink_depth += 1;
                        if symlink_depth > MAX_PROTECTED_SYMLINKS {
                            return Err(std::io::Error::from_raw_os_error(libc::ELOOP));
                        }
                        let target_os = readlinkat_os(cur_fd.as_raw_fd(), &cname)?;
                        let target_path = Path::new(&target_os);
                        let (target_abs, target_steps) = collect_path_steps(target_path)?;
                        if target_abs {
                            let (rfd, rcanon) = open_verified_root()?;
                            cur_fd = rfd;
                            cur_canon = rcanon;
                        }
                        for s in target_steps.into_iter().rev() {
                            queue.push_front(s);
                        }
                        continue;
                    }
                    return Err(open_err);
                }

                // Directory component (intermediate or final directory).
                let next_fd = unsafe {
                    libc::openat(
                        cur_fd.as_raw_fd(),
                        cname.as_ptr(),
                        libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
                    )
                };
                if next_fd >= 0 {
                    let next_fd = unsafe { OwnedFd::from_raw_fd(next_fd) };
                    let mut st: libc::stat = unsafe { std::mem::zeroed() };
                    if unsafe { libc::fstat(next_fd.as_raw_fd(), &mut st) } != 0 {
                        return Err(std::io::Error::last_os_error());
                    }
                    if (st.st_mode & libc::S_IFMT) != libc::S_IFDIR {
                        return Err(std::io::Error::new(
                            std::io::ErrorKind::PermissionDenied,
                            format!("{} is not a directory", next_desc_path.display()),
                        ));
                    }
                    check_protected_stat(&st, &next_desc_path.display().to_string(), true)?;
                    cur_fd = next_fd;
                    cur_canon = next_desc_path;
                    continue;
                }

                let open_err = std::io::Error::last_os_error();
                let raw = open_err.raw_os_error();
                if raw == Some(libc::ELOOP) || raw == Some(libc::ENOTDIR) {
                    let mut lst: libc::stat = unsafe { std::mem::zeroed() };
                    if unsafe {
                        libc::fstatat(
                            cur_fd.as_raw_fd(),
                            cname.as_ptr(),
                            &mut lst,
                            libc::AT_SYMLINK_NOFOLLOW,
                        )
                    } == 0
                        && (lst.st_mode & libc::S_IFMT) == libc::S_IFLNK
                    {
                        check_protected_symlink_owner(&lst, &next_desc_path.display().to_string())?;
                        symlink_depth += 1;
                        if symlink_depth > MAX_PROTECTED_SYMLINKS {
                            return Err(std::io::Error::from_raw_os_error(libc::ELOOP));
                        }
                        let target_os = readlinkat_os(cur_fd.as_raw_fd(), &cname)?;
                        let target_path = Path::new(&target_os);
                        let (target_abs, target_steps) = collect_path_steps(target_path)?;
                        if target_abs {
                            let (rfd, rcanon) = open_verified_root()?;
                            cur_fd = rfd;
                            cur_canon = rcanon;
                        }
                        for s in target_steps.into_iter().rev() {
                            queue.push_front(s);
                        }
                        continue;
                    }
                    return Err(open_err);
                }

                if raw == Some(libc::ENOENT) {
                    match mode {
                        ProtectedWalkMode::ExistingDir | ProtectedWalkMode::ExistingRegularFile => {
                            return Err(open_err);
                        }
                        ProtectedWalkMode::ExistingPrefixOnly => {
                            // Ensure remaining non-existent suffix contains no `..` escapes.
                            if queue.iter().any(|s| matches!(s, PathStep::ParentDir)) {
                                return Err(std::io::Error::new(
                                    std::io::ErrorKind::InvalidInput,
                                    format!(
                                        "Parent traversal '..' after missing component in {}",
                                        path.display()
                                    ),
                                ));
                            }
                            return Ok(ProtectedWalkResult::Prefix {
                                fd: cur_fd,
                                canon: cur_canon,
                                all_existed: false,
                            });
                        }
                        ProtectedWalkMode::CreateDir => {
                            let mk_rc = unsafe {
                                libc::mkdirat(cur_fd.as_raw_fd(), cname.as_ptr(), 0o700)
                            };
                            if mk_rc != 0 {
                                let mk_err = std::io::Error::last_os_error();
                                if mk_err.raw_os_error() != Some(libc::EEXIST) {
                                    return Err(mk_err);
                                }
                            }
                            let created_fd = unsafe {
                                libc::openat(
                                    cur_fd.as_raw_fd(),
                                    cname.as_ptr(),
                                    libc::O_RDONLY
                                        | libc::O_DIRECTORY
                                        | libc::O_NOFOLLOW
                                        | libc::O_CLOEXEC,
                                )
                            };
                            if created_fd < 0 {
                                return Err(std::io::Error::last_os_error());
                            }
                            let created_fd = unsafe { OwnedFd::from_raw_fd(created_fd) };
                            let mut st: libc::stat = unsafe { std::mem::zeroed() };
                            if unsafe { libc::fstat(created_fd.as_raw_fd(), &mut st) } != 0 {
                                return Err(std::io::Error::last_os_error());
                            }
                            if (st.st_mode & libc::S_IFMT) != libc::S_IFDIR {
                                return Err(std::io::Error::new(
                                    std::io::ErrorKind::PermissionDenied,
                                    format!("{} is not a directory", next_desc_path.display()),
                                ));
                            }
                            check_protected_stat(&st, &next_desc_path.display().to_string(), true)?;
                            cur_fd = created_fd;
                            cur_canon = next_desc_path;
                            continue;
                        }
                    }
                }

                return Err(open_err);
            }
        }
    }

    match mode {
        ProtectedWalkMode::ExistingDir | ProtectedWalkMode::CreateDir => {
            Ok(ProtectedWalkResult::Dir {
                fd: cur_fd,
                canon: cur_canon,
            })
        }
        ProtectedWalkMode::ExistingPrefixOnly => Ok(ProtectedWalkResult::Prefix {
            fd: cur_fd,
            canon: cur_canon,
            all_existed: true,
        }),
        ProtectedWalkMode::ExistingRegularFile => Err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            format!("{} resolves to a directory, not a regular file", cur_canon.display()),
        )),
    }
}

/// Enforce that `path` and every ancestor directory along BOTH the supplied lexical path AND any
/// resolved symlink target chain up to `/` are real directories owned by `root` or current `euid`,
/// and not world-writable or shared-group-writable unless the sticky bit (`0o1000`) is set
/// (Audit H2/H3). Returns `(pinned_dir_fd, verified_canonical_path)`.
#[allow(dead_code)]
pub fn verify_protected_dir_chain(path: &Path) -> std::io::Result<(OwnedFd, PathBuf)> {
    match walk_protected_path(path, ProtectedWalkMode::ExistingDir)? {
        ProtectedWalkResult::Dir { fd, canon } => Ok((fd, canon)),
        _ => unreachable!(),
    }
}

/// Verify all existing ancestors of `path` (lexical and symlink targets) and create any missing
/// tail directory components directly via `mkdirat(..., 0o700)` inside the verified parent FD.
/// Returns `(pinned_dir_fd, verified_canonical_path)`.
pub fn ensure_protected_dir_chain(path: &Path) -> std::io::Result<(OwnedFd, PathBuf)> {
    match walk_protected_path(path, ProtectedWalkMode::CreateDir)? {
        ProtectedWalkResult::Dir { fd, canon } => Ok((fd, canon)),
        _ => unreachable!(),
    }
}

/// Verify the deepest existing prefix of `path` (along both lexical and symlink target chains)
/// without creating any directories. Returns `(pinned_dir_fd, verified_canonical_prefix, all_existed)`.
pub fn verify_protected_existing_prefix(path: &Path) -> std::io::Result<(OwnedFd, PathBuf, bool)> {
    match walk_protected_path(path, ProtectedWalkMode::ExistingPrefixOnly)? {
        ProtectedWalkResult::Prefix {
            fd,
            canon,
            all_existed,
        } => Ok((fd, canon, all_existed)),
        _ => unreachable!(),
    }
}

/// Verify that a regular file (e.g. a pinned external tool binary) AND every ancestor along BOTH
/// the supplied lexical path AND any resolved symlink target chain are protected, returning
/// `(opened_file_fd, verified_canonical_path)` obtained via `openat(..., O_NOFOLLOW)` (Audit H2/H3).
pub fn verify_protected_file_and_parents(path: &Path) -> std::io::Result<(fs::File, PathBuf)> {
    match walk_protected_path(path, ProtectedWalkMode::ExistingRegularFile)? {
        ProtectedWalkResult::File { file, canon } => Ok((file, canon)),
        _ => unreachable!(),
    }
}

/// Fallback atomic fresh-file publisher when `O_TMPFILE` is unavailable:
/// stages the complete synced payload in a private `0o700` staging directory inside the pinned
/// verified `parent_fd`, atomically links it into `parent_fd` as `c_fname` via `linkat(..., 0)`
/// (refusing overwrite with `EEXIST`), and always unlinks the staging file and removes the
/// staging directory so partial/incomplete JSON is never exposed at the destination path.
pub(crate) fn atomic_write_fresh_fallback(
    parent_fd: &OwnedFd,
    c_fname: &CString,
    bytes: &[u8],
) -> std::io::Result<()> {
    let pid = std::process::id();
    let mut stage_dir_c: Option<CString> = None;
    for _ in 0..16 {
        let name = format!(".fresh-stage-{pid}-{:016x}", rand::random::<u64>());
        let cname = CString::new(name).unwrap();
        let rc = unsafe { libc::mkdirat(parent_fd.as_raw_fd(), cname.as_ptr(), 0o700) };
        if rc == 0 {
            stage_dir_c = Some(cname);
            break;
        }
        let err = std::io::Error::last_os_error();
        if err.raw_os_error() != Some(libc::EEXIST) {
            return Err(err);
        }
    }
    let stage_dir_c = stage_dir_c.ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::AlreadyExists,
            "Failed creating unique private staging directory",
        )
    })?;

    struct StageDirGuard<'a> {
        parent_fd: RawFd,
        stage_dir_c: &'a CString,
        stage_dir_fd: Option<OwnedFd>,
        payload_c: CString,
        payload_created: bool,
    }
    impl Drop for StageDirGuard<'_> {
        fn drop(&mut self) {
            if let Some(sfd) = self.stage_dir_fd.take() {
                if self.payload_created {
                    unsafe {
                        libc::unlinkat(sfd.as_raw_fd(), self.payload_c.as_ptr(), 0);
                    }
                }
                drop(sfd);
            }
            unsafe {
                libc::unlinkat(
                    self.parent_fd,
                    self.stage_dir_c.as_ptr(),
                    libc::AT_REMOVEDIR,
                );
            }
        }
    }

    let payload_c = CString::new("payload.tmp").unwrap();
    let mut guard = StageDirGuard {
        parent_fd: parent_fd.as_raw_fd(),
        stage_dir_c: &stage_dir_c,
        stage_dir_fd: None,
        payload_c: payload_c.clone(),
        payload_created: false,
    };

    let sfd = unsafe {
        libc::openat(
            parent_fd.as_raw_fd(),
            stage_dir_c.as_ptr(),
            libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
        )
    };
    if sfd < 0 {
        return Err(std::io::Error::last_os_error());
    }
    let sfd = unsafe { OwnedFd::from_raw_fd(sfd) };
    let stage_raw = sfd.as_raw_fd();
    guard.stage_dir_fd = Some(sfd);

    let tmp_fd = unsafe {
        libc::openat(
            stage_raw,
            payload_c.as_ptr(),
            libc::O_WRONLY | libc::O_CREAT | libc::O_EXCL | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            0o600 as libc::c_uint,
        )
    };
    if tmp_fd < 0 {
        return Err(std::io::Error::last_os_error());
    }
    guard.payload_created = true;
    let mut f = fs::File::from(unsafe { OwnedFd::from_raw_fd(tmp_fd) });
    f.write_all(bytes)?;
    f.sync_all()?;
    drop(f);

    let link_rc = unsafe {
        libc::linkat(
            stage_raw,
            payload_c.as_ptr(),
            parent_fd.as_raw_fd(),
            c_fname.as_ptr(),
            0,
        )
    };
    if link_rc != 0 {
        return Err(std::io::Error::last_os_error());
    }
    drop(guard);
    let _ = unsafe { libc::fsync(parent_fd.as_raw_fd()) };
    Ok(())
}

/// Atomically write JSON to a fresh, non-existent path inside a verified protected parent
/// directory while retaining descriptor identity through publication (Audit H2/H3):
/// - Verifies every ancestor along both the supplied lexical alias path and any symlink target
///   chain (`ensure_protected_dir_chain`), returning the verified canonical output path.
/// - On Linux, creates an unnamed `O_TMPFILE` inode inside the pinned `parent_fd`, writes and
///   `sync_all()`s it, then atomically materializes it via `linkat("/proc/self/fd/<fd>", parent_fd,
///   fname, AT_SYMLINK_FOLLOW)` (refusing overwrite with `EEXIST`).
/// - Falls back to staging inside a private `0o700` temp directory inside `parent_fd` and
///   publishing via `linkat(..., 0)` + unlink so partial/incomplete JSON is never exposed.
pub fn atomic_write_fresh_json<T: Serialize>(
    path: &Path,
    data: &T,
    compact: bool,
) -> std::io::Result<PathBuf> {
    let fname = path.file_name().ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("Output path {} has no file name", path.display()),
        )
    })?;
    if fname == "." || fname == ".." {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            format!("Invalid output file name in {}", path.display()),
        ));
    }
    let c_fname = CString::new(fname.as_bytes()).map_err(|_| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "NUL byte in output file name",
        )
    })?;
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let (parent_fd, parent_canon) = ensure_protected_dir_chain(parent)?;
    let canonical_out = parent_canon.join(fname);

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
                canonical_out.display()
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
            return Ok(canonical_out);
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

    atomic_write_fresh_fallback(&parent_fd, &c_fname, &bytes)?;
    Ok(canonical_out)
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
