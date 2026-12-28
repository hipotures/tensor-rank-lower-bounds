//! Account for the user's quota as well as filesystem space. One scheduler
//! owns all reservations, from dispatch through the last verification step.
use std::collections::HashMap;
use std::fs;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

const GIB: u64 = 1 << 30;
const TMP_FLOOR: u64 = 4 * GIB;
pub const SPILL_PREFIX: &str = ".frontier-raw-";

fn quota_remaining(hard: u64, soft: u64, used_bytes: u64) -> u64 {
    // Q_GETQUOTA reports block limits in KiB but current usage in bytes.
    [hard, soft]
        .into_iter()
        .filter(|&n| n != 0)
        .min()
        .map_or(u64::MAX, |n| {
            n.saturating_mul(1024).saturating_sub(used_bytes)
        })
}

#[cfg(target_os = "linux")]
fn user_space(dir: &fs::File) -> Option<u64> {
    use std::os::fd::AsRawFd;
    // SAFETY: Q_GETQUOTA only writes to the supplied dqblk. The directory
    // descriptor is live for this call and selects the mount, including tmpfs.
    let mut q: libc::dqblk = unsafe { std::mem::zeroed() };
    let rc = unsafe {
        libc::syscall(
            libc::SYS_quotactl_fd,
            dir.as_raw_fd(),
            libc::QCMD(libc::Q_GETQUOTA, 0),
            libc::geteuid(),
            &mut q,
        )
    };
    let required = libc::QIF_BLIMITS | libc::QIF_SPACE;
    (rc == 0 && q.dqb_valid & required == required)
        .then(|| quota_remaining(q.dqb_bhardlimit, q.dqb_bsoftlimit, q.dqb_curspace))
}

fn available(path: &Path) -> u64 {
    use std::os::fd::AsRawFd;
    let Ok(dir) = fs::File::open(path) else {
        return 0;
    };
    // SAFETY: valid directory descriptor and writable statvfs buffer.
    let mut st: libc::statvfs = unsafe { std::mem::zeroed() };
    if unsafe { libc::fstatvfs(dir.as_raw_fd(), &mut st) } != 0 {
        return 0;
    }
    let bytes = (st.f_bavail as u64).saturating_mul(st.f_frsize as u64);
    #[cfg(target_os = "linux")]
    if let Some(left) = user_space(&dir) {
        return bytes.min(left);
    }
    bytes
}

pub fn free_gb(path: &Path) -> f64 {
    (available(path) as f64 / GIB as f64 * 1000.0).round() / 1000.0
}

struct Pool {
    dir: PathBuf,
    floor: u64,
    jobs: HashMap<u64, (PathBuf, u64)>,
}

impl Pool {
    fn fits(&self, cap: u64, converters: usize, requested: u64) -> bool {
        // Count only the remaining possible growth. Existing proof blocks
        // have already been deducted by statvfs and the quota subsystem.
        let written = self
            .jobs
            .values()
            .flat_map(|(stem, _)| ["drat", "lrat"].map(|ext| stem.with_extension(ext)))
            .filter_map(|file| file.metadata().ok())
            .map(|m| m.blocks().saturating_mul(512))
            .sum::<u64>();
        let free = available(&self.dir);
        let jobs = self.jobs.len() + 1;
        // A DRAT input can coexist with an LRAT output in each verify
        // worker and each inline exploration. A cap of zero is unlimited.
        // An exceptional attempt may coexist with its converted proof.
        // Keep its extra reservation until the terminal completion event.
        let extra = self
            .jobs
            .values()
            .map(|(_, limit)| limit.saturating_sub(cap))
            .fold(requested.saturating_sub(cap), u64::saturating_add);
        let peak = cap
            .saturating_mul((jobs + jobs.min(converters)) as u64)
            .saturating_add(extra.saturating_mul(2));
        free >= self.floor && free - self.floor >= peak.saturating_sub(written)
    }
}

pub struct ProofStorage {
    primary: Pool,
    spill: Option<Pool>,
    cap: u64,
    converters: usize,
}

impl ProofStorage {
    pub fn new(
        tmp: &Path,
        archive: &Path,
        disk_floor_gb: f64,
        cap_gb: f64,
        converters: usize,
    ) -> std::io::Result<Self> {
        let disk_floor = (disk_floor_gb * GIB as f64) as u64;
        let shared = tmp.metadata()?.dev() == archive.metadata()?.dev();
        let primary = Pool {
            dir: tmp.to_owned(),
            floor: if shared {
                TMP_FLOOR.max(disk_floor)
            } else {
                TMP_FLOOR
            },
            jobs: HashMap::new(),
        };
        let spill = if shared {
            None
        } else {
            let dir = archive.join(format!(
                "{}{}-{:016x}",
                SPILL_PREFIX,
                std::process::id(),
                rand::random::<u64>()
            ));
            fs::create_dir(&dir)?;
            Some(Pool {
                dir,
                floor: disk_floor,
                jobs: HashMap::new(),
            })
        };
        Ok(Self {
            primary,
            spill,
            cap: (cap_gb * GIB as f64) as u64,
            converters,
        })
    }

    pub fn destination(&self) -> Option<PathBuf> {
        std::iter::once(&self.primary)
            .chain(self.spill.iter())
            .find(|pool| pool.fits(self.cap, self.converters, self.cap))
            .map(|pool| pool.dir.clone())
    }

    pub fn can_boost(&self, dir: &Path, requested: u64) -> bool {
        std::iter::once(&self.primary)
            .chain(self.spill.iter())
            .any(|pool| pool.dir == dir && pool.fits(self.cap, self.converters, requested))
    }

    pub fn reserve(&mut self, id: u64, stem: PathBuf, limit: u64) {
        let pool = if stem.parent() == Some(&self.primary.dir) {
            &mut self.primary
        } else {
            self.spill.as_mut().expect("spill destination was selected")
        };
        pool.jobs.insert(id, (stem, limit));
    }

    pub fn release(&mut self, id: u64) {
        self.primary.jobs.remove(&id);
        if let Some(pool) = &mut self.spill {
            pool.jobs.remove(&id);
        }
    }

    pub fn spilled(&self) -> usize {
        self.spill.as_ref().map_or(0, |pool| pool.jobs.len())
    }
}

impl Drop for ProofStorage {
    fn drop(&mut self) {
        if let Some(pool) = &self.spill {
            // Only remove our own empty directory. Workers unlink their files.
            if let Err(e) = fs::remove_dir(&pool.dir) {
                errln!("[SCRATCH] {}: {}", pool.dir.display(), e);
            }
        }
    }
}

/// A private, newly created scratch directory. A stale PID cannot select
/// another run's files, and no existing directory is ever adopted.
pub struct Scratch(pub PathBuf);
impl Scratch {
    pub fn new(parent: &Path) -> std::io::Result<Self> {
        use std::os::unix::fs::DirBuilderExt;
        let dir = parent.join(format!(
            "{}{}-{:016x}",
            SPILL_PREFIX,
            std::process::id(),
            rand::random::<u64>()
        ));
        fs::DirBuilder::new().mode(0o700).create(&dir)?;
        Ok(Self(dir))
    }

    /// Create a private `0o700` scratch directory directly inside an already-verified parent
    /// directory descriptor (`mkdirat`) and retain its verified canonical path (Audit H2/H3).
    pub fn new_in_verified_dir(
        parent_fd: &std::os::fd::OwnedFd,
        parent_canon: &Path,
    ) -> std::io::Result<Self> {
        use std::ffi::CString;
        use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

        let name = format!(
            "{}{}-{:016x}",
            SPILL_PREFIX,
            std::process::id(),
            rand::random::<u64>()
        );
        let cname = CString::new(name.as_str()).map_err(|_| {
            std::io::Error::new(
                std::io::ErrorKind::InvalidInput,
                "NUL byte in scratch directory name",
            )
        })?;
        let rc = unsafe { libc::mkdirat(parent_fd.as_raw_fd(), cname.as_ptr(), 0o700) };
        if rc != 0 {
            return Err(std::io::Error::last_os_error());
        }
        let fd = unsafe {
            libc::openat(
                parent_fd.as_raw_fd(),
                cname.as_ptr(),
                libc::O_RDONLY | libc::O_DIRECTORY | libc::O_NOFOLLOW | libc::O_CLOEXEC,
            )
        };
        if fd < 0 {
            let err = std::io::Error::last_os_error();
            unsafe {
                libc::unlinkat(parent_fd.as_raw_fd(), cname.as_ptr(), libc::AT_REMOVEDIR);
            }
            return Err(err);
        }
        let dir_fd = unsafe { OwnedFd::from_raw_fd(fd) };
        let mut st: libc::stat = unsafe { std::mem::zeroed() };
        if unsafe { libc::fstat(dir_fd.as_raw_fd(), &mut st) } != 0 {
            let err = std::io::Error::last_os_error();
            drop(dir_fd);
            unsafe {
                libc::unlinkat(parent_fd.as_raw_fd(), cname.as_ptr(), libc::AT_REMOVEDIR);
            }
            return Err(err);
        }
        let euid = unsafe { libc::geteuid() };
        if (st.st_mode & libc::S_IFMT) != libc::S_IFDIR || st.st_uid != euid {
            drop(dir_fd);
            unsafe {
                libc::unlinkat(parent_fd.as_raw_fd(), cname.as_ptr(), libc::AT_REMOVEDIR);
            }
            return Err(std::io::Error::new(
                std::io::ErrorKind::PermissionDenied,
                "Created scratch directory failed ownership/type verification",
            ));
        }
        drop(dir_fd);
        Ok(Self(parent_canon.join(name)))
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        if let Err(e) = fs::remove_dir_all(&self.0) {
            errln!("[SCRATCH] {}: {}", self.0.display(), e);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn quota_limits_and_reservations() {
        assert_eq!(quota_remaining(0, 0, 1), u64::MAX);
        assert_eq!(quota_remaining(2, 1, 200), 824);
        assert_eq!(quota_remaining(2, 0, 2049), 0);
        let tmp = Scratch::new(&std::env::temp_dir()).unwrap();
        let mut storage = ProofStorage::new(&tmp.0, &tmp.0, 0.0, 0.01, 1).unwrap();
        assert!(storage.spill.is_none());
        assert_eq!(storage.primary.floor, TMP_FLOOR);
        assert!(!storage.can_boost(&tmp.0, u64::MAX));
        storage.reserve(1, tmp.0.join("example"), u64::MAX);
        assert!(storage.destination().is_none());
        assert_eq!(storage.primary.jobs.len(), 1);
        storage.release(1);
        assert!(storage.primary.jobs.is_empty());
        storage.primary.floor = u64::MAX;
        assert!(storage.destination().is_none());
    }
}
