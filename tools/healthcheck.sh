#!/usr/bin/env bash
set -euo pipefail

# Lightweight silent-when-healthy system check.
# Prints "HEALTH: OK" when all thresholds pass; prints diagnostics and exits 1 otherwise.

DISK_WARN=80
INODE_WARN=70
RAM_MIN_GB=16

ISSUES=()

# 1. Disk usage on /, /home, and $HOME (deduplicated by mount target)
declare -A SEEN_MOUNTS=()
for path in / /home "$HOME"; do
  if [ -d "$path" ]; then
    mount_target=$(df -P "$path" | awk 'NR==2 {print $6}')
    if [ -n "${SEEN_MOUNTS[$mount_target]:-}" ]; then
      continue
    fi
    SEEN_MOUNTS[$mount_target]=1

    disk_pct=$(df -P "$path" | awk 'NR==2 {gsub(/%/, "", $5); print $5}')
    if [ "$disk_pct" -gt "$DISK_WARN" ]; then
      ISSUES+=("DISK: $mount_target is ${disk_pct}% full (threshold > ${DISK_WARN}%)")
    fi

    inode_pct=$(df -Pi "$path" | awk 'NR==2 {gsub(/%/, "", $5); print $5}')
    if [ "$inode_pct" != "-" ] && [ "$inode_pct" -gt "$INODE_WARN" ]; then
      ISSUES+=("INODES: $mount_target is ${inode_pct}% used (threshold > ${INODE_WARN}%)")
    fi
  fi
done

# 2. Available RAM (in GiB)
avail_gb=$(free -g | awk '/^Mem:/ {print $7}')
if [ -n "$avail_gb" ] && [ "$avail_gb" -lt "$RAM_MIN_GB" ]; then
  ISSUES+=("RAM: only ${avail_gb} GB available (threshold < ${RAM_MIN_GB} GB)")
fi

# 3. Zombie or orphaned compute processes (julia / python3 owned by current user)
me=$(whoami)
bad_procs=$(ps -u "$me" -o pid=,ppid=,stat=,comm=,args= 2>/dev/null | awk '
  ($4 == "julia" || $4 ~ /^python3/) {
    if ($0 ~ /\/etc\/rc\.local/) next
    is_zombie = ($3 ~ /Z/)
    is_orphan = ($2 == 1)
    if (is_zombie || is_orphan) {
      print $0
    }
  }
' || true)

if [ -n "$bad_procs" ]; then
  ISSUES+=("PROCESSES: zombie/orphan julia or python3 processes detected:
$bad_procs")
fi

if [ "${#ISSUES[@]}" -eq 0 ]; then
  echo "HEALTH: OK"
  exit 0
else
  echo "HEALTH: WARN (${#ISSUES[@]} issue(s))"
  for issue in "${ISSUES[@]}"; do
    echo "  - $issue"
  done
  echo "--- Summary ---"
  df -h / "$HOME"
  df -i / "$HOME"
  free -g
  exit 1
fi
