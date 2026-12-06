#!/usr/bin/env bash
set -euo pipefail

# Reusable cleanup and archival script for work/ scratch directories.
# Never modifies runs/, code/, tools/, or env_*.
#
# Usage:
#   tools/cleanup_scratch.sh [--dry-run] [--prune-days N] [--archive SUBDIR] [--clean-pycache]

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WORK_DIR="$REPO_ROOT/work"
ARCHIVE_DIR="$WORK_DIR/archives"

DRY_RUN=0
PRUNE_DAYS=""
ARCHIVE_TARGET=""
CLEAN_PYCACHE=0

while [[ $# -gt 0 ]]; do
  case "$1" in
    --dry-run)
      DRY_RUN=1
      shift
      ;;
    --prune-days)
      PRUNE_DAYS="$2"
      shift 2
      ;;
    --archive)
      ARCHIVE_TARGET="$2"
      shift 2
      ;;
    --clean-pycache)
      CLEAN_PYCACHE=1
      shift
      ;;
    -h|--help)
      sed -n '3,9p' "$0"
      exit 0
      ;;
    *)
      echo "Unknown argument: $1" >&2
      exit 1
      ;;
  esac
done

run_cmd() {
  if [ "$DRY_RUN" -eq 1 ]; then
    echo "[DRY-RUN] $*"
  else
    "$@"
  fi
}

if [ -n "$ARCHIVE_TARGET" ]; then
  src="$WORK_DIR/$ARCHIVE_TARGET"
  if [ ! -e "$src" ]; then
    echo "ERROR: $src does not exist" >&2
    exit 1
  fi
  ts=$(date -u +%Y%m%dT%H%M%SZ)
  safe_name=$(echo "$ARCHIVE_TARGET" | tr '/' '_')
  out="$ARCHIVE_DIR/${safe_name}_${ts}.tar.gz"
  run_cmd mkdir -p "$ARCHIVE_DIR"
  run_cmd tar -czf "$out" -C "$WORK_DIR" "$ARCHIVE_TARGET"
  run_cmd rm -rf "$src"
  echo "Archived $src -> $out"
fi

if [ -n "$PRUNE_DAYS" ]; then
  for sub in tmp scratch logs; do
    target="$WORK_DIR/$sub"
    if [ -d "$target" ]; then
      if [ "$DRY_RUN" -eq 1 ]; then
        echo "[DRY-RUN] Would prune files older than ${PRUNE_DAYS}d in $target:"
        find "$target" -type f -mtime +"$PRUNE_DAYS" -print
      else
        find "$target" -type f -mtime +"$PRUNE_DAYS" -delete
        find "$target" -type d -empty -delete
      fi
    fi
  done
  echo "Pruned scratch files older than ${PRUNE_DAYS} day(s) under work/{tmp,scratch,logs}"
fi

if [ "$CLEAN_PYCACHE" -eq 1 ]; then
  if [ "$DRY_RUN" -eq 1 ]; then
    echo "[DRY-RUN] Would remove __pycache__ directories:"
    find "$REPO_ROOT" -name "__pycache__" -type d -print
  else
    find "$REPO_ROOT" -name "__pycache__" -type d -exec rm -rf {} +
    echo "Cleaned __pycache__ directories."
  fi
fi

if [ -z "$ARCHIVE_TARGET" ] && [ -z "$PRUNE_DAYS" ] && [ "$CLEAN_PYCACHE" -eq 0 ]; then
  if [ -d "$WORK_DIR" ]; then
    du -sh "$WORK_DIR"/* 2>/dev/null || echo "work/ is empty"
  else
    echo "work/ does not exist yet (clean)."
  fi
fi
