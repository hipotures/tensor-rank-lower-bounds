#!/bin/sh
# Deterministic Bare-Metal vs. Virtualization Overhead Benchmark Entrypoint
# Usage: ./scripts/run_virt_bench.sh [--smoke]
set -eu

SCRIPT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
REPO_ROOT=$(CDPATH= cd -- "$SCRIPT_DIR/.." && pwd)
HOST=$(hostname -s 2>/dev/null || hostname)
HOST=$(printf '%s' "$HOST" | tr -cd 'A-Za-z0-9._-')
if [ -z "$HOST" ]; then
    HOST="unknown-host"
fi

SMOKE=0
for arg in "$@"; do
    if [ "$arg" = "--smoke" ]; then
        SMOKE=1
    fi
done

cleanup() {
    rm -rf "$REPO_ROOT/work/virt-bench-tmp"
}
trap cleanup EXIT INT TERM

echo "=== [virt-bench] Host: $HOST | Repo: $REPO_ROOT ==="

# 1. Verify or build patched lrat-check-frontier
if [ ! -x "$REPO_ROOT/work/bin/lrat-check-frontier" ]; then
    echo "=== [virt-bench] Installing lrat-check-frontier ==="
    bash "$REPO_ROOT/tools/ensure_frontier_checker.sh"
fi

# 2. Build release binaries with identical native CPU flags on both hosts
echo "=== [virt-bench] Building release binaries (RUSTFLAGS='-C target-cpu=native') ==="
RUSTFLAGS="-C target-cpu=native" cargo build \
    --manifest-path "$REPO_ROOT/crates/frontier-orch/Cargo.toml" \
    --release --locked --bins

# 3. Execute deterministic 4-stage benchmark
"$REPO_ROOT/crates/frontier-orch/target/release/virt-bench" \
    --repo-root "$REPO_ROOT" \
    --hostname "$HOST" \
    "$@"

# 4. Print full Markdown report
if [ "$SMOKE" -eq 1 ]; then
    OUT_MD="$REPO_ROOT/work/virt-bench-tmp/smoke-out/results-$HOST.md"
else
    OUT_MD="$REPO_ROOT/benchmarks/virt-overhead/results-$HOST.md"
    rm -rf "$REPO_ROOT/work/virt-bench-tmp"
fi

echo ""
cat "$OUT_MD"
