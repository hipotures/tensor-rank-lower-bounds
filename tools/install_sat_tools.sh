#!/usr/bin/env bash
set -euo pipefail

# Reproducible user-space build of SAT solvers and LRAT proof checker into work/bin/.
# Requires no root privileges (uses git, gcc/g++, make).

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BIN_DIR="$REPO_ROOT/work/bin"
SRC_DIR="$REPO_ROOT/work/sat_src"
NPROC="$(nproc 2>/dev/null || echo 16)"

mkdir -p "$BIN_DIR" "$SRC_DIR"

echo "=== Building SAT/LRAT toolchain with -j${NPROC} ==="

# 1. CaDiCaL (latest release/master)
if [ ! -d "$SRC_DIR/cadical" ]; then
  git clone --depth 1 https://github.com/arminbiere/cadical.git "$SRC_DIR/cadical"
fi
echo "--- Building CaDiCaL ---"
(
  cd "$SRC_DIR/cadical"
  ./configure
  make -j"$NPROC"
  cp build/cadical "$BIN_DIR/cadical"
)
echo "CaDiCaL version: $("$BIN_DIR/cadical" --version)"

# 2. drat-trim and lrat-check
if [ ! -d "$SRC_DIR/drat-trim" ]; then
  git clone --depth 1 https://github.com/marijnheule/drat-trim.git "$SRC_DIR/drat-trim"
fi
echo "--- Building drat-trim and lrat-check ---"
(
  cd "$SRC_DIR/drat-trim"
  # GCC 15 enforces strict C99 which hides POSIX getc_unlocked unless gnu99 is used.
  gcc drat-trim.c -std=gnu99 -O2 -o drat-trim
  gcc lrat-check.c -std=gnu99 -DLONGTYPE -O2 -o lrat-check
  cp drat-trim "$BIN_DIR/drat-trim"
  cp lrat-check "$BIN_DIR/lrat-check"
)
echo "Installed: $BIN_DIR/drat-trim and $BIN_DIR/lrat-check"

# 3. Kissat (bonus rapid explorer)
if [ ! -d "$SRC_DIR/kissat" ]; then
  git clone --depth 1 https://github.com/arminbiere/kissat.git "$SRC_DIR/kissat"
fi
echo "--- Building Kissat ---"
(
  cd "$SRC_DIR/kissat"
  ./configure
  make -j"$NPROC"
  cp build/kissat "$BIN_DIR/kissat"
)
echo "Kissat version: $("$BIN_DIR/kissat" --version)"

# 4. march_cu lookahead cuber (from marijnheule/CnC)
if [ ! -d "$SRC_DIR/CnC" ]; then
  GIT_TERMINAL_PROMPT=0 git clone --depth 1 https://github.com/marijnheule/CnC.git "$SRC_DIR/CnC"
fi
echo "--- Building march_cu ---"
(
  cd "$SRC_DIR/CnC/march_cu"
  make clean >/dev/null 2>&1 || true
  make CC="gcc -std=gnu89 -fcommon -Wno-implicit-function-declaration -Wno-implicit-int" -j"$NPROC"
  cp march_cu "$BIN_DIR/march_cu"
)
echo "Installed: $BIN_DIR/march_cu"

# 5. Smoke test: tiny UNSAT CNF (pigeonhole PHP(2,1) / contradiction x & ~x)
echo "--- Running CaDiCaL + lrat-check smoke test ---"
TMP_DIR="$REPO_ROOT/work/tmp/sat_smoke"
mkdir -p "$TMP_DIR"
cat > "$TMP_DIR/tiny_unsat.cnf" << 'EOF'
p cnf 2 4
1 2 0
1 -2 0
-1 2 0
-1 -2 0
EOF

set +e
"$BIN_DIR/cadical" --lrat --binary=false -q "$TMP_DIR/tiny_unsat.cnf" "$TMP_DIR/tiny_unsat.lrat"
RC=$?
set -e
if [ "$RC" -ne 20 ]; then
  echo "ERROR: Expected CaDiCaL exit code 20 (UNSAT), got $RC" >&2
  exit 1
fi

CHECK_OUT=$("$BIN_DIR/lrat-check" "$TMP_DIR/tiny_unsat.cnf" "$TMP_DIR/tiny_unsat.lrat")
echo "$CHECK_OUT"
if ! echo "$CHECK_OUT" | grep -q "VERIFIED"; then
  echo "ERROR: lrat-check did not output VERIFIED" >&2
  exit 1
fi

# Verify Kissat as well
set +e
"$BIN_DIR/kissat" -q "$TMP_DIR/tiny_unsat.cnf"
KRC=$?
set -e
if [ "$KRC" -ne 20 ]; then
  echo "ERROR: Expected Kissat exit code 20 (UNSAT), got $KRC" >&2
  exit 1
fi

echo "=== SAT/LRAT toolchain built and VERIFIED successfully ==="
