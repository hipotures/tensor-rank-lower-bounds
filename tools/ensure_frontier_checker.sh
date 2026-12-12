#!/usr/bin/env bash
# Install a separate checker only if the existing one fails the controls.
# The historical binary and all proof files stay intact.
set -euo pipefail
cd "$(dirname "$0")/.."
dest=work/bin/lrat-check-frontier
tmp=$(mktemp -d work/check-lrat-XXXXXXXX)
printf 'p cnf 1 1\n1 0\n' > "$tmp/sat.cnf"
printf 'p cnf 1 2\n1 0\n-1 0\n' > "$tmp/unsat.cnf"
printf '2 0 1 0\n' > "$tmp/bad.lrat"
printf '3 0 1 2 0\n' > "$tmp/good.lrat"
check_controls() {
  local checker=$1 rc=0
  "$checker" "$tmp/unsat.cnf" "$tmp/good.lrat" > "$tmp/valid" || return 1
  grep -Ex '[cs] VERIFIED' "$tmp/valid" >/dev/null || return 1
  "$checker" "$tmp/sat.cnf" "$tmp/bad.lrat" > "$tmp/invalid" || rc=$?
  [[ $rc == 1 ]] && grep -Ex '[cs] NOT VERIFIED' "$tmp/invalid" >/dev/null
}
checker=$dest
if [[ ! -e $dest ]]; then checker=work/bin/lrat-check; fi
if check_controls "$checker"; then
  sha256sum "$checker"
  exit 0
fi
echo 'Building a frontier checker with mandatory empty-clause conflict detection.'
rev=2e3b2dc0ecf938addbd779d42877b6ed69d9a985
digest=bf07c2ac96b9035da1ebcc578cb95e956a2b795629d613154cdb307f8a8f4a95
src=work/sat_src/drat-trim/lrat-check.c
if [[ -f $src && $(sha256sum "$src" | cut -d' ' -f1) == "$digest" ]]; then
  cp "$src" "$tmp/lrat-check.c"
else
  git init -q "$tmp/upstream"
  git -C "$tmp/upstream" fetch -q --depth 1 https://github.com/marijnheule/drat-trim.git "$rev"
  git -C "$tmp/upstream" show FETCH_HEAD:lrat-check.c > "$tmp/lrat-check.c"
fi
printf '%s  %s\n' "$digest" "$tmp/lrat-check.c" | sha256sum -c -
# Without a pivot the RAT path can vacuously succeed on a satisfiable CNF.
# For the empty clause require a propagation conflict before entering RAT.
sed -i '/if (res == CONFLICT) { return SUCCESS; }/a\  if (size == 0) return FAILED;' "$tmp/lrat-check.c"
gcc -std=gnu99 -DLONGTYPE -O2 "$tmp/lrat-check.c" -o "$tmp/lrat-check"
check_controls "$tmp/lrat-check"
mv -T "$tmp/lrat-check" "$dest"
sha256sum "$dest"
