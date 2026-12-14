#!/usr/bin/env bash
# Run from the checkout on the machine that owns the stopped campaign.
# The default verifies and prints the command. Only --start launches a worker.
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in
  022)
    run=runs/2026-12-10-run022-f2-frontier
    targets=ss3_f2_r11,kg3_f2_r13,kt4_d1_f2_r12
    verify=12
    hard_timeout=460
    drat_trim_timeout=600
    encoding=(--contraction-tight symbolic --fresh-controller)
    ;;
  023)
    run=runs/2026-12-10-run023-kg3-kt4
    targets=kg3_f2_r13_m1,kt4_d1_f2_r12_m1
    # Six verification slots share the same 16 CPU tokens with the solvers.
    verify=6
    # Give hard KG3 leaves enough budget to beat 50% closure under binary splits
    # without halving timeouts to 230s.
    hard_timeout=720
    drat_trim_timeout=900
    encoding=(--kg3-tight --adaptive-binary-recube --no-timeout-shortening)
    ;;
  *) echo 'Usage: bash tools/resume_frontier.sh 022|023 [--start]' >&2; exit 2 ;;
esac
[[ $# == 1 || ( $# == 2 && $2 == --start ) ]] || exit 2
cap=${ARCHIVE_GIB:-0}
policy=--archive-coverage-only
if [[ ${KEEP_ALL_LRAT:-0} == 1 ]]; then policy=--retain-all-lrat; fi
archive="work/run${1}_lrat"
witness="work/run${1}_witnesses"
bin=crates/frontier-orch/target/release/frontier-orch
for f in "$run/state.json" "$run/status.json" "$run/target_specs_cache" \
         "$run/verified_${targets%%,*}.jsonl" "$run/recube_trees_${targets%%,*}.jsonl" "$archive"; do
  [[ -e "$f" ]] || { echo "Missing campaign data $f" >&2; exit 1; }
done
# Check ownership before sizing scratch: the live run consumes that space.
exec 9<"$run"
if ! flock -n 9; then
  echo "Campaign $1 is locked. No second instance started." >&2
  lslocks --noheadings --notruncate --output PID,COMMAND,PATH |
    awk -v dir="$PWD/$run" '$3 == dir {print "Lock owner: " $2 " (PID " $1 ")"}' >&2 || true
  echo "Follow progress: tail -f $run/orchestrator.log" >&2
  exit 1
fi
scratch="/tmp/run${1}_scratch"
# The quota on /tmp cannot hold 22 jobs plus concurrent DRAT conversions.
# Prefer the larger volume only when it adds independent proof capacity.
if [[ $1 == 023 && -w /var/tmp && $(stat -c %d /var/tmp) != $(stat -c %d "$archive") ]] &&
   (( $(df -B1 --output=avail /var/tmp | tail -1) >= 80 * 1024**3 )); then
  scratch="/var/tmp/run023_scratch-$UID"
  mkdir -m 700 -p "$scratch"
  [[ ! -L $scratch && -O $scratch && $(stat -c %a "$scratch") == 700 ]] || exit 1
elif [[ $1 == 023 ]]; then
  echo 'Large scratch volume unavailable. Using the original /tmp profile.' >&2
  verify=3
fi
for f in "$bin" work/bin/{cadical,kissat,drat-trim,lrat-check,march_cu}; do
  [[ -x "$f" ]] || { echo "Missing executable $f" >&2; exit 1; }
done
command -v zstd >/dev/null
if ! "$bin" checker-path >/dev/null 2>&1 || ! "$bin" run --help | grep -F -- "$policy" >/dev/null; then
  echo 'Rebuild first with cargo build --release --manifest-path crates/frontier-orch/Cargo.toml' >&2
  exit 1
fi
echo "Archive policy $policy. Existing archives are preserved."
check=$(mktemp -d "work/check-run$1-XXXXXXXX")
export TMPDIR="$PWD/$check"
python3 - "$run" "$targets" "$archive" "$cap" <<'PY'
import json,sys,shutil
from pathlib import Path
sys.path.insert(0,'tools')
from verify_target_closure import audit_tree,load_jsonl_map

folder,targets,archive=Path(sys.argv[1]),sys.argv[2].split(','),Path(sys.argv[3])
state=json.loads((folder/'state.json').read_text())
status=json.loads((folder/'status.json').read_text())
if status['state'] not in ('STOPPED','BUDGET_EXPIRED','ARCHIVE_LIMIT','UNRESOLVED') or state['target_order']!=targets:
    raise SystemExit('Expected the stopped campaign and original target order')
if "kg3_f2_r13" in targets and state["targets"]["ss3_f2_r11"]["status"]=="UNSAT_LRAT":
    print("Warning: SS3 is closed. KG3 overlaps RUN023. Resume only one campaign.", file=sys.stderr)
if any(s.get('in_flight') for s in status['targets'].values()):
    raise SystemExit('Jobs still in flight')
cap=int(sys.argv[4])
used=sum(p.stat().st_size for p in archive.rglob('*') if p.is_file()
         and not any(part.startswith('.frontier-raw-') for part in p.parts))/2**30
free=shutil.disk_usage(archive).free/2**30
limit=f'{cap} GiB' if cap else 'disabled'
print(f'Archive {used:.3f} GiB, archive stop threshold {limit}, {free:.1f} GiB free')
print('Dispatch pauses on low disk space. Monitor both volumes during the run.')
if cap and cap<=used:
    raise SystemExit('Archive already at threshold. Set ARCHIVE_GIB to a larger integer after checking disk space.')
if free-max(0,cap-used)<20:
    raise SystemExit('Insufficient headroom. Allow 20 GiB beyond archive growth for in-flight work and disk reserve.')
for tid,t in state['targets'].items():
    if not (folder/'target_specs_cache'/f'{tid}.json').is_file():
        raise SystemExit(f'Missing target specification for {tid}')
    ver=load_jsonl_map(folder/f'verified_{tid}.jsonl','branch_tag')
    edges=load_jsonl_map(folder/f'recube_trees_{tid}.jsonl','parent_tag')
    if set(ver)!=set(t['verified_tags']):
        raise SystemExit(f'Checkpoint and proof journal disagree for {tid}')
    if t['status']!='SAT':
        audit,_=audit_tree(tid,t['n_base_branches'],ver,edges,t)
        if not audit['passed']:
            raise SystemExit(f'Incomplete or conflicting tree for {tid}')
    elif not t.get('witness_file') or not Path(t['witness_file']).is_file():
        raise SystemExit(f'Missing SAT witness for {tid}')
    missing=0
    for tag,r in ver.items():
        path=archive/tid/(tag+'.lrat.zst')
        if r.get('lrat_zst_bytes') and (not path.is_file() or path.stat().st_size!=r['lrat_zst_bytes']):
            missing+=1
    if missing:
        raise SystemExit(f'Missing or truncated archives ({missing}) for {tid}')
    print(tid,t['status'],len(ver),'verified',len(t['pending_specs']),'pending')
PY
mkdir "$check/specs"
cp -a "$run/target_specs_cache/." "$check/specs/"
python3 tools/check_frontier_dimacs.py --binary "$bin" --specs "$check/specs" --out "$check/dimacs.json"
cmp runs/2026-12-12-frontier-validation/dimacs.json "$check/dimacs.json"
bash tools/ensure_frontier_checker.sh | tee "$check/checker.txt"
checker=$("$bin" checker-path)
if [[ "$(sha256sum "$checker" | cut -d' ' -f1)" != "$(tail -1 "$check/checker.txt" | cut -d' ' -f1)" ]]; then
  echo 'The selected LRAT checker differs from the one that passed both controls.' >&2
  exit 1
fi
sha256sum "$bin" "$checker" work/bin/{cadical,kissat,drat-trim,march_cu} "$(command -v zstd)" > "$check/toolchain.sha256"
cmd=("$bin" run --run-dir "$run" --targets "$targets" --workers 16 --max-cpu-slots 16
  --max-verify-concurrent "$verify" --controller active --controller-explore-workers 1
  --recube-depth auto --max-rec-level 24 --hard-timeout "$hard_timeout" --max-raw-lrat-gb 3.6
  --drat-trim-timeout "$drat_trim_timeout" "${encoding[@]}" --retry-hard-timeouts
  --tmp-dir "$scratch" --lrat-dir "$archive" --witness-dir "$witness"
  "$policy" --max-lrat-archive-gb "$cap" --disk-min-gb 16 --closure-telemetry
  --status-interval 30 --wall-budget 604800)
printf '%q ' "${cmd[@]}"
printf '\n'
if [[ ${2:-} != --start ]]; then
  echo "Checks passed. No campaign launched. Evidence in $check"
  exit 0
fi
# Independent mutable files. Immutable archive files are hard linked to
# protect against unlink on this volume. Keep a separate off-host backup.
backup=$(mktemp -d "work/snapshot-run$1-XXXXXXXX")
cp -a "$run" "$backup/"
cp -al "$archive" "$backup/"
if [[ -d "$witness" ]]; then cp -a "$witness" "$backup/"; fi
cp "$check/checker.txt" "$check/toolchain.sha256" "$check/dimacs.json" "$backup/"
git rev-parse HEAD > "$backup/commit"
printf '%q ' "${cmd[@]}" > "$backup/command"
echo "Snapshot in $backup"
echo "Running in the foreground. Follow progress from another terminal with tail -f $run/orchestrator.log"
exec "${cmd[@]}" >> "$run/orchestrator.log" 2>&1
