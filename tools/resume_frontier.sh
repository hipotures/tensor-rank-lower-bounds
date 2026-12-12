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
    encoding=(--contraction-tight symbolic --fresh-controller)
    ;;
  023)
    run=runs/2026-12-10-run023-kg3-kt4
    targets=kg3_f2_r13_m1,kt4_d1_f2_r12_m1
    verify=8
    encoding=(--kg3-tight)
    ;;
  *) echo 'Usage: bash tools/resume_frontier.sh 022|023 [--start]' >&2; exit 2 ;;
esac
[[ $# == 1 || ( $# == 2 && $2 == --start ) ]] || exit 2
archive="work/run${1}_lrat"
witness="work/run${1}_witnesses"
scratch="/tmp/run${1}_scratch"
bin=crates/frontier-orch/target/release/frontier-orch
for f in "$run/state.json" "$run/status.json" "$run/target_specs_cache" \
         "$run/verified_${targets%%,*}.jsonl" "$run/recube_trees_${targets%%,*}.jsonl" "$archive"; do
  [[ -e "$f" ]] || { echo "Missing campaign data $f" >&2; exit 1; }
done
for f in "$bin" work/bin/{cadical,kissat,drat-trim,lrat-check,march_cu}; do
  [[ -x "$f" ]] || { echo "Missing executable $f" >&2; exit 1; }
done
command -v zstd >/dev/null
exec 9<"$run"
flock -n 9 || { echo 'Campaign already locked' >&2; exit 1; }
check=$(mktemp -d "work/check-run$1-XXXXXXXX")
export TMPDIR="$PWD/$check"
python3 - "$run" "$targets" "$archive" <<'PY'
import json,sys,shutil
from pathlib import Path
sys.path.insert(0,'tools')
from verify_target_closure import audit_tree,load_jsonl_map

folder,targets,archive=Path(sys.argv[1]),sys.argv[2].split(','),Path(sys.argv[3])
state=json.loads((folder/'state.json').read_text())
status=json.loads((folder/'status.json').read_text())
if status['state'] not in ('STOPPED','BUDGET_EXPIRED','ARCHIVE_LIMIT') or state['target_order']!=targets:
    raise SystemExit('Expected the stopped campaign and original target order')
if any(s.get('in_flight') for s in status['targets'].values()):
    raise SystemExit('Jobs still in flight')
if shutil.disk_usage(archive).free < 20*2**30:
    raise SystemExit('Less than 20 GiB free on the archive volume')
if status.get('lrat_archive_gb',0)>=32:
    raise SystemExit('Archive already at the 32 GiB stop threshold')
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
    missing=sum(1 for tag,r in ver.items() if r.get('lrat_zst_bytes') and
                not (archive/tid/(tag+'.lrat.zst')).is_file())
    if missing:
        raise SystemExit(f'Missing {missing} previously archived proofs for {tid}')
    print(tid,t['status'],len(ver),'verified',len(t['pending_specs']),'pending')
PY
mkdir "$check/specs"
cp -a "$run/target_specs_cache/." "$check/specs/"
python3 tools/check_frontier_dimacs.py --binary "$bin" --specs "$check/specs" --out "$check/dimacs.json"
cmp runs/2026-12-12-frontier-validation/dimacs.json "$check/dimacs.json"
cmd=("$bin" run --run-dir "$run" --targets "$targets" --workers 16 --max-cpu-slots 16
  --max-verify-concurrent "$verify" --controller active --controller-explore-workers 1
  --recube-depth auto --max-rec-level 24 --hard-timeout 460 --max-raw-lrat-gb 3.6
  --drat-trim-timeout 600 "${encoding[@]}" --retry-hard-timeouts
  --tmp-dir "$scratch" --lrat-dir "$archive" --witness-dir "$witness"
  --retain-all-lrat --max-lrat-archive-gb 32 --closure-telemetry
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
git rev-parse HEAD > "$backup/commit"
printf '%q ' "${cmd[@]}" > "$backup/command"
echo "Snapshot in $backup"
exec "${cmd[@]}" >> "$run/orchestrator.log" 2>&1
