#!/usr/bin/env python3
"""Exercise checkpoint skew, archive pressure, crash and graceful restart in private copies."""
import argparse
import json
from pathlib import Path
import shutil
import signal
import subprocess
import tempfile
import time

from verify_target_closure import audit_tree, load_jsonl_map, sha256_file, REPO_ROOT


def read(path):
    return json.loads(path.read_text())


def proof_state(folder):
    state = read(folder/'state.json')
    tid = state['target_order'][0]
    target = state['targets'][tid]
    v = load_jsonl_map(folder/f'verified_{tid}.jsonl', 'branch_tag')
    e = load_jsonl_map(folder/f'recube_trees_{tid}.jsonl', 'parent_tag')
    report, nodes = audit_tree(tid, target['n_base_branches'], v, e, target)
    assert report['passed'], {k:val for k,val in report.items() if isinstance(val,list) and val}
    assert set(target['verified_tags']) == set(v)
    assert target['new_verified_count'] == len(v)
    assert report['pending'] == len(target['pending_specs'])
    return target, nodes, v, e


def simulate_skew(folder):
    target,nodes,v,e = proof_state(folder)
    state = read(folder/'state.json')
    # Leave all journal entries untouched, but substitute an earlier frontier
    # immediately before one split whose children are all terminal or pending.
    split = next(x for x in reversed(list(e.values())) if x['ref_tag'] in v and
                 all(t not in e for t in x['child_tags']) and x.get('reason'))
    parent = split['parent_tag']
    bid,lits,_,_,minimal = nodes[parent]
    children = set(split['child_tags']+[split['ref_tag']])
    removed = children.intersection(v)
    target['verified_tags'] = [t for t in target['verified_tags'] if t not in removed]
    target['pending_specs'] = [s for s in target['pending_specs'] if s['branch_tag'] not in children]
    target['pending_specs'].append(dict(branch_tag=parent,target_id=target['target_id'],branch_id=bid,
                                        rec_level=split['rec_level'],cube_lits=lits,assume_minimal=minimal))
    target['recubed_count'] -= 1
    target['new_verified_count'] -= len(removed)
    for t in removed:
        target['total_cpu_sec'] -= v[t]['cpu_sec']
        target['total_conflicts'] -= v[t]['conflicts']
        target['lrat_zst_bytes'] -= v[t]['lrat_zst_bytes']
    state['targets'][target['target_id']] = target
    (folder/'state.json').write_text(json.dumps(state))
    return dict(parent=parent, removed=len(removed))


def invoke(binary, root, flags, sig=None, budget=1):
    run = root/'copy'
    targets = read(run/'state.json')['target_order']
    status = run/'status.json'
    args = [binary,'run','--targets',','.join(targets),'--run-dir',run,'--tmp-dir',root/'scratch',
            '--witness-dir',root/'witness','--lrat-dir',root/'archive','--workers','2',
            '--controller','active','--wall-budget','45' if sig else str(budget),
            '--status-interval','1','--state-interval','30',*flags]
    with (root/'stdout.log').open('w+') as log:
        proc = subprocess.Popen(args,cwd=REPO_ROOT,stdout=log,stderr=subprocess.STDOUT)
        try:
            if sig:
                until = time.monotonic()+40
                while proc.poll() is None and time.monotonic()<until:
                    if status.exists() and read(status)['pid']==proc.pid and read(status)['state']=='RUNNING':
                        if any((root/'scratch').rglob('*.cnf')):
                            proc.send_signal(sig)
                            break
                    time.sleep(.015)
                else:
                    raise RuntimeError('No dispatched job before signal')
            code = proc.wait(timeout=60)
            log.seek(0)
            output = log.read()
            if code != (-signal.SIGKILL if sig==signal.SIGKILL else 0):
                raise RuntimeError(output[-800:])
            return read(status),output
        finally:
            if proc.poll() is None:
                proc.terminate()
                proc.wait(timeout=60)


def test_one(binary, source, deployment=False):
    src = {p.name:sha256_file(p) for p in source.iterdir() if p.is_file()}
    with tempfile.TemporaryDirectory(dir=REPO_ROOT/'work') as td:
        root = Path(td)
        run = root/'copy'
        shutil.copytree(source,run,symlinks=False)
        old,_,verified,_ = proof_state(run)
        tid = old['target_id']
        record = dict(target=tid, checkpoint=src['state.json'], before=len(verified),
                      pending=len(old['pending_specs']), skew=simulate_skew(run))
        saved = read(source/'state.json')['adaptive_controller']
        (root/'controller-backup.json').write_text(json.dumps(saved))
        status,log = invoke(binary,root,['--fresh-controller'])
        assert status['state']=='BUDGET_EXPIRED' and 'RESUME_REHYDRATE' not in log
        assert 'Fresh performance history' in log
        restored,_,after,_ = proof_state(run)
        for key in ('new_verified_count','recubed_count','total_conflicts','lrat_zst_bytes'):
            assert old[key]==restored[key], key
        assert after == verified
        def frontier(t):
            return {s['branch_tag']:(s['branch_id'],s['cube_lits'],s['rec_level'],s['assume_minimal'])
                    for s in t['pending_specs']}
        assert frontier(old)==frontier(restored)
        marker = root/'archive'/'preserved'
        marker.write_bytes(b'protected')
        status,log = invoke(binary,root,['--retain-all-lrat','--max-lrat-archive-gb','0.000000001'])
        assert 'RESUME_REHYDRATE' in log
        # A one-second wall budget exits before dispatch. Test the actual cap
        # with enough wall budget to admit a job.
        status,_ = invoke(binary,root,['--retain-all-lrat','--max-lrat-archive-gb','0.000000001'],budget=15)
        assert status['state']=='ARCHIVE_LIMIT' and marker.read_bytes()==b'protected'
        proof_state(run)
        flags = ['--retain-all-lrat','--max-lrat-archive-gb','0']
        if deployment:
            encoding={
                'ss3_f2_r11':['--contraction-tight','symbolic','--fresh-controller'],
                'kg3_f2_r13_m1':['--kg3-tight'],
            }[tid]
            flags=['--archive-coverage-only','--max-lrat-archive-gb','0','--disk-min-gb','16',
                   '--closure-telemetry','--retry-hard-timeouts','--hard-timeout','460',
                   '--max-raw-lrat-gb','3.6','--drat-trim-timeout','600','--recube-depth','auto',
                   '--max-rec-level','24',*encoding]
            record.update(binary=sha256_file(binary),crash_flags=flags)
        invoke(binary,root,flags,signal.SIGKILL)
        status,log = invoke(binary,root,flags,signal.SIGTERM)
        if deployment:
            assert status['archive_coverage_only'] and status['max_lrat_archive_gb']==0
            assert status['targets'][tid]['certified_closure']['available']
            assert ('Fresh performance history' in log)==('--fresh-controller' in flags)
            assert ('RESUME_REHYDRATE' in log)==('--fresh-controller' not in flags)
        assert status['state']=='STOPPED' and status['targets'][tid]['in_flight']==0
        final,_,new,_ = proof_state(run)
        assert all(new.get(k)==value for k,value in verified.items())
        assert all(sha256_file(source/p)==digest for p,digest in src.items())
        record.update(after=len(new),final_pending=len(final['pending_specs']),source_unchanged=True,
                      termination=status['state'],archive_pressure=True, fresh=True, rehydrate=True)
        return record


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--binary',type=Path,required=True)
    p.add_argument('--source',type=Path,action='append',required=True)
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--deployment',action='store_true',help='Use recommended encodings and retention at crash and recovery')
    a = p.parse_args()
    records = []
    for path in a.source:
        records.append(test_one(a.binary.resolve(),path,a.deployment))
        print(records[-1],flush=True)
    a.out.write_text(json.dumps(records,indent=2)+'\n')
