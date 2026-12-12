#!/usr/bin/env python3
"""Compare one policy at a time on the same private cut through a real forest."""
from argparse import ArgumentParser
from collections import Counter
import json
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile
import time

from check_frontier_dimacs import TARGET, ROOT
from verify_target_closure import audit_tree,load_jsonl_map,sha256_file,LRAT_CHECK_BIN

CASES = {
    'original':[], 'default':[],
    'depth2':['--recube-depth','2'],
    'depth1':['--recube-depth','1'],
    'adaptive_binary':['--adaptive-binary-recube'],
    'adaptive_timeout':['--adaptive-timeout-max','2'],
    'adaptive_proof':['--adaptive-raw-lrat-max-gb','0.24'],
    'sibling':['--sibling-aware-queue'],
    'actual':['--actual-recube-cost'],
    'explore':['--explore-cpu-pct','2'],
    'horizon':['--horizon-ml'],
    'shadow':['--controller','shadow','--horizon-ml'],
    'retention':['--retain-all-lrat'],
    'coverage':['--archive-coverage-only','--max-lrat-archive-gb','0'],
    'closure':['--closure-telemetry'],
    'fresh':['--fresh-controller'],
    'legacy':['--kg3-tight'],
    'symbolic':['--contraction-tight','symbolic'],
    'auto':['--contraction-tight','auto'],
}
COMBINATIONS = {
    'resume023':['--kg3-tight','--closure-telemetry','--archive-coverage-only','--max-lrat-archive-gb','0'],
    'legacy_binary':['--kg3-tight','--recube-depth','1','--archive-coverage-only','--max-lrat-archive-gb','0'],
    'generic':['--contraction-tight','symbolic','--fresh-controller','--closure-telemetry','--archive-coverage-only','--max-lrat-archive-gb','0'],
}


def read(p):
    return json.loads(p.read_text())


STRESS = {
    'default':[],
    'adaptive_binary':['--adaptive-binary-recube'],
    'adaptive_timeout':['--adaptive-timeout-max','2'],
    'proof_5.4':['--adaptive-raw-lrat-max-gb','5.4'],
    'proof_7.2':['--adaptive-raw-lrat-max-gb','7.2'],
}


TIGHT = {
    'legacy_auto':COMBINATIONS['resume023'],
    'legacy_adaptive_binary':[*COMBINATIONS['resume023'],'--adaptive-binary-recube'],
    'legacy_fixed_binary':[*COMBINATIONS['resume023'],'--recube-depth','1'],
    'legacy_adaptive_timeout':[*COMBINATIONS['resume023'],'--adaptive-timeout-max','2'],
}


def cut(source, stress=False, tight=False):
    rng = random.Random(20261212)
    target=read(source/'state.json')['targets'][TARGET]
    verified=load_jsonl_map(source/f'verified_{TARGET}.jsonl','branch_tag')
    edges=load_jsonl_map(source/f'recube_trees_{TARGET}.jsonl','parent_tag')
    audit,nodes=audit_tree(TARGET,target['n_base_branches'],verified,edges,target)
    assert audit['passed']
    rows=[]
    level = 8 if tight else 5
    encoding = 'kg3-tight-v1' if tight else None
    groups = [(0,1,72),(1,3,24),(15,1000,64)] if stress else [(0,1,84),(1,3,16),(15,1000,16)]
    for lo,hi,n in groups:
        group=[k for k,r in verified.items() if not r['is_refutation'] and r['rec_level']==level and
               r.get('cnf_encoding')==encoding and lo<=r['cpu_sec']<hi]
        for tag in rng.sample(group,n):
            bid,units,_,_,minimal=nodes[tag]
            rows.append(dict(target_id=TARGET,branch_id=bid,branch_tag=tag,rec_level=level,
                             cube_lits=units,assume_minimal=minimal))
    if stress:
        rng.shuffle(rows)
    return rows


def job(a,tmp,label,extra,starts,*,seconds=1,generations=1,budget=150,scratch=None):
    old=label=='original'
    binary=a.original if old else a.binary
    source=read(a.source/'state.json')
    target=source['targets'][TARGET]
    # The untouched hard sentinel prevents a partial tree from qualifying for UNSAT.
    tags={x['branch_tag'] for x in starts}
    sentinel=next(x for x in target['pending_specs'] if x['branch_tag'] not in tags)
    target.update(total_cpu_sec=0.,total_conflicts=0,recubed_count=0,new_verified_count=0,
                  lrat_zst_bytes=0,verified_tags=[],pending_specs=starts,hard_timeout_specs=[sentinel],
                  hard_timeout_count=1)
    run=tmp/'run'
    run.mkdir()
    (run/'state.json').write_text(json.dumps(dict(target_order=[TARGET],targets={TARGET:target},
        adaptive_controller=source['adaptive_controller'])))
    args=[binary,'run','--targets',TARGET,'--run-dir',run,'--tmp-dir',scratch or tmp/'scratch',
          '--lrat-dir',tmp/'archive','--witness-dir',tmp/'witness','--specs-cache-dir',a.specs,
          '--workers','16','--max-cpu-slots','16','--max-verify-concurrent','8',
          '--controller-tier2-min-leaves','50','--controller-refit-every-leaves','30',
          '--controller-explore-workers','1','--controller-log-decisions',
          '--max-rec-level',str(starts[0]['rec_level']+generations),'--hard-timeout',str(seconds),'--wall-budget',str(budget),
          '--max-raw-lrat-gb','0.12','--status-interval','1']
    if '--controller' not in extra:
        args+=['--controller','active']
    if scratch:
        args[args.index('--max-verify-concurrent')+1]='4'
    if a.stress:
        args[args.index('--max-raw-lrat-gb')+1]='3.6'
    with (tmp/'log').open('w+') as log:
        begin=time.monotonic()
        proc=subprocess.Popen([*args,*extra],stdout=log,stderr=subprocess.STDOUT)
        _,status,usage=os.wait4(proc.pid,0)
        wall=time.monotonic()-begin
        proc.returncode=os.waitstatus_to_exitcode(status)
        log.seek(0)
        stdout=log.read()
    if proc.returncode:
        raise RuntimeError(stdout[-600:])
    cpu=usage.ru_utime+usage.ru_stime
    st=read(run/'state.json')['targets'][TARGET]
    status=read(run/'status.json')
    ver=load_jsonl_map(run/f'verified_{TARGET}.jsonl','branch_tag')
    edges=load_jsonl_map(run/f'recube_trees_{TARGET}.jsonl','parent_tag')
    audit,_=audit_tree(TARGET,target['n_base_branches'],ver,edges,st,starts+[sentinel])
    if not audit['passed'] or st['pending_specs'] or st['status']=='UNSAT_LRAT':
        raise ValueError((label,audit))
    def score(tag):
        if tag in ver:
            return 1.,True
        if tag not in edges or edges[tag]['ref_tag'] not in ver:
            return 0.,False
        e=edges[tag]
        parts=[score(k) for k in e['child_tags']]
        if all(ok for _,ok in parts):
            return 1.,True
        if all(set(c).intersection(-x for x in d) for i,c in enumerate(e['cubes']) for d in e['cubes'][:i]):
            return sum(v for v,_ in parts)/len(parts),False
        return 0.,False
    progress=[score(s['branch_tag']) for s in starts]
    weight=sum(x for x,_ in progress)
    closed=sum(ok for _,ok in progress)
    events=[json.loads(line) for line in (run/'controller_events.jsonl').read_text().splitlines()]
    outcomes=[r for r in events if r['event']=='exploit_outcome']
    trials=[r for r in events if r['event']=='explore_outcome']
    caps=Counter(re.findall(r'\[PROOF_CAP\] \S+ bytes=(\d+)',stdout))
    handoffs = Counter(re.findall(r'\[SPECIALIST_HANDOFF\].*? rem_timeout=(\d+)s',stdout))
    if a.stress:
        # The specialist's own cap uses the entire scaled timeout on this panel.
        if handoffs:
            raise ValueError(f'Unexpected extended solver attempts: {handoffs}')
        if len(edges) != sum(e['ref_tag'] in ver for e in edges.values()):
            raise ValueError('Missing split coverage in the stress sample')
    if label.startswith("proof_"):
        assert int(float(extra[-1])*2**30) in set(map(int,caps))
    if label=='adaptive_proof':
        assert any(int(x)>int(.12*2**30) for x in caps)
    if label=='fresh':
        assert 'Fresh performance' in stdout
    if '--retain-all-lrat' in extra:
        assert all(r['lrat_zst_bytes'] and (tmp/'archive'/TARGET/(t+'.lrat.zst')).is_file() for t,r in ver.items())
    if '--archive-coverage-only' in extra:
        for tag,r in ver.items():
            assert r['lrat_verified'] and len(r['raw_lrat_sha256'])==64
            assert bool(r['lrat_zst_bytes'])==r['is_refutation']
            assert (tmp/'archive'/TARGET/(tag+'.lrat.zst')).is_file()==r['is_refutation']
    if not old:
        assert abs(st['total_cpu_sec']-status['session_cpu_sec']) < .06
    details = {}
    if scratch:
        details['parent_scores'] = [x for x,_ in progress]
        details['solver_outcomes'] = [{k: r.get(k) for k in ('branch_tag','status','timeout_sec','solve_cpu_sec','total_cpu_sec')} for r in outcomes]
    return dict(**details,name=label,flags=extra,cpu=cpu,wall=wall,effective=cpu/wall,measured=st['total_cpu_sec'],
                full=closed,weight=weight,full_rate=closed*3600/cpu,weight_rate=weight*3600/cpu,
                pending=audit['pending'],hard=audit['hard_timeouts']-1,
                explore=sum(r['total_cpu_sec'] for r in trials),explore_count=len(trials),
                arms=Counter(r['arm_id'] for r in outcomes),outcomes=Counter(r['status'] for r in outcomes),
                timeouts=Counter(r.get('timeout_sec') for r in outcomes),caps=caps,
                handoff_budgets=handoffs,
                dispatch_depths=Counter(re.findall(r'\[DECIDE\].*? depth=(\d+)',stdout)),
                dispatch_budgets_rounded=Counter(re.findall(r'\[DECIDE\].*? timeout=([0-9.]+)s',stdout)),
                widths=Counter(e['n_cubes'] for e in edges.values()),
                reasons=Counter(e['reason'] for e in edges.values()),
                coverage=sum(e['ref_tag'] in ver for e in edges.values()),
                archives=sum(bool(r['lrat_zst_bytes']) for r in ver.values()),
                calibrated=[r.get('cpu_horizon',{}) for r in map(json.loads,(run/'controller_refits.jsonl').open())]
                            if label in ('horizon','shadow') and (run/'controller_refits.jsonl').exists() else None,
                full_mask=''.join('1' if ok else '0' for _,ok in progress),
                direct_hashes={k:r['raw_lrat_sha256'] for k,r in ver.items()
                               if r['rec_level']==starts[0]['rec_level'] and not r['is_refutation']} if label in ('default','original') else None)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for key in ['binary','original','source','specs','out']:
        p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--only',action='append')
    modes=p.add_mutually_exclusive_group()
    modes.add_argument('--combinations',action='store_true')
    modes.add_argument('--stress',action='store_true',help='Harder KG3 cut, production raw caps')
    modes.add_argument('--tight-stress',action='store_true',help='Harder depth-eight cut under legacy KG3')
    a=p.parse_args()
    a.stress = a.stress or a.tight_stress
    starts=cut(a.source,a.stress,a.tight_stress)
    result=dict(binary=sha256_file(a.binary),original_binary=sha256_file(a.original),
                checker=sha256_file(LRAT_CHECK_BIN),
                source=sha256_file(a.source/'state.json'),starts=[s['branch_tag'] for s in starts],rows=[])
    if a.out.exists():
        p.error('Choose an unused output path')
    cases=TIGHT if a.tight_stress else STRESS if a.stress else COMBINATIONS if a.combinations else CASES
    if a.only and not set(a.only).issubset(cases):
        p.error('Unknown case for selected panel')
    for label,flags in cases.items():
        if subprocess.run(['pgrep','-x','frontier-orch'],capture_output=True).returncode==0:
            raise SystemExit('Another orchestrator is active')
        if a.only and label not in a.only:
            continue
        with tempfile.TemporaryDirectory(dir=ROOT/'work') as d:
            row=job(a,Path(d),label,flags,starts)
            result['rows'].append(row)
            a.out.write_text(json.dumps(result,indent=2)+'\n')
            print(label,row['full'],round(row['full_rate'],1),round(row['effective'],1),row['widths'],flush=True)
