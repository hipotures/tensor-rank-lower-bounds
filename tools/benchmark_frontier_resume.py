#!/usr/bin/env python3
"""Short, isolated dispatch trials starting at the two real stopped checkpoints."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from check_frontier_resume import proof_state,read
from check_frontier_dimacs import ROOT
from verify_target_closure import sha256_file


def weight(t,verified,edges):
    def score(tag):
        if tag in verified:
            return 1.,True
        if tag not in edges or edges[tag]['ref_tag'] not in verified:
            return 0.,False
        edge=edges[tag]
        parts=[score(k) for k in edge['child_tags']]
        if all(ok for _,ok in parts):
            return 1.,True
        if all(set(c).intersection(-x for x in d) for i,c in enumerate(edge['cubes'])
               for d in edge['cubes'][:i]):
            return sum(x for x,_ in parts)/len(parts),False
        return 0.,False
    roots=[score(f"{t['target_id']}_b{i:03}") for i in range(t['n_base_branches'])]
    return sum(x for x,_ in roots),sum(ok for _,ok in roots)


def run(a,source,verify,extra):
    target,_,before,edges=proof_state(source)
    tid=target['target_id']
    start,closed=weight(target,before,edges)
    with tempfile.TemporaryDirectory(dir=ROOT/'work') as d:
        folder=Path(d)
        copy=folder/'copy'
        shutil.copytree(source,copy)
        cmd=[a.binary,'run','--targets',','.join(read(copy/'state.json')['target_order']),
             '--run-dir',copy,'--tmp-dir',folder/'scratch','--lrat-dir',folder/'archive',
             '--witness-dir',folder/'witness','--workers','16','--max-cpu-slots','16',
             '--max-verify-concurrent',str(verify),'--controller','active','--controller-explore-workers','1',
             '--recube-depth','auto','--max-rec-level','24','--hard-timeout','460','--max-raw-lrat-gb','3.6',
             '--drat-trim-timeout','600','--retry-hard-timeouts','--archive-coverage-only',
             '--max-lrat-archive-gb','0','--disk-min-gb','16','--closure-telemetry',
             '--status-interval','3','--controller-log-decisions','--wall-budget',str(a.seconds),*extra]
        with (folder/'log').open('w+') as log:
            t0=time.monotonic()
            p=subprocess.Popen(cmd,stdout=log,stderr=subprocess.STDOUT)
            _,status,usage=os.wait4(p.pid,0)
            wall=time.monotonic()-t0
            p.returncode=os.waitstatus_to_exitcode(status)
            log.seek(0)
            text=log.read()
            if p.returncode:
                raise RuntimeError(text[-700:])
        cpu=usage.ru_utime+usage.ru_stime
        t,_,after,splits=proof_state(copy)
        end,n=weight(t,after,splits)
        final=read(copy/'status.json')
        assert final['state']=='BUDGET_EXPIRED'
        assert final['targets'][tid]['certified_closure']['closed_weight']==end
        assert all(after[k]==r for k,r in before.items()) and all(splits[k]==r for k,r in edges.items())
        new=[r for k,r in after.items() if k not in before]
        assert all(r['lrat_verified'] and r['is_refutation']==bool(r['lrat_zst_bytes']) for r in new)
        assert not t['hard_timeout_specs']
        return dict(checkpoint=sha256_file(source/'state.json'),target=tid,extra=extra,
                    selected_caps_bytes=Counter(re.findall(r'\[PROOF_CAP\] \S+ bytes=(\d+)',text)),
                    selected_seconds=Counter(re.findall(r'\[DECIDE\].*? timeout=(\d+)s',text)),
                    wall=wall,cpu=cpu,effective=cpu/wall,pipeline_cpu=final['session_cpu_sec'],
                    closed_weight=[start,end],closed_roots=[closed,n],delta_per_cpu_hour=(end-start)*3600/cpu,
                    new_verified=len(new),pending=len(t['pending_specs']),splits=len(splits)-len(edges),
                    encodings=Counter(r.get('cnf_encoding') or 'base' for r in new))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('binary','run022','run023','out'):
        p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--seconds',type=int,default=15)
    a=p.parse_args()
    if a.out.exists():
        p.error('Choose an unused output path')
    result=dict(binary=sha256_file(a.binary),wall_budget=a.seconds,rows=[])
    for source,verify,extra in [(a.run022,12,[]),(a.run022,12,['--adaptive-timeout-max','920']),
        (a.run023,8,['--kg3-tight']),(a.run023,8,['--kg3-tight','--adaptive-raw-lrat-max-gb','7.2']),
        (a.run022,12,['--contraction-tight','symbolic','--fresh-controller']),
        (a.run023,8,['--contraction-tight','symbolic','--fresh-controller'])]:
        if any(Path(f'/proc/{pid}/comm').read_text().strip()=='frontier-orch' for pid in
               subprocess.run(['pgrep','-x','frontier-orch'],capture_output=True,text=True).stdout.split()):
            raise SystemExit('Another orchestrator is active')
        r=run(a,source,verify,extra)
        result['rows'].append(r)
        a.out.write_text(json.dumps(result,indent=2)+'\n')
        print(r['target'],extra,r['new_verified'],r['delta_per_cpu_hour'],flush=True)
