#!/usr/bin/env python3
"""Check initialization of consecutive fresh F2/F3 targets, verified closure and replay."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from check_frontier_dimacs import ROOT, ENCODING
from check_frontier_resume import read
from verify_target_closure import audit_tree,load_jsonl_map,sha256_file,replay_retained_lrat
from overnight_frontier_orchestrator import load_or_build_target_context


def test(binary,tmp):
    tids=['ss2_f2_r4','ss2_f3_r4']
    run=tmp/'run'
    archives=tmp/'archive'
    cmd=[binary,'run','--targets',','.join(tids),'--run-dir',run,'--tmp-dir',tmp/'scratch',
         '--lrat-dir',archives,'--witness-dir',tmp/'witness','--contraction-tight','symbolic',
         '--retain-all-lrat','--max-lrat-archive-gb','0','--closure-telemetry','--workers','16',
         '--max-raw-lrat-gb','0.15','--hard-timeout','8','--wall-budget','90']
    result=dict(binary=sha256_file(binary),targets={})
    p=subprocess.run(cmd,capture_output=True,text=True,timeout=140)
    if p.returncode:
        raise RuntimeError((p.stdout+p.stderr)[-900:])
    status=read(run/'status.json')
    assert status['state']=='COMPLETED',status['state']
    for tid,t in read(run/'state.json')['targets'].items():
        ver=load_jsonl_map(run/f'verified_{tid}.jsonl','branch_tag')
        edges=load_jsonl_map(run/f'recube_trees_{tid}.jsonl','parent_tag')
        ctx=load_or_build_target_context(tid,run/'target_specs_cache')
        audit,nodes=audit_tree(tid,t['n_base_branches'],ver,edges,t,default_minimal=ctx.default_assume_minimal)
        assert audit['passed'] and t['status']=='UNSAT_LRAT'
        assert status['targets'][tid]['certified_closure']['closed_roots']==t['n_base_branches']
        for rec in ver.values():
            assert rec.get('cnf_encoding')==(ENCODING if t['q']==2 and not rec['is_refutation'] else None)
        files=[archives/tid/(next(k for k,r in ver.items() if r['is_refutation']==ref)+'.lrat.zst')
               for ref in [True,False] if not ref or edges]
        replay=replay_retained_lrat(ctx.q,ctx.Tc,ctx.core_rank,ctx.mode_perm,ctx.branch_specs,
                                    nodes,ver,files,str(tmp/'replay'))
        result['targets'][tid]=dict(branches=t['n_base_branches'],status=t['status'],verified=len(ver),
                                    splits=len(edges),replayed=len(replay))
    assert set(result['targets'])==set(tids)
    before={p:sha256_file(p) for p in run.glob('*.jsonl') if p.name!='status_history.jsonl'}
    p=subprocess.run(cmd,capture_output=True,text=True,timeout=30)
    assert p.returncode==0 and all(sha256_file(k)==v for k,v in before.items())
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--binary',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True)
    args=p.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT/'work') as d:
        result=test(args.binary.resolve(),Path(d))
    args.out.write_text(json.dumps(result,indent=2)+'\n')
    print(result)
