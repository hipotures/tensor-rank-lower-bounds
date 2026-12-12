#!/usr/bin/env python3
"""Regenerate selected SS3 proofs against journal hashes from the other host."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import tempfile

from check_frontier_dimacs import emit,ROOT
from check_frontier_proofs import independent
from check_frontier_resume import proof_state
from overnight_frontier_orchestrator import load_or_build_target_context
from verify_target_closure import sha256_file


def compare(binary,source,tmp):
    target,nodes,ver,_=proof_state(source)
    tid=target['target_id']
    assert tid=='ss3_f2_r11'
    ctx=load_or_build_target_context(tid,source/'target_specs_cache')
    chosen=[]
    used=set()
    candidates=[r for r in ver.values() if not r['is_refutation'] and
                r.get('arm_id')=='kissat_unsat_smallproof' and r['cpu_sec']<.5 and
                r['raw_lrat_bytes']<1000000 and not r.get('cnf_encoding')]
    for r in sorted(candidates,key=lambda x:-x['conflicts']):
        key=r['branch_id'],r['rec_level']
        if key in used:
            continue
        used.add(key)
        chosen.append(r['branch_tag'])
        if len(chosen)>=24:
            break
    if len(chosen)<16:
        raise ValueError('Insufficient historical matches')
    cases=[dict(spec=dict(target_id=tid,branch_id=nodes[k][0],branch_tag=k,
                          cube_lits=nodes[k][1],assume_minimal=nodes[k][-1])) for k in chosen]
    metrics=emit(binary,cases,source/'target_specs_cache',tmp/'bases',tmp/'emitted')
    with ThreadPoolExecutor(16) as pool:
        results=list(pool.map(lambda tag: independent(ctx,nodes,ver,tag,tmp),chosen))
    for row,m in zip(results,metrics,strict=True):
        assert row.pop('cnf_sha256')==m['sha256']
        row['rust_and_python_cnf']=m['sha256']
    return dict(binary=sha256_file(binary),checkpoint=sha256_file(source/'state.json'),
                source_digest='historical raw LRAT SHA-256',target=tid,rows=results)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for key in ('binary','source','out'):
        p.add_argument('--'+key,type=Path,required=True)
    a=p.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT/'work') as d:
        result=compare(a.binary.resolve(),a.source.resolve(),Path(d))
    a.out.write_text(json.dumps(result,indent=2)+'\n')
    print(len(result['rows']),'matching source proofs and independent local checks')
