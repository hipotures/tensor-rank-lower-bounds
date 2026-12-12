#!/usr/bin/env python3
"""Independent fixed-limit controls on historically censored SS3/KG3 leaves."""
from concurrent.futures import ThreadPoolExecutor, as_completed
from argparse import ArgumentParser, Namespace
from pathlib import Path
import tempfile
import json
import time

from frontier_pairs import emit, evaluate, metadata, ROOT, monitor_shutdown
from verify_target_closure import audit_tree, load_jsonl_map, sha256_file


def sample(folder, tid, reason, count):
    state = json.loads((folder/'state.json').read_text())['targets'][tid]
    edges = load_jsonl_map(folder/f'recube_trees_{tid}.jsonl', 'parent_tag')
    ver = load_jsonl_map(folder/f'verified_{tid}.jsonl','branch_tag')
    audit,nodes = audit_tree(tid, state['n_base_branches'],ver,edges,state)
    assert audit['passed']
    seen = set()
    for line in reversed((folder/'controller_events.jsonl').read_text().splitlines()):
        rec = json.loads(line)
        if rec.get('arm_id') != 'kissat_unsat_smallproof' or rec.get('status') != 'RECUBED':
            continue
        tag = rec['branch_tag']
        edge = edges[tag]
        if edge.get('reason') != reason or rec['rec_level'] < 3 or rec['solve_cpu_sec'] < 300:
            continue
        bid, units, ref, _, minimal = nodes[tag]
        if ref or bid in seen:
            continue
        seen.add(bid)
        weight = 1.
        while tag in edges:
            if '_R' not in tag and '_L' not in tag:
                break
            tag = tag.rsplit('_',2)[0]
            parent = edges[tag]
            cubes = parent['cubes']
            assert parent['ref_tag'] in ver and all(set(c).intersection(-x for x in d)
                  for i,c in enumerate(cubes) for d in cubes[:i])
            weight /= parent['n_cubes']
        yield dict(stratum=reason, weight=weight, spec=dict(target_id=tid, branch_id=bid,
                   branch_tag=rec['branch_tag'], cube_lits=units, assume_minimal=minimal,
                   rec_level=rec['rec_level']), historical_cpu=rec['solve_cpu_sec'])
        if len(seen)==count:
            return
    raise ValueError(f'not enough eligible branches for {tid}')


def main():
    monitor_shutdown()
    parser = ArgumentParser(description=__doc__)
    for key in ('binary','specs','panel','out'):
        parser.add_argument('--'+key,type=Path,required=True)
    for key in ('run022','run023'):
        parser.add_argument('--'+key,type=Path)
    a = parser.parse_args()
    if not a.panel.exists():
        rows = list(sample(a.run023,'kg3_f2_r13_m1','LRAT_SIZE_CAP',3))
        rows += list(sample(a.run022,'ss3_f2_r11','TIMEOUT',4))
        a.panel.write_text(json.dumps(rows,indent=2)+'\n')
    rows = json.loads(a.panel.read_text())
    a.arm = 'kissat'
    a.cap,a.timeout=3.6,460
    data = metadata(a)
    data["limits"] = "per row, wall seconds and raw proof GiB"
    if a.out.exists():
        parser.error('Use a new output file')
    with tempfile.TemporaryDirectory(dir=ROOT/'work') as td:
        tmp=Path(td).resolve()
        target=tmp/'leaves'
        tasks=[]
        for i,row in enumerate(rows):
            limits = ([(460,c) for c in (3.6,5.4,7.2)] if row['stratum']=='LRAT_SIZE_CAP'
                      else [(t,3.6) for t in (460,690,920)])
            tasks.extend((t,cap,dict(row,panel=i,encoding=None)) for t,cap in limits)
        tasks.sort(key=lambda t:(-t[0], -t[1],-t[2]['historical_cpu']))
        metrics=emit(a.binary.resolve(),[c for _,_,c in tasks],a.specs.resolve(),tmp/'bases',target)
        start=time.monotonic()
        results=[]
        with ThreadPoolExecutor(16) as pool:
            jobs={}
            for i,(timeout,cap,case) in enumerate(tasks):
                opt=Namespace(**vars(a))
                opt.cap,opt.timeout=cap,timeout
                jobs[pool.submit(evaluate,opt,target,i,case,metrics[i])] = (timeout,cap)
            for job in as_completed(jobs):
                t,cap=jobs[job]
                result=dict(job.result(), timeout=t, cap_gib=cap)
                results.append(result)
                print(result['panel'], t,cap,result['outcome'],round(result['cpu_sec'],1),flush=True)
                data.update(rows=results,pipeline_wall=time.monotonic()-start,
                            pipeline_cpu=sum(r['cpu_sec']-r['generation']['cpu_sec'] for r in results))
                a.out.write_text(json.dumps(data,separators=(',',':'))+'\n')


if __name__ == '__main__':
    main()
