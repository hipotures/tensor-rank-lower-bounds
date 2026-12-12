"""Recheck previously shortened KG3 trials and compare split widths on private cuts."""
from argparse import ArgumentParser
import json
from pathlib import Path
import random
import subprocess
import tempfile

from check_frontier_flags import TARGET, ROOT, job, COMBINATIONS, read, audit_tree, load_jsonl_map, sha256_file, LRAT_CHECK_BIN


def panel(source, direct):
    target = read(source/'state.json')['targets'][TARGET]
    verified = load_jsonl_map(source/f'verified_{TARGET}.jsonl', 'branch_tag')
    edges = load_jsonl_map(source/f'recube_trees_{TARGET}.jsonl', 'parent_tag')
    audit, nodes = audit_tree(TARGET, target['n_base_branches'], verified, edges, target)
    assert audit['passed']
    with (source/'controller_events.jsonl').open() as stream:
        tags = [r['branch_tag'] for r in map(json.loads, stream)
                if r['ts'] >= '2026-12-12T09:15:55Z' and r['event']=='exploit_outcome'
                and r['status']=='RECUBED' and r['rec_level']==9 and r['timeout_sec']==230
                and r['arm_id']=='kissat_unsat_smallproof']
    rng = random.Random(20261212)
    selected = rng.sample(tags, 16)
    if not direct:
        # Include medium-cost parents as well as censored ones. Every child gets
        # the same short budget, and no ancestor is sampled alongside a child.
        medium = [k for k,r in verified.items() if not r['is_refutation']
                  and r['rec_level']==9 and r.get('cnf_encoding')=='kg3-tight-v1'
                  and 6 <= r['cpu_sec'] < 60]
        selected += rng.sample(medium, 16)
    starts = []
    for tag in selected:
        bid, units, _, _, minimal = nodes[tag]
        starts.append(dict(target_id=TARGET,branch_id=bid,branch_tag=tag,rec_level=9,
                           cube_lits=units,assume_minimal=minimal))
    weights = {f'{TARGET}_b{i:03}': 1.0 for i in range(target['n_base_branches'])}
    for parent,edge in sorted(edges.items(),key=lambda item:len(item[0])):
        for child in edge['child_tags']:
            weights[child] = weights[parent] / len(edge['child_tags'])
    return starts, [weights[tag] for tag in selected]


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for key in ('binary','source','specs','out'):
        p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--direct',action='store_true')
    a = p.parse_args()
    a.stress = True
    if a.out.exists():
        p.error('Choose unused output')
    starts, weights = panel(a.source,a.direct)
    seconds = 460 if a.direct else 5
    result = dict(binary=sha256_file(a.binary),checker=sha256_file(LRAT_CHECK_BIN),
                  source=sha256_file(a.source/'state.json'),seconds=seconds,
                  parent_weights=weights, starts=[s['branch_tag'] for s in starts],rows=[])
    for depth in ([2] if a.direct else [2,1]):
        if not subprocess.run(['pgrep','-x','frontier-orch'],capture_output=True).returncode:
            raise SystemExit('Another orchestrator is active')
        flags = [*COMBINATIONS['resume023'],'--controller','shadow','--recube-depth',str(depth)]
        with tempfile.TemporaryDirectory(dir=ROOT/'work') as d, tempfile.TemporaryDirectory(dir='/tmp') as scratch:
            row = job(a,Path(d),'direct' if a.direct else f'depth{depth}',flags,starts,
                      seconds=seconds,generations=0 if a.direct else 1,budget=1200,scratch=Path(scratch))
        row['root_weight_per_cpu_h'] = sum(x*w for x,w in zip(row['parent_scores'],weights))*3600/row['cpu']
        result['rows'].append(row)
        a.out.write_text(json.dumps(result,indent=2)+'\n')
        print(row['name'],row['full'],row['weight_rate'],row['widths'],row['arms'],flush=True)
