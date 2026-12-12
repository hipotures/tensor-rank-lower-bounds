#!/usr/bin/env python3
"""Summarize complete pairs; include cost of every failed or censored trial."""
import argparse
from collections import Counter
import json
from pathlib import Path
from statistics import median
import math
from verify_target_closure import sha256_file


def stats(values):
    seq = sorted(values)
    return dict(median=median(seq), p95=seq[math.ceil(.95*len(seq))-1], total=sum(seq))


def summarize(path, panel):
    data = json.loads(path.read_text())
    if data['panel'] != sha256_file(panel):
        raise ValueError('Panel digest mismatch')
    rows = data['rows']
    source = json.loads(panel.read_text())['rows']
    summary = dict(pipeline_wall=data['pipeline_wall'],
                   effective_parallelism=data['pipeline_cpu']/data['pipeline_wall'], targets={})
    for target in sorted({r['target'] for r in rows}):
        group = summary['targets'][target] = {}
        selected = [r for r in rows if r['target']==target]
        expected = {r['panel'] for r in selected}
        refs = {r['panel']: r for r in selected if r['encoding']=='base'}
        for name in sorted({r['encoding'] for r in selected}):
            arm = [r for r in selected if r['encoding']==name]
            if len(arm)!=len(expected) or {r['panel'] for r in arm}!=expected:
                raise ValueError(f'Unmatched or duplicate rows for {target}/{name}')
            for row in arm:
                trial = source[row['panel']]
                if trial['spec']['target_id'] != target or trial['stratum'] != row['stratum']:
                    raise ValueError('Swapped pair')
                if row['weight'] != (trial['weight'] if row['outcome']=='unsat_verified' else 0):
                    raise ValueError('Credit assigned without verification')
            cold = [m for m in data['cold'] if m['target']==target and (m['encoding'] or 'base')==name]
            overhead = sum(m['cpu_sec']-m['base_cpu_sec'] for m in cold if m['cold_template'])
            cpu = stats(r['cpu_sec'] for r in arm)
            weight = sum(r['weight'] for r in arm)
            outcomes = Counter(r['outcome'] for r in arm)
            metrics = group[name] = dict(n=len(arm), outcomes=outcomes, wall=stats(r['wall_sec'] for r in arm),
                    cpu=cpu, cold_template_plus_first_write_cpu=overhead,
                    weight=weight, rate=weight*3600/cpu['total'],
                    rate_with_cold=weight*3600/(cpu['total']+overhead),
                    timeout_rate=(outcomes['timeout']+outcomes['solve_wall'])/len(arm),
                    generation_bytes=stats(r['generation']['bytes'] for r in arm),
                    generation_cpu=stats(r['generation']['cpu_sec'] for r in arm))
            for stage in ('solve','trim','check','compress','hash','witness'):
                metrics[stage+'_cpu'] = stats(r['stages'].get(stage,{}).get('cpu',0) for r in arm)
            if refs:
                metrics['paired_cpu_delta'] = stats(r['cpu_sec']-refs[r['panel']]['cpu_sec'] for r in arm)
                metrics['paired_weight_delta'] = stats(r['weight']-refs[r['panel']]['weight'] for r in arm)
                metrics['transitions'] = Counter(refs[r['panel']]['outcome']+' -> '+r['outcome'] for r in arm)
        if 'f2-contraction-auto-v1' in group and 'f2-contraction-tight-v1' in group:
            ids = {(r['panel'],r['encoding']):r['generation']['sha256'] for r in selected}
            group['identical_generic_cnfs'] = sum(ids[i,'f2-contraction-auto-v1']==ids[i,'f2-contraction-tight-v1']
                                                      for i in expected)
    return summary


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('input','panel','out'):
        p.add_argument('--'+key,type=Path,required=True)
    args = p.parse_args()
    result = summarize(args.input,args.panel)
    args.out.write_text(json.dumps(result,indent=2)+'\n')
    for target, group in result['targets'].items():
        print(target,{k:round(v['rate'],5) if isinstance(v,dict) else v for k,v in group.items()})
