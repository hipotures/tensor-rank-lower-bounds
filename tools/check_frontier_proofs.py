#!/usr/bin/env python3
"""Independent RUP/RAT replay and production solver checks on isolated partial trees."""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess
import tempfile

from check_frontier_dimacs import TARGET, ROOT, ENCODING, AUTO_ENCODING, KG
from overnight_frontier_orchestrator import load_or_build_target_context
from verify_target_closure import (audit_tree, load_jsonl_map, replay_retained_lrat,
                                    sha256_file, write_cnf_for_node, checker_success, LRAT_CHECK_BIN,
                                    KISSAT_BIN, DRAT_TRIM_BIN)


def check_derivation(cnf, proof):
    """Independently check RUP conflicts and all RAT resolvents over active clauses."""
    clauses = {}
    occurrences = {}

    def add(idx, clause):
        if idx in clauses:
            raise ValueError(f'duplicate clause {idx}')
        clauses[idx] = set(clause)
        for lit in clauses[idx]:
            occurrences.setdefault(lit,set()).add(idx)

    def propagate(false, hints):
        if any(-x in false for x in false):
            return True
        for hint in hints:
            if hint <= 0:
                break
            free = clauses[hint]-false
            if not free:
                return True
            if len(free)==1:
                false.add(-free.pop())
        while True:
            previous = len(false)
            for row in clauses.values():
                free = row-false
                if not free:
                    return True
                if len(free)==1:
                    false.add(-free.pop())
            if len(false)==previous:
                return False

    with cnf.open() as f:
        for line in f:
            if line.startswith(('p', 'c')) or not line.strip():
                continue
            row = list(map(int,line.split()))
            if row[-1] != 0 or 0 in row[:-1]:
                raise ValueError('Expected one DIMACS clause per line')
            add(len(clauses)+1,row[:-1])
    rats=0
    with proof.open() as f:
        for line in f:
            fields = line.split()
            if not fields or fields[0]=='c':
                continue
            if fields[-1] != '0':
                raise ValueError('unterminated hint')
            if fields[1]=='d':
                for idx in map(int,fields[2:-1]):
                    for lit in clauses.pop(idx):
                        occurrences[lit].remove(idx)
                continue
            i = fields.index('0')
            clause = list(map(int,fields[1:i]))
            hints = list(map(int,fields[i+1:-1]))
            if not propagate(set(clause),hints):
                if not clause:
                    raise ValueError('Empty clause without a conflict')
                pivot=clause[0]
                for idx in occurrences.get(-pivot,()):
                    resolvent=(set(clause)-{pivot}) | (clauses[idx]-{-pivot})
                    if not propagate(resolvent,[]):
                        raise ValueError(f'Failed RAT at {fields[0]} against {idx}')
                rats+=1
            if not clause:
                return rats
            add(int(fields[0]),clause)
    raise ValueError('no contradiction')


def negative_control(tmp):
    cnf,proof = tmp/'sat.cnf',tmp/'bad.lrat'
    cnf.write_text('p cnf 1 1\n1 0\n')
    proof.write_text('2 0 1 0\n')
    p = subprocess.run([LRAT_CHECK_BIN,cnf,proof],text=True,capture_output=True)
    try:
        check_derivation(cnf,proof)
    except ValueError:
        return dict(checker_accepts=p.returncode==0 and checker_success(p.stdout+p.stderr),
                    strict_rejects=True,checker_sha=sha256_file(LRAT_CHECK_BIN))
    raise RuntimeError('invalid proof accepted')


def independent(ctx,nodes,ver,tag,tmp,archive=None):
    bid,units,ref,cubes,minimal = nodes[tag]
    rec = ver[tag]
    with tempfile.TemporaryDirectory(dir=tmp) as td:
        cnf,proof,drat = [Path(td)/x for x in ('leaf.cnf','leaf.lrat','leaf.drat')]
        write_cnf_for_node(ctx.q,ctx.Tc,ctx.core_rank,ctx.mode_perm,ctx.branch_specs[bid],
                           units,ref,cubes,cnf,minimal,rec.get('cnf_encoding'))
        if archive:
            subprocess.run(['zstd','-dq',archive,'-o',proof],check=True)
        else:
            p = subprocess.run([KISSAT_BIN,'--unsat','--vivifyeffort=250','--reduceint=500',
                                '--time=10',cnf,drat], capture_output=True, timeout=16)
            assert p.returncode==20
            for cmd in ([DRAT_TRIM_BIN,cnf,drat,'-L',proof],[LRAT_CHECK_BIN,cnf,proof]):
                p = subprocess.run(cmd,text=True,capture_output=True,timeout=60)
                assert p.returncode==0 and checker_success(p.stdout+p.stderr)
        if sha256_file(proof)!=rec['raw_lrat_sha256']:
            raise ValueError(f'{tag} proof digest mismatch')
        rats=check_derivation(cnf,proof)
        return dict(tag=tag,cnf_sha256=sha256_file(cnf),sha256=rec['raw_lrat_sha256'],independent=True,rat_steps=rats,encoding=rec.get('cnf_encoding'))


def run(a,tmp):
    ctx = load_or_build_target_context(TARGET,a.specs)
    result = dict(negative_control=negative_control(tmp), binary=sha256_file(a.binary), production=[])
    if result['negative_control']['checker_accepts']:
        raise RuntimeError('Invalid proof accepted. Run bash tools/ensure_frontier_checker.sh')
    run = tmp/'copy'
    run.mkdir()
    t = json.loads((a.source/'state.json').read_text())['targets'][TARGET]
    ver = load_jsonl_map(a.source/f'verified_{TARGET}.jsonl','branch_tag')
    edges = load_jsonl_map(a.source/f'recube_trees_{TARGET}.jsonl','parent_tag')
    audit,nodes = audit_tree(TARGET,t['n_base_branches'],ver,edges,t)
    assert audit['passed']
    if a.tags:
        tags = json.loads(a.tags.read_text())
        with ThreadPoolExecutor(16) as pool:
            result['regenerated'] = list(pool.map(lambda tag: independent(ctx,nodes,ver,tag,tmp),tags))

    # Keep one hard leaf outside the test so a partial campaign cannot be marked closed.
    sentinel = t['pending_specs'][0]
    t.update(verified_tags=[],new_verified_count=0,pending_specs=[],hard_timeout_specs=[sentinel],
             hard_timeout_count=1,total_conflicts=0,total_cpu_sec=0.,lrat_zst_bytes=0,recubed_count=0)
    state = dict(targets={TARGET:t},target_order=[TARGET])
    starts = [sentinel]
    cand = iter(k for k,r in ver.items() if not r['is_refutation'] and not r.get('cnf_encoding')
                and r['cpu_sec']<0.6 and r['conflicts']>0)
    for solver in ['kissat-unsat','cadical-unsat']:
        for encoding,flags in [(None,[]),(KG,['--kg3-tight']),(ENCODING,['--contraction-tight','symbolic']),
                               (AUTO_ENCODING,['--contraction-tight','auto'])]:
            t = state['targets'][TARGET]
            # Create synthetic parents below historically solved ordinary units.
            # Their children and coverage proof have to close each complete subtree.
            batch=[]
            for width in [1,2]:
                k = next(cand)
                bid,units,_,_,minimal = nodes[k]
                parent = dict(branch_tag=k,target_id=TARGET,branch_id=bid,cube_lits=units,
                              assume_minimal=minimal,rec_level=ver[k]['rec_level'])
                starts.append(parent)
                free = [x for x in range(1,40) if x not in map(abs,units)][:width]
                cubes = [[x if mask>>i & 1 else -x for i,x in enumerate(free)] for mask in range(2**width)]
                tags = [k+f'_R99_c{i:03}' for i in range(len(cubes))]
                ref = k+'_R99_ref'
                edge = dict(parent_tag=k,child_tags=tags,ref_tag=ref,cubes=cubes,n_cubes=len(cubes),
                            rec_level=parent['rec_level'],branch_id=bid)
                with (run/f'recube_trees_{TARGET}.jsonl').open('a') as f:
                    print(json.dumps(edge),file=f)
                batch.extend(dict(parent,branch_tag=tag,cube_lits=units+c,rec_level=parent['rec_level']+1)
                             for tag,c in zip(tags,cubes))
                batch.append(dict(parent,branch_tag=ref,is_refutation=True,refute_cubes=cubes,
                                  rec_level=parent['rec_level']+1))
            t['pending_specs']=batch
            (run/'state.json').write_text(json.dumps(state))
            p=subprocess.run([a.binary,'run','--targets',TARGET,'--run-dir',run,'--specs-cache-dir',a.specs,
                             '--tmp-dir',tmp/'scratch','--lrat-dir',tmp/'archive','--witness-dir',tmp/'witness',
                             '--solver',solver,'--retain-all-lrat','--max-lrat-archive-gb','0','--workers','16',
                             '--wall-budget','90','--max-raw-lrat-gb','0.2','--hard-timeout','20',
                             '--max-rec-level','0',*flags],text=True,capture_output=True,timeout=110)
            if p.returncode:
                raise RuntimeError((p.stdout+p.stderr)[-900:])
            state=json.loads((run/'state.json').read_text())
            new = load_jsonl_map(run/f'verified_{TARGET}.jsonl','branch_tag')
            for leaf in batch:
                rec = new[leaf['branch_tag']]
                assert rec.get('cnf_encoding')==(None if leaf.get('is_refutation') else encoding)
                assert rec['solver'].startswith(solver.split('-')[0]) and rec['lrat_zst_bytes']>0
            result['production'].append(dict(solver=solver,encoding=encoding,trees=[2,4],verified=len(batch)))
    edges = load_jsonl_map(run/f'recube_trees_{TARGET}.jsonl','parent_tag')
    report,nodes = audit_tree(TARGET,t['n_base_branches'],new,edges,state['targets'][TARGET],starts)
    assert report['passed'] and report['hard_timeouts']==1 and report['pending']==0
    files = sorted((tmp/'archive'/TARGET).glob('*.lrat.zst'))
    assert len(files)==len(new)==64
    def check(file):
        row, = replay_retained_lrat(ctx.q,ctx.Tc,ctx.core_rank,ctx.mode_perm,ctx.branch_specs,
                                    nodes,new,[file],str(tmp/'replay'))
        return independent(ctx,nodes,new,row['branch_tag'],tmp,file)
    with ThreadPoolExecutor(16) as pool:
        result['mixed_replay']=list(pool.map(check,files))
    result['trees']=report
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for key in ['binary','source','specs','out','tags']:
        p.add_argument('--'+key,type=Path,required=key!='tags')
    args=p.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT/'work') as name:
        evidence=run(args,Path(name))
        args.out.write_text(json.dumps(evidence,indent=2)+'\n')
        print(evidence['negative_control'],len(evidence['mixed_replay']))
