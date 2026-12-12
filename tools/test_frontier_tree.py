import json
import tempfile
import unittest
from pathlib import Path

from verify_target_closure import audit_tree, load_jsonl_map


class TreeTests(unittest.TestCase):
    def test_bad_edges_and_records(self):
        tag = 't_b000'
        split = dict(child_tags=['a','b'], ref_tag='r', n_cubes=2, cubes=[[1],[-1]])
        records = {t:dict(raw_lrat_sha256='0'*64, is_refutation=t=='r') for t in 'abr'}

        def passes(edge=split, proofs=records, **state):
            return audit_tree('t', 1, proofs, {tag:edge},state)[0]['passed']

        self.assertTrue(passes())
        for patch in [dict(child_tags=['a',tag]),dict(child_tags=['a','a']),dict(ref_tag='b'),
                      dict(n_cubes=1), dict(cubes=[[0],[1]]), dict(cubes=None)]:
            self.assertFalse(passes(dict(split,**patch)))
        self.assertFalse(passes(proofs=dict(records,a=dict(records['a'],cnf_encoding='unknown'))))
        self.assertFalse(passes(proofs=dict(records,r=dict(records['r'],is_refutation=False))))
        self.assertFalse(passes(pending_specs=[dict(branch_tag='a')]))
        self.assertFalse(audit_tree('t',0,{},{},{})[0]['passed'])

    def test_duplicate_rows(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td)/'records'
            p.write_text((json.dumps(dict(branch_tag='a'))+'\n')*2)
            with self.assertRaises(ValueError):
                load_jsonl_map(p,'branch_tag')

    def test_partial_initial_split_journal_is_reused(self):
        from overnight_frontier_orchestrator import initialize_target_state
        from types import SimpleNamespace
        from structured_tensors import IntTensor
        from unittest.mock import patch
        ctx = SimpleNamespace(target_id='tiny',q=2,core_rank=2,peel_cost=0,
                              implied_full_lb_if_unsat=3,default_assume_minimal=True,
                              Tc=IntTensor('tiny',(1,2,2),{(0,0,0):1}),mode_perm=(0,1,2),
                              branch_specs=[{},{}],aut_meta={})
        with tempfile.TemporaryDirectory() as td, patch(
            'overnight_frontier_orchestrator.generate_march_cubes',return_value=(True,[[1],[-1]])
        ) as march:
            folder=Path(td)
            first=initialize_target_state('tiny',ctx,folder,folder)
            log=folder/'recube_trees_tiny.jsonl'
            full=log.read_bytes()
            log.write_bytes(full.splitlines(keepends=True)[0])
            self.assertEqual(initialize_target_state('tiny',ctx,folder,folder),first)
            self.assertEqual(log.read_bytes(),full)
            self.assertEqual(initialize_target_state('tiny',ctx,folder,folder),first)
            self.assertEqual(march.call_count,3)
            log.write_bytes(full[:-1])
            with self.assertRaises(ValueError):
                initialize_target_state('tiny',ctx,folder,folder)
