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
