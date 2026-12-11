#!/usr/bin/env python3
"""Small, solver-independent regression tests for the symbolic F2 encoding."""
import itertools
from types import SimpleNamespace
import unittest

from contraction_tight import (
    CNFBuilder, directions, extra_clauses, auto_extra_clauses, nullspace, parity, rref, thresholds,
)
from structured_tensors import IntTensor


def satisfiable(clauses, assumptions=()):
    """Tiny DPLL checker for test fixtures only (not the production solver)."""
    def solve(cs):
        while True:
            if not cs:
                return True
            if any(not c for c in cs):
                return False
            unit = next((c[0] for c in cs if len(c) == 1), None)
            if unit is None:
                break
            cs = [tuple(x for x in c if x != -unit) for c in cs if unit not in c]
        v = cs[0][0]
        return solve(cs + [(v,)]) or solve(cs + [(-v,)])
    return solve(list(clauses) + [(x,) for x in assumptions])


class ContractionTests(unittest.TestCase):
    def test_directions(self):
        self.assertEqual(list(directions(3)), list(range(1, 8)))
        self.assertEqual(len(set(directions(6))), 63)
        self.assertEqual(len(set(directions(9))), 45)

    def test_nullspace(self):
        for rows in itertools.product(range(8), repeat=2):
            basis = nullspace(rows, 3)
            _, pivots = rref(rows, 3)
            self.assertEqual(len(basis), 3 - len(pivots))
            span = {0}
            for v in basis:
                self.assertNotIn(v, span)
                self.assertTrue(all((v & row).bit_count() % 2 == 0 for row in rows))
                span |= {v ^ w for w in span}
            self.assertEqual(span, {v for v in range(8)
                                   if all((v & row).bit_count() % 2 == 0 for row in rows)})

    def test_parity_and_thresholds(self):
        cnf = CNFBuilder()
        xs = [cnf.new_var() for _ in range(3)]
        one = cnf.new_var()
        cnf.add(one)
        p = parity(cnf, xs, -one)
        ts = thresholds(cnf, xs, 4, one)
        for bits in itertools.product((0, 1), repeat=3):
            units = [v if b else -v for v, b in zip(xs, bits)]
            expected = sum(bits) % 2
            self.assertTrue(satisfiable(cnf.clauses, units + [p if expected else -p]))
            self.assertFalse(satisfiable(cnf.clauses, units + [-p if expected else p]))
            for k, t in enumerate(ts):
                correct = t if sum(bits) >= k else -t
                self.assertTrue(satisfiable(cnf.clauses, units + [correct]))
                self.assertFalse(satisfiable(cnf.clauses, units + [-correct]))

    def test_tight_guard_and_valid_witness(self):
        # T = e0 x e0 x e0, with factor dimensions 1 x 2 x 2.
        tensor = IntTensor("tiny", (1, 2, 2), {(0, 0, 0): 1})
        cnf = CNFBuilder()
        a = [[cnf.new_var() for _ in range(2)]]
        b = [[cnf.new_var() for _ in range(2)] for _ in range(2)]
        c = [[cnf.new_var() for _ in range(2)] for _ in range(2)]
        enc = SimpleNamespace(q=2, rank=2, perm=(0, 1, 2), dims_abc=(1, 2, 2),
                              A_vars=a, B_vars=b, C_vars=c, cnf=cnf)
        extra = extra_clauses(enc, tensor)
        self.assertFalse(satisfiable(extra.clauses, [-a[0][0], -a[0][1]]))
        self.assertFalse(satisfiable(extra.clauses, [a[0][0], -a[0][1], b[1][0]]))
        self.assertFalse(satisfiable(extra.clauses, [a[0][0], -a[0][1], c[1][0]]))
        self.assertTrue(satisfiable(extra.clauses, [a[0][0], a[0][1], b[1][0]]))
        # A genuine non-minimal decomposition: first term equals T, second is zero.
        self.assertTrue(satisfiable(extra.clauses, [
            a[0][0], -a[0][1], b[0][0], -b[1][0], c[0][0], -c[1][0],
        ]))
        self.assertEqual(extra.clauses, extra_clauses(enc, tensor).clauses)
        auto = auto_extra_clauses(enc, tensor, {}, False)
        self.assertTrue(satisfiable(auto.clauses, [-a[0][0], a[0][1], b[0][1], -b[1][1], c[0][1], -c[1][1]]))
        self.assertFalse(satisfiable(auto.clauses, [-a[0][0], a[0][1], b[1][1]]))
        self.assertEqual(auto.clauses, auto_extra_clauses(enc, tensor, {}, False).clauses)


if __name__ == "__main__":
    unittest.main()
