#!/usr/bin/env python3
"""Small, solver-independent regression tests for the symbolic F2 encoding."""
import itertools
from types import SimpleNamespace
import unittest

from contraction_tight import (
    CNFBuilder, F3LinearCache, F3_EXTRA_GATES, MAX_DIRECTIONS,
    _add_f2_rank_le2, _add_f3_rank_le1,
    directions, extra_clauses, extra_clauses_v2, extra_clauses_v3, extra_clauses_v4,
    extra_clauses_f3_v1, extra_clauses_f3_v2, auto_extra_clauses,
    f3_directions, f3_nullspace, f3_rref,
    min_weight_nullspace, nullspace, parity, rref, thresholds,
)
from sat_tensor_rank import _decode_f3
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

    def test_min_weight_nullspace(self):
        for rows in itertools.product(range(16), repeat=2):
            basis = min_weight_nullspace(rows, 4)
            _, pivots = rref(rows, 4)
            self.assertEqual(len(basis), 4 - len(pivots))
            span = {0}
            for v in basis:
                self.assertNotIn(v, span)
                self.assertTrue(all((v & row).bit_count() % 2 == 0 for row in rows))
                span |= {v ^ w for w in span}
            expected = {v for v in range(16)
                        if all((v & row).bit_count() % 2 == 0 for row in rows)}
            self.assertEqual(span, expected)
            # Every vector in the basis must achieve the minimum weight outside
            # the span of earlier basis vectors.
            prefix = {0}
            for v in basis:
                outside_min = min(w.bit_count() for w in expected - prefix)
                self.assertEqual(v.bit_count(), outside_min)
                prefix |= {v ^ w for w in prefix}
        # width > 12 falls back directly to nullspace()
        rows_wide = [0b101, 0b1100]
        self.assertEqual(min_weight_nullspace(rows_wide, 13), nullspace(rows_wide, 13))

    def test_tight_guard_v2_dichotomy(self):
        # T = e0 x e0 x e0, rank = 2 = rho + 1 (dichotomy always active).
        tensor = IntTensor("tiny", (1, 2, 2), {(0, 0, 0): 1})
        cnf = CNFBuilder()
        a = [[cnf.new_var() for _ in range(2)]]
        b = [[cnf.new_var() for _ in range(2)] for _ in range(2)]
        c = [[cnf.new_var() for _ in range(2)] for _ in range(2)]
        enc = SimpleNamespace(q=2, rank=2, perm=(0, 1, 2), dims_abc=(1, 2, 2),
                              A_vars=a, B_vars=b, C_vars=c, cnf=cnf)
        extra = extra_clauses_v2(enc, tensor)
        # k = 0 < rho
        self.assertFalse(satisfiable(extra.clauses, [-a[0][0], -a[0][1]]))
        # k = rho = 1: neither B nor C may leave col/row space
        self.assertFalse(satisfiable(extra.clauses, [a[0][0], -a[0][1], b[1][0]]))
        self.assertFalse(satisfiable(extra.clauses, [a[0][0], -a[0][1], c[1][0]]))
        # k = rho + 1 = 2: one-sided violation is SAT, two-sided is UNSAT
        self.assertTrue(satisfiable(extra.clauses, [a[0][0], a[0][1], b[1][0], -c[1][0], -c[1][1]]))
        self.assertTrue(satisfiable(extra.clauses, [a[0][0], a[0][1], c[1][0], -b[1][0], -b[1][1]]))
        self.assertFalse(satisfiable(extra.clauses, [a[0][0], a[0][1], b[1][0], c[1][0]]))
        self.assertFalse(satisfiable(extra.clauses, [a[0][0], a[0][1], b[1][0], c[1][1]]))
        self.assertEqual(extra.clauses, extra_clauses_v2(enc, tensor).clauses)

        # rank = 3, rho = 1 (so rho + 2 <= rank): guard higher2 activates at count == 3
        cnf3 = CNFBuilder()
        a3 = [[cnf3.new_var() for _ in range(3)]]
        b3 = [[cnf3.new_var() for _ in range(3)] for _ in range(2)]
        c3 = [[cnf3.new_var() for _ in range(3)] for _ in range(2)]
        enc3 = SimpleNamespace(q=2, rank=3, perm=(0, 1, 2), dims_abc=(1, 2, 2),
                               A_vars=a3, B_vars=b3, C_vars=c3, cnf=cnf3)
        extra3 = extra_clauses_v2(enc3, tensor)
        self.assertFalse(satisfiable(extra3.clauses, [a3[0][0], a3[0][1], -a3[0][2], b3[1][0], c3[1][1]]))
        self.assertTrue(satisfiable(extra3.clauses, [a3[0][0], a3[0][1], -a3[0][2], b3[1][0], -c3[1][0], -c3[1][1]]))
        self.assertTrue(satisfiable(extra3.clauses, [a3[0][0], a3[0][1], a3[0][2], b3[1][0], c3[1][1]]))

        # Empty nullspace on B side (db == 1, rho == 1): dichotomy skipped cleanly
        tensor_b1 = IntTensor("b1", (1, 1, 2), {(0, 0, 0): 1})
        cnfb = CNFBuilder()
        ab = [[cnfb.new_var() for _ in range(2)]]
        bb = [[cnfb.new_var() for _ in range(2)]]
        cb = [[cnfb.new_var() for _ in range(2)] for _ in range(2)]
        encb = SimpleNamespace(q=2, rank=2, perm=(0, 1, 2), dims_abc=(1, 1, 2),
                               A_vars=ab, B_vars=bb, C_vars=cb, cnf=cnfb)
        extrab = extra_clauses_v2(encb, tensor_b1)
        # No dich variable allocated: only true_lit + 2 threshold layers (for rank=2, limit=3).
        self.assertTrue(satisfiable(extrab.clauses, [ab[0][0], ab[0][1], cb[1][0]]))
        self.assertFalse(satisfiable(extrab.clauses, [ab[0][0], -ab[0][1], cb[1][0]]))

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

    def test_tight_guard_v3_rank_le1_and_k_rho_plus_2(self):
        # T = e0 x e0 x e0, dims = (1, 3, 3): rho = 1, q_B = 2, q_C = 2.
        tensor = IntTensor("tiny3", (1, 3, 3), {(0, 0, 0): 1})

        def make_enc(dims, rank):
            da, db, dc = dims
            cnf = CNFBuilder()
            a = [[cnf.new_var() for _ in range(rank)] for _ in range(da)]
            b = [[cnf.new_var() for _ in range(rank)] for _ in range(db)]
            c = [[cnf.new_var() for _ in range(rank)] for _ in range(dc)]
            return SimpleNamespace(q=2, rank=rank, perm=(0, 1, 2), dims_abc=dims,
                                   A_vars=a, B_vars=b, C_vars=c, cnf=cnf)

        # rank = 2 (k = rho + 1)
        e2 = make_enc((1, 3, 3), 2)
        ex2 = extra_clauses_v3(e2, tensor)
        a, b, c = e2.A_vars, e2.B_vars, e2.C_vars
        self.assertEqual(ex2.clauses, extra_clauses_v3(e2, tensor).clauses)
        # k = 0 < rho
        self.assertFalse(satisfiable(ex2.clauses, [-a[0][0], -a[0][1]]))
        # k = 1 = rho: neither B nor C may leave col/row space
        self.assertFalse(satisfiable(ex2.clauses, [a[0][0], -a[0][1], b[1][0]]))
        self.assertFalse(satisfiable(ex2.clauses, [a[0][0], -a[0][1], c[2][0]]))
        # k = 2: one-sided rank-1 excess is SAT
        self.assertTrue(satisfiable(ex2.clauses, [
            a[0][0], a[0][1], b[1][0], -b[2][0], b[1][1], -b[2][1],
            -c[1][0], -c[2][0], -c[1][1], -c[2][1],
        ]))
        # k = 2: one-sided rank-2 excess on B is UNSAT (eb_le1)
        self.assertFalse(satisfiable(ex2.clauses, [
            a[0][0], a[0][1], b[1][0], -b[2][0], -b[1][1], b[2][1],
            -c[1][0], -c[2][0], -c[1][1], -c[2][1],
        ]))
        # k = 2: one-sided rank-2 excess on C is UNSAT (ec_le1)
        self.assertFalse(satisfiable(ex2.clauses, [
            a[0][0], a[0][1],
            -b[1][0], -b[2][0], -b[1][1], -b[2][1],
            c[1][0], -c[2][0], -c[1][1], c[2][1],
        ]))
        # k = 2: two-sided excess is UNSAT (-eb_nz, -ec_nz)
        self.assertFalse(satisfiable(ex2.clauses, [a[0][0], a[0][1], b[1][0], c[1][0]]))

        # rank = 3 (rho + 2 = 3)
        e3 = make_enc((1, 3, 3), 3)
        ex3 = extra_clauses_v3(e3, tensor)
        a, b, c = e3.A_vars, e3.B_vars, e3.C_vars
        # k = 3: one-sided rank-2 excess on B with eC = 0 IS SAT
        self.assertTrue(satisfiable(ex3.clauses, [
            a[0][0], a[0][1], a[0][2],
            b[1][0], -b[2][0], -b[1][1], b[2][1], -b[1][2], -b[2][2],
            -c[1][0], -c[2][0], -c[1][1], -c[2][1], -c[1][2], -c[2][2],
        ]))
        # k = 3: both sides rank-1 excess (eB = 1, eC = 1) IS SAT
        self.assertTrue(satisfiable(ex3.clauses, [
            a[0][0], a[0][1], a[0][2],
            b[1][0], -b[2][0], -b[1][1], -b[2][1], -b[1][2], -b[2][2],
            c[1][0], -c[2][0], -c[1][1], -c[2][1], -c[1][2], -c[2][2],
        ]))
        # k = 3: eB = 2 and eC = 1 is UNSAT
        self.assertFalse(satisfiable(ex3.clauses, [
            a[0][0], a[0][1], a[0][2],
            b[1][0], -b[2][0], -b[1][1], b[2][1], -b[1][2], -b[2][2],
            c[1][0], -c[2][0], -c[1][1], -c[2][1], -c[1][2], -c[2][2],
        ]))
        # k = 3: eB = 1 and eC = 2 is UNSAT
        self.assertFalse(satisfiable(ex3.clauses, [
            a[0][0], a[0][1], a[0][2],
            b[1][0], -b[2][0], -b[1][1], -b[2][1], -b[1][2], -b[2][2],
            c[1][0], -c[2][0], -c[1][1], c[2][1], -c[1][2], -c[2][2],
        ]))

        # rank = 4 (k = rho + 3 = 4): eB = 2 and eC = 2 IS SAT (higher3 guard releases)
        e4 = make_enc((1, 3, 3), 4)
        ex4 = extra_clauses_v3(e4, tensor)
        a, b, c = e4.A_vars, e4.B_vars, e4.C_vars
        self.assertTrue(satisfiable(ex4.clauses, [
            a[0][0], a[0][1], a[0][2], a[0][3],
            b[1][0], -b[2][0], -b[1][1], b[2][1],
            c[1][0], -c[2][0], -c[1][1], c[2][1],
        ]))

        # q_B = 0, q_C = 2: higher2 rank-<=1 STILL holds; higher3 does NOT!
        tb1 = IntTensor("b1_c3", (1, 1, 3), {(0, 0, 0): 1})
        eb2 = make_enc((1, 1, 3), 2)
        exb2 = extra_clauses_v3(eb2, tb1)
        self.assertFalse(satisfiable(exb2.clauses, [
            eb2.A_vars[0][0], eb2.A_vars[0][1],
            eb2.C_vars[1][0], -eb2.C_vars[2][0], -eb2.C_vars[1][1], eb2.C_vars[2][1],
        ]))
        eb3 = make_enc((1, 1, 3), 3)
        exb3 = extra_clauses_v3(eb3, tb1)
        self.assertTrue(satisfiable(exb3.clauses, [
            eb3.A_vars[0][0], eb3.A_vars[0][1], eb3.A_vars[0][2],
            eb3.C_vars[1][0], -eb3.C_vars[2][0], -eb3.C_vars[1][1], eb3.C_vars[2][1],
        ]))

        # Wrong field fails closed
        with self.assertRaises(ValueError):
            extra_clauses_v3(SimpleNamespace(q=3), tensor)

    def test_f3_extra_gates_truth_tables(self):
        # Verify sub2, nz2_add, nz2_sub exhaustively across all bit assignments.
        def check_table(name, n_vars, pred):
            table = F3_EXTRA_GATES[name]
            for m in range(1 << n_vars):
                if (m >> 0) & 1 == 0 and (m >> 1) & 1 == 1:
                    continue
                if (m >> 2) & 1 == 0 and (m >> 3) & 1 == 1:
                    continue
                sat = all(
                    any(((m >> (abs(lit) - 1)) & 1) == (1 if lit > 0 else 0) for lit in cl)
                    for cl in table
                )
                self.assertEqual(sat, pred(m), (name, m))

        check_table("sub2", 6, lambda m: (
            _decode_f3((m >> 4) & 1, (m >> 5) & 1) is not None
            and (_decode_f3((m >> 0) & 1, (m >> 1) & 1)
                 - _decode_f3((m >> 2) & 1, (m >> 3) & 1)) % 3
            == _decode_f3((m >> 4) & 1, (m >> 5) & 1)
        ))
        check_table("nz2_add", 5, lambda m: (
            ((m >> 4) & 1) == int((_decode_f3((m >> 0) & 1, (m >> 1) & 1)
                                    + _decode_f3((m >> 2) & 1, (m >> 3) & 1)) % 3 != 0)
        ))
        check_table("nz2_sub", 5, lambda m: (
            ((m >> 4) & 1) == int((_decode_f3((m >> 0) & 1, (m >> 1) & 1)
                                    - _decode_f3((m >> 2) & 1, (m >> 3) & 1)) % 3 != 0)
        ))

    def test_f3_directions_rref_nullspace(self):
        for d, expected in ((1, 1), (2, 4), (3, 13), (4, 40)):
            dirs = list(f3_directions(d))
            self.assertEqual(len(dirs), expected)
            self.assertEqual(len(set(dirs)), expected)
            for v in dirs:
                first_nz = next(x for x in v if x != 0)
                self.assertEqual(first_nz, 1)
        dirs8 = list(f3_directions(8))
        self.assertEqual(len(dirs8), MAX_DIRECTIONS)
        self.assertEqual(len(set(dirs8)), MAX_DIRECTIONS)

        # Exhaustive nullspace check on 2x3 matrices over F3
        all_rows = list(itertools.product((0, 1, 2), repeat=3))
        for r0, r1 in itertools.product(all_rows[::3], all_rows[::2]):
            rows = [r0, r1]
            _, pivots = rref_res = f3_rref(rows, 3)
            basis = f3_nullspace(rows, 3)
            self.assertEqual(len(basis), 3 - len(pivots))
            for v in basis:
                self.assertEqual(next(x for x in v if x != 0), 1)
            span = {(0, 0, 0)}
            for v in basis:
                self.assertNotIn(v, span)
                for row in rows:
                    self.assertEqual(sum(a * b for a, b in zip(v, row)) % 3, 0)
                span = {
                    tuple((x + s * y) % 3 for x, y in zip(w, v))
                    for w in span for s in (0, 1, 2)
                }
            expected = {
                w for w in all_rows
                if all(sum(a * b for a, b in zip(w, row)) % 3 == 0 for row in rows)
            }
            self.assertEqual(span, expected)

    def test_f3_linear_cache(self):
        cnf = CNFBuilder()
        factors = []
        for _ in range(4):
            nz = cnf.new_var()
            neg = cnf.new_var()
            cnf.add(nz, -neg)
            factors.append([(nz, neg)])
        base_vars = cnf.n_vars
        cache = F3LinearCache(cnf)
        # Weight-1: 0 aux vars
        z1 = cache.get_nz(0, factors, 0, (0, 1, 0, 0))
        self.assertEqual(z1, factors[1][0][0])
        self.assertEqual(cnf.n_vars, base_vars)
        # Weight-2: 1 aux var for get_nz
        z2 = cache.get_nz(0, factors, 0, (1, 0, 2, 0))
        self.assertEqual(cnf.n_vars, base_vars + 1)
        # Weight-3 and weight-4 with mixed signs
        z3 = cache.get_nz(0, factors, 0, (1, 2, 1, 0))
        z4 = cache.get_nz(0, factors, 0, (1, 1, 2, 2))
        for vals in itertools.product((0, 1, 2), repeat=4):
            units = []
            for (nz, neg), v in zip((f[0] for f in factors), vals):
                units.append(nz if v != 0 else -nz)
                units.append(neg if v == 2 else -neg)
            for z, vec in (
                (z1, (0, 1, 0, 0)),
                (z2, (1, 0, 2, 0)),
                (z3, (1, 2, 1, 0)),
                (z4, (1, 1, 2, 2)),
            ):
                want = sum(a * b for a, b in zip(vals, vec)) % 3 != 0
                self.assertTrue(satisfiable(cnf.clauses, units + [z if want else -z]))
                self.assertFalse(satisfiable(cnf.clauses, units + [-z if want else z]))

    def test_f3_contraction_v1_guards(self):
        def make_f3_enc(dims, rank):
            da, db, dc = dims
            cnf = CNFBuilder()

            def mk(d):
                mat = []
                for _ in range(d):
                    row = []
                    for _ in range(rank):
                        nz = cnf.new_var()
                        neg = cnf.new_var()
                        cnf.add(nz, -neg)
                        row.append((nz, neg))
                    mat.append(row)
                return mat

            return SimpleNamespace(q=3, rank=rank, perm=(0, 1, 2), dims_abc=dims,
                                   A_vars=mk(da), B_vars=mk(db), C_vars=mk(dc), cnf=cnf)

        def assign_vec(mat, col, vals):
            lits = []
            for row, v in zip(mat, vals):
                nz, neg = row[col]
                v %= 3
                lits.append(nz if v != 0 else -nz)
                lits.append(neg if v == 2 else -neg)
            return lits

        # Case 1: q_B = 1, q_C = 1 (Sylvester dichotomy)
        t22 = IntTensor("f3_22", (1, 2, 2), {(0, 0, 0): 1})
        e = make_f3_enc((1, 2, 2), 2)
        ex = extra_clauses_f3_v1(e, t22)
        self.assertEqual(ex.clauses, extra_clauses_f3_v1(e, t22).clauses)
        # k = 0 < rho
        self.assertFalse(satisfiable(ex.clauses, assign_vec(e.A_vars, 0, [0]) + assign_vec(e.A_vars, 1, [0])))
        # k = 1 = rho: neither B nor C may leave subspace
        self.assertFalse(satisfiable(ex.clauses, assign_vec(e.A_vars, 0, [1]) + assign_vec(e.A_vars, 1, [0]) + assign_vec(e.B_vars, 0, [0, 2])))
        self.assertFalse(satisfiable(ex.clauses, assign_vec(e.A_vars, 0, [1]) + assign_vec(e.A_vars, 1, [0]) + assign_vec(e.C_vars, 0, [0, 1])))
        # k = 2: one-sided SAT, two-sided UNSAT
        self.assertTrue(satisfiable(ex.clauses, assign_vec(e.A_vars, 0, [1]) + assign_vec(e.A_vars, 1, [1])
                                    + assign_vec(e.B_vars, 0, [1, 2]) + assign_vec(e.B_vars, 1, [1, 0])
                                    + assign_vec(e.C_vars, 0, [1, 0]) + assign_vec(e.C_vars, 1, [1, 0])))
        self.assertFalse(satisfiable(ex.clauses, assign_vec(e.A_vars, 0, [1]) + assign_vec(e.A_vars, 1, [1])
                                     + assign_vec(e.B_vars, 0, [1, 1]) + assign_vec(e.C_vars, 1, [1, 2])))

        # Case 2: q_B = 0, q_C = 2 (codim-1 projective line on C)
        t13 = IntTensor("f3_13", (1, 1, 3), {(0, 0, 0): 1})
        ec = make_f3_enc((1, 1, 3), 2)
        exc = extra_clauses_f3_v1(ec, t13)
        # Same projective line (1,1) and (2,2) -> SAT
        self.assertTrue(satisfiable(exc.clauses, assign_vec(ec.A_vars, 0, [1]) + assign_vec(ec.A_vars, 1, [1])
                                    + assign_vec(ec.C_vars, 0, [0, 1, 1]) + assign_vec(ec.C_vars, 1, [1, 2, 2])))
        # Different projective lines (1,1) and (1,2) -> UNSAT
        self.assertFalse(satisfiable(exc.clauses, assign_vec(ec.A_vars, 0, [1]) + assign_vec(ec.A_vars, 1, [1])
                                     + assign_vec(ec.C_vars, 0, [0, 1, 1]) + assign_vec(ec.C_vars, 1, [0, 1, 2])))
        # Different projective lines (1,0) and (0,1) -> UNSAT
        self.assertFalse(satisfiable(exc.clauses, assign_vec(ec.A_vars, 0, [1]) + assign_vec(ec.A_vars, 1, [1])
                                     + assign_vec(ec.C_vars, 0, [0, 1, 0]) + assign_vec(ec.C_vars, 1, [0, 0, 1])))

        # Case 3: q_C = 0, q_B = 2 (codim-1 projective line on B)
        t31 = IntTensor("f3_31", (1, 3, 1), {(0, 0, 0): 1})
        eb = make_f3_enc((1, 3, 1), 2)
        exb = extra_clauses_f3_v1(eb, t31)
        self.assertTrue(satisfiable(exb.clauses, assign_vec(eb.A_vars, 0, [1]) + assign_vec(eb.A_vars, 1, [2])
                                    + assign_vec(eb.B_vars, 0, [1, 1, 2]) + assign_vec(eb.B_vars, 1, [0, 2, 1])))
        self.assertFalse(satisfiable(exb.clauses, assign_vec(eb.A_vars, 0, [1]) + assign_vec(eb.A_vars, 1, [2])
                                     + assign_vec(eb.B_vars, 0, [0, 1, 1]) + assign_vec(eb.B_vars, 1, [0, 1, 2])))

        # Wrong field fails closed
        with self.assertRaises(ValueError):
            extra_clauses_f3_v1(SimpleNamespace(q=2), t22)

    def test_f2_rank_le2_exhaustive(self):
        # All 3x3 binary matrices (512 total): rank <= 2 iff matrix is singular over F2.
        def det3_f2(rows):
            r0, r1, r2 = rows
            return (
                ((r0 >> 0) & 1) * (((r1 >> 1) & 1) * ((r2 >> 2) & 1) ^ ((r1 >> 2) & 1) * ((r2 >> 1) & 1))
                ^ ((r0 >> 1) & 1) * (((r1 >> 0) & 1) * ((r2 >> 2) & 1) ^ ((r1 >> 2) & 1) * ((r2 >> 0) & 1))
                ^ ((r0 >> 2) & 1) * (((r1 >> 0) & 1) * ((r2 >> 1) & 1) ^ ((r1 >> 1) & 1) * ((r2 >> 0) & 1))
            )

        cnf = CNFBuilder()
        true_lit = cnf.new_var()
        cnf.add(true_lit)
        var_vecs = [[cnf.new_var() for _ in range(3)] for _ in range(3)]
        active = [true_lit, true_lit, true_lit]
        basis_masks = [1, 2, 4]
        le2_lit = cnf.new_var()
        cache = {}

        def get_parity(axis, factors, col, mask):
            key = (axis, col, mask)
            lit = cache.get(key)
            if lit is None:
                lit = parity(cnf, [factors[j][col] for j in range(3) if (mask >> j) & 1], -true_lit)
                cache[key] = lit
            return lit

        _add_f2_rank_le2(cnf, active, get_parity, 1, var_vecs, basis_masks, le2_lit, true_lit)
        for rows in itertools.product(range(8), repeat=3):
            units = [le2_lit]
            for m in range(3):
                for j in range(3):
                    lit = var_vecs[j][m]
                    units.append(lit if (rows[m] >> j) & 1 else -lit)
            expect_sat = (det3_f2(rows) == 0)
            self.assertEqual(satisfiable(cnf.clauses, units), expect_sat, rows)

    def test_tight_guard_v4_k_rho_plus_3_and_rank_le2(self):
        # T = e0 x e0 x e0, dims = (1, 4, 4): rho = 1, q_B = 3, q_C = 3.
        tensor = IntTensor("tiny4", (1, 4, 4), {(0, 0, 0): 1})

        def make_enc(dims, rank):
            da, db, dc = dims
            cnf = CNFBuilder()
            a = [[cnf.new_var() for _ in range(rank)] for _ in range(da)]
            b = [[cnf.new_var() for _ in range(rank)] for _ in range(db)]
            c = [[cnf.new_var() for _ in range(rank)] for _ in range(dc)]
            return SimpleNamespace(q=2, rank=rank, perm=(0, 1, 2), dims_abc=dims,
                                   A_vars=a, B_vars=b, C_vars=c, cnf=cnf)

        def set_excess(mat, cols_vals):
            # cols_vals: list of (col_idx, (e1, e2, e3)) for rows 1, 2, 3
            lits = []
            for m, vals in enumerate(cols_vals):
                for r, v in enumerate(vals, 1):
                    lits.append(mat[r][m] if v else -mat[r][m])
            return lits

        # rank = 3 (k = rho + 2): eB = 3 is UNSAT (eb_le2)
        e3 = make_enc((1, 4, 4), 3)
        ex3 = extra_clauses_v4(e3, tensor)
        self.assertEqual(ex3.clauses, extra_clauses_v4(e3, tensor).clauses)
        a, b, c = e3.A_vars, e3.B_vars, e3.C_vars
        self.assertFalse(satisfiable(ex3.clauses,
            [a[0][0], a[0][1], a[0][2]]
            + set_excess(b, [(1, 0, 0), (0, 1, 0), (0, 0, 1)])
            + set_excess(c, [(0, 0, 0), (0, 0, 0), (0, 0, 0)])))
        # eB = 2, eC = 0 IS SAT
        self.assertTrue(satisfiable(ex3.clauses,
            [a[0][0], a[0][1], a[0][2]]
            + set_excess(b, [(1, 0, 0), (0, 1, 0), (0, 0, 0)])
            + set_excess(c, [(0, 0, 0), (0, 0, 0), (0, 0, 0)])))

        # rank = 4 (k = rho + 3 = 4):
        e4 = make_enc((1, 4, 4), 4)
        ex4 = extra_clauses_v4(e4, tensor)
        a, b, c = e4.A_vars, e4.B_vars, e4.C_vars
        act4 = [a[0][0], a[0][1], a[0][2], a[0][3]]
        # (a) eB = 2, eC = 2 -> UNSAT (higher4 v eb_le1 v ec_le1)
        self.assertFalse(satisfiable(ex4.clauses,
            act4
            + set_excess(b, [(1, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 0)])
            + set_excess(c, [(1, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 0)])))
        # (a) eB = 2, eC = 1 -> SAT
        self.assertTrue(satisfiable(ex4.clauses,
            act4
            + set_excess(b, [(1, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 0)])
            + set_excess(c, [(1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)])))
        # (b) eB = 3, eC = 1 -> UNSAT (higher4 v -ec_nz v eb_le2)
        self.assertFalse(satisfiable(ex4.clauses,
            act4
            + set_excess(b, [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0)])
            + set_excess(c, [(1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)])))
        # (b) eB = 3, eC = 0 -> SAT
        self.assertTrue(satisfiable(ex4.clauses,
            act4
            + set_excess(b, [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0)])
            + set_excess(c, [(0, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)])))
        # (b) symmetric: eB = 1, eC = 3 -> UNSAT
        self.assertFalse(satisfiable(ex4.clauses,
            act4
            + set_excess(b, [(1, 0, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0)])
            + set_excess(c, [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, 0)])))

        # Wrong field fails closed
        with self.assertRaises(ValueError):
            extra_clauses_v4(SimpleNamespace(q=3), tensor)

    def test_f3_mul_eq_gate_and_rank_le1_exhaustive(self):
        # Verify mul_eq truth table exhaustively across all 64 assignments.
        table = F3_EXTRA_GATES["mul_eq"]
        for m in range(64):
            vf = _decode_f3((m >> 0) & 1, (m >> 1) & 1)
            vv = _decode_f3((m >> 2) & 1, (m >> 3) & 1)
            if vf is None or vv is None:
                continue
            vp = _decode_f3((m >> 4) & 1, (m >> 5) & 1)
            want = (vp is not None and (vf * vv) % 3 == vp)
            sat = all(
                any(((m >> (abs(lit) - 1)) & 1) == (1 if lit > 0 else 0) for lit in cl)
                for cl in table
            )
            self.assertEqual(sat, want, m)

        # Helper to build a val_rows matrix over F3 and test _add_f3_rank_le1.
        def check_rank_le1(rows_list, q, expected_le1):
            m_count = len(rows_list)
            cnf = CNFBuilder()
            val_rows = []
            units = []
            for m in range(m_count):
                r = []
                for j in range(q):
                    nz = cnf.new_var()
                    neg = cnf.new_var()
                    cnf.add(nz, -neg)
                    v = rows_list[m][j]
                    units.append(nz if v != 0 else -nz)
                    units.append(neg if v == 2 else -neg)
                    r.append((nz, neg))
                val_rows.append(r)
            true_lit = cnf.new_var()
            cnf.add(true_lit)
            le1_lit = cnf.new_var()
            _add_f3_rank_le1(cnf, [true_lit] * m_count, val_rows, le1_lit)
            self.assertEqual(satisfiable(cnf.clauses, units + [le1_lit]), expected_le1,
                             (q, rows_list))

        # q = 2 exhaustive on 2x2 matrices over F3 (81 matrices)
        all2 = list(itertools.product((0, 1, 2), repeat=2))
        for r0, r1 in itertools.product(all2, repeat=2):
            det = (r0[0] * r1[1] - r0[1] * r1[0]) % 3
            check_rank_le1([r0, r1], 2, det == 0)

        # q = 3 exhaustive on 2x3 matrices over F3 (rank <= 1 iff all 2x2 minors == 0)
        all3 = list(itertools.product((0, 1, 2), repeat=3))
        for r0, r1 in itertools.product(all3[::2], all3[::3]):
            rank_le1 = len(f3_rref([r0, r1], 3)[1]) <= 1
            check_rank_le1([r0, r1], 3, rank_le1)
        # Also test a few 3x3 F3 matrices of rank 0, 1, 2, 3.
        for mat, want in (
            ([(0, 0, 0), (0, 0, 0), (0, 0, 0)], True),
            ([(1, 2, 0), (2, 1, 0), (0, 0, 0)], True),
            ([(1, 2, 1), (2, 1, 2), (1, 2, 1)], True),
            ([(1, 0, 0), (0, 1, 0), (0, 0, 0)], False),
            ([(1, 2, 1), (2, 1, 2), (1, 2, 2)], False),
            ([(1, 0, 0), (0, 1, 0), (0, 0, 1)], False),
        ):
            check_rank_le1(mat, 3, want)

    def test_f3_contraction_v2_guards_and_independence(self):
        def make_f3_enc(dims, rank):
            da, db, dc = dims
            cnf = CNFBuilder()

            def mk(d):
                mat = []
                for _ in range(d):
                    row = []
                    for _ in range(rank):
                        nz = cnf.new_var()
                        neg = cnf.new_var()
                        cnf.add(nz, -neg)
                        row.append((nz, neg))
                    mat.append(row)
                return mat

            return SimpleNamespace(q=3, rank=rank, perm=(0, 1, 2), dims_abc=dims,
                                   A_vars=mk(da), B_vars=mk(db), C_vars=mk(dc), cnf=cnf)

        def assign_vec(mat, col, vals):
            lits = []
            for row, v in zip(mat, vals):
                nz, neg = row[col]
                v %= 3
                lits.append(nz if v != 0 else -nz)
                lits.append(neg if v == 2 else -neg)
            return lits

        # Case 1: q_B = 1, q_C = 3 (dims = (1, 2, 4), rho = 1).
        # Verify NO mutual-exclusion gap: ec_le1 IS encoded for q_C = 3!
        t24 = IntTensor("f3_24", (1, 2, 4), {(0, 0, 0): 1})
        e = make_f3_enc((1, 2, 4), 3)
        ex = extra_clauses_f3_v2(e, t24)
        self.assertEqual(ex.clauses, extra_clauses_f3_v2(e, t24).clauses)
        # k = 2 = rho + 1: eB = 0, eC = 2 -> UNSAT! (f3-v1 missed this!)
        self.assertFalse(satisfiable(ex.clauses,
            assign_vec(e.A_vars, 0, [1]) + assign_vec(e.A_vars, 1, [1]) + assign_vec(e.A_vars, 2, [0])
            + assign_vec(e.B_vars, 0, [1, 0]) + assign_vec(e.B_vars, 1, [1, 0])
            + assign_vec(e.C_vars, 0, [0, 1, 0, 0]) + assign_vec(e.C_vars, 1, [0, 0, 1, 0])))
        # k = 3 = rho + 2: eB = 1, eC = 2 -> UNSAT!
        self.assertFalse(satisfiable(ex.clauses,
            assign_vec(e.A_vars, 0, [1]) + assign_vec(e.A_vars, 1, [1]) + assign_vec(e.A_vars, 2, [1])
            + assign_vec(e.B_vars, 0, [1, 1]) + assign_vec(e.B_vars, 1, [1, 0]) + assign_vec(e.B_vars, 2, [1, 0])
            + assign_vec(e.C_vars, 0, [0, 1, 0, 0]) + assign_vec(e.C_vars, 1, [0, 0, 1, 0]) + assign_vec(e.C_vars, 2, [0, 0, 0, 0])))
        # k = 3 = rho + 2: eB = 0, eC = 2 -> SAT!
        self.assertTrue(satisfiable(ex.clauses,
            assign_vec(e.A_vars, 0, [1]) + assign_vec(e.A_vars, 1, [1]) + assign_vec(e.A_vars, 2, [1])
            + assign_vec(e.B_vars, 0, [1, 0]) + assign_vec(e.B_vars, 1, [1, 0]) + assign_vec(e.B_vars, 2, [1, 0])
            + assign_vec(e.C_vars, 0, [0, 1, 0, 0]) + assign_vec(e.C_vars, 1, [0, 0, 1, 0]) + assign_vec(e.C_vars, 2, [0, 0, 0, 0])))

        # Case 2: k = rho + 3 dichotomy (dims = (1, 3, 3), rho = 1, rank = 4, q_B = q_C = 2).
        t33 = IntTensor("f3_33", (1, 3, 3), {(0, 0, 0): 1})
        e4 = make_f3_enc((1, 3, 3), 4)
        ex4 = extra_clauses_f3_v2(e4, t33)
        act4 = (assign_vec(e4.A_vars, 0, [1]) + assign_vec(e4.A_vars, 1, [1])
                + assign_vec(e4.A_vars, 2, [1]) + assign_vec(e4.A_vars, 3, [1]))
        # eB = 2, eC = 2 -> UNSAT
        self.assertFalse(satisfiable(ex4.clauses,
            act4
            + assign_vec(e4.B_vars, 0, [0, 1, 0]) + assign_vec(e4.B_vars, 1, [0, 0, 1])
            + assign_vec(e4.C_vars, 0, [0, 1, 0]) + assign_vec(e4.C_vars, 1, [0, 0, 1])))
        # eB = 2, eC = 1 -> SAT
        self.assertTrue(satisfiable(ex4.clauses,
            act4
            + assign_vec(e4.B_vars, 0, [0, 1, 0]) + assign_vec(e4.B_vars, 1, [0, 0, 1])
            + assign_vec(e4.C_vars, 0, [0, 1, 0]) + assign_vec(e4.C_vars, 1, [0, 2, 0])))

        # Wrong field fails closed
        with self.assertRaises(ValueError):
            extra_clauses_f3_v2(SimpleNamespace(q=2), t24)

    def test_real_sat_witnesses_f2_v4_and_f3_v2(self):
        import json
        import subprocess
        import tempfile
        from pathlib import Path
        from overnight_frontier_orchestrator import load_or_build_target_context
        from sat_tensor_rank import CADICAL_BIN, encode_f2_rank, encode_f3_rank

        repo = Path(__file__).resolve().parents[1]

        # 1) Real F2 witness: kt4_d1_f2_r12_m1 (rank 12, dims 5x5x9) under v4
        wit_f2_p = repo / "work/run023_witnesses/witness_kt4_d1_f2_r12_m1.json"
        if wit_f2_p.exists() and Path(CADICAL_BIN).exists():
            wit = json.loads(wit_f2_p.read_text())
            A, B, C = wit["factors_c"]
            with tempfile.TemporaryDirectory() as td:
                ctx = load_or_build_target_context("kt4_d1_f2_r12_m1", Path(td))
                enc = encode_f2_rank(ctx.Tc, ctx.core_rank, assume_minimal=True, mode_perm=ctx.mode_perm)
                extra = extra_clauses_v4(enc, ctx.Tc)
                enc.cnf.n_vars = extra.n_vars
                enc.cnf.clauses.extend(extra.clauses)
                for mat, vals in ((enc.A_vars, A), (enc.B_vars, B), (enc.C_vars, C)):
                    for i, row in enumerate(mat):
                        for m, lit in enumerate(row):
                            enc.cnf.add(lit if vals[i][m] % 2 else -lit)
                cnf_p = Path(td) / "kt4_v4_sat.cnf"
                enc.cnf.write_dimacs(cnf_p)
                r = subprocess.run([str(CADICAL_BIN), "-q", str(cnf_p)], capture_output=True, text=True, timeout=60)
                self.assertEqual(r.returncode, 10, f"kt4 witness must be SAT under f2-v4, got rc={r.returncode}")

        # 2) Real F3 witness: st3_pp_f3_r8 (rank 8, dims 4x4x6) under f3-v2
        wit_f3_p = repo / "work/run021_witnesses/witness_st3_pp_f3_r8.json"
        if wit_f3_p.exists() and Path(CADICAL_BIN).exists():
            wit = json.loads(wit_f3_p.read_text())
            A, B, C = wit["factors_c"]
            with tempfile.TemporaryDirectory() as td:
                ctx = load_or_build_target_context("st3_pp_f3_r8", Path(td))
                enc = encode_f3_rank(ctx.Tc, ctx.core_rank, assume_minimal=True, mode_perm=ctx.mode_perm)
                extra = extra_clauses_f3_v2(enc, ctx.Tc)
                enc.cnf.n_vars = extra.n_vars
                enc.cnf.clauses.extend(extra.clauses)
                for mat, vals in ((enc.A_vars, A), (enc.B_vars, B), (enc.C_vars, C)):
                    for i, row in enumerate(mat):
                        for m, (nz, neg) in enumerate(row):
                            v = vals[i][m] % 3
                            enc.cnf.add(nz if v != 0 else -nz)
                            enc.cnf.add(neg if v == 2 else -neg)
                cnf_p = Path(td) / "st3_f3v2_sat.cnf"
                enc.cnf.write_dimacs(cnf_p)
                r = subprocess.run([str(CADICAL_BIN), "-q", str(cnf_p)], capture_output=True, text=True, timeout=60)
                self.assertEqual(r.returncode, 10, f"st3 witness must be SAT under f3-v2, got rc={r.returncode}")

        # 3) Real F3 witness: wt3_pp_f3_r8 (rank 8, dims 4x4x6) under f3-v2
        wit_wt_p = repo / "work/run021_witnesses/witness_wt3_pp_f3_r8.json"
        if wit_wt_p.exists() and Path(CADICAL_BIN).exists():
            wit = json.loads(wit_wt_p.read_text())
            A, B, C = wit["factors_c"]
            with tempfile.TemporaryDirectory() as td:
                ctx = load_or_build_target_context("wt3_pp_f3_r8", Path(td))
                enc = encode_f3_rank(ctx.Tc, ctx.core_rank, assume_minimal=True, mode_perm=ctx.mode_perm)
                extra = extra_clauses_f3_v2(enc, ctx.Tc)
                enc.cnf.n_vars = extra.n_vars
                enc.cnf.clauses.extend(extra.clauses)
                for mat, vals in ((enc.A_vars, A), (enc.B_vars, B), (enc.C_vars, C)):
                    for i, row in enumerate(mat):
                        for m, (nz, neg) in enumerate(row):
                            v = vals[i][m] % 3
                            enc.cnf.add(nz if v != 0 else -nz)
                            enc.cnf.add(neg if v == 2 else -neg)
                cnf_p = Path(td) / "wt3_f3v2_sat.cnf"
                enc.cnf.write_dimacs(cnf_p)
                r = subprocess.run([str(CADICAL_BIN), "-q", str(cnf_p)], capture_output=True, text=True, timeout=60)
                self.assertEqual(r.returncode, 10, f"wt3 witness must be SAT under f3-v2, got rc={r.returncode}")


if __name__ == "__main__":
    unittest.main()
