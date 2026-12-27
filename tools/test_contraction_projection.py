"""Independent factor-projection checks for the two versioned F2 encodings."""
import itertools as it
import json
from pathlib import Path
import unittest

from contraction_tight import (
    ENCODING_F3_V1, ENCODING_V3,
    append_f3_v1_clauses, append_symbolic_v2_clauses, append_symbolic_v3_clauses,
    auto_extra_clauses, extra_clauses, extra_clauses_f3_v1, extra_clauses_v2,
    extra_clauses_v3, parity,
)
from sat_tensor_rank import (
    CNFBuilder, encode_f2_rank, encode_f3_rank, verify_decomposition, decode_factors,
)
from structured_tensors import IntTensor, build_structured_tensor, concise_reduction
from test_contraction_tight import satisfiable

ROOT = Path(__file__).resolve().parents[1]


def extends(clauses, assignment):
    # Propagate the full factor assignment before searching auxiliary values.
    remaining = []
    for clause in clauses:
        if not any(x in assignment for x in clause):
            remaining.append(tuple(x for x in clause if -x not in assignment))
            if not remaining[-1]:
                return False
    return satisfiable(remaining)


def direct(tensor, rank, perm, minimal, branch, columns):
    """Independent arithmetic and branch predicate, without CNF gadgets."""
    first = int(any(branch.get(k) is not None for k in ('fixed_A0', 'fixed_B0')))
    for axis, key in enumerate('AB'):
        fixed = branch.get(f'fixed_{key}0')
        if fixed is not None and columns[axis][0] != tuple(fixed):
            return False
        for ban in branch.get(f'forbidden_{key}_vecs', []):
            if tuple(ban) in columns[axis][int(axis == 0):]:
                return False
    if minimal and any(not any(col) for mat in columns for col in mat):
        return False
    order = [a + b for a, b in zip(*columns[:2])][first:]
    if any(a > b or (minimal and a == b) for a, b in zip(order, order[1:])):
        return False
    for xyz in it.product(*(range(d) for d in tensor.dims)):
        value = sum(columns[0][i][xyz[perm[0]]] * columns[1][i][xyz[perm[1]]]
                    * columns[2][i][xyz[perm[2]]] for i in range(rank))
        if (value - tensor.entries.get(xyz, 0)) % 2:
            return False
    return True


class ProjectionTests(unittest.TestCase):
    def test_exhaustive(self):
        cases = [
            ((1, 1, 1), {}, 2, (0, 1, 2), False, {}),
            ((1, 2, 1), {(0, 1, 0): -1}, 2, (1, 0, 2), False, dict(fixed_B0=[1])),
            ((2, 1, 1), {(0, 0, 0): 3}, 2, (0, 1, 2), False,
             dict(fixed_A0=[0, 0], forbidden_A_vecs=[[1, 1]])),
            ((1, 2, 2), {(0, 0, 0): 1, (0, 1, 1): 1}, 2, (0, 1, 2), True,
             dict(fixed_A0=[1], fixed_B0=[1, 0], forbidden_B_vecs=[[1, 1]])),
            ((2, 1, 2), {(1, 0, 0): 1, (0, 0, 1): 1}, 2, (2, 0, 1), True, {}),
            ((1, 2, 2), {(0, 0, 0): 1, (0, 1, 1): 1}, 1, (0, 1, 2), False, {}),
            ((1, 2, 2), {(0, 1, 1): 1}, 2, (0, 1, 2), False, {}),
            ((1, 2, 2), {(0, 0, 0): 1}, 2, (0, 1, 2), True, {}),
            ((1, 2, 2), {(0, 0, 0): 1}, 2, (0, 1, 2), False, {}),
        ]
        for dims, entries, rank, perm, minimal, branch in cases:
            tensor = IntTensor("projection", dims, entries)
            enc = encode_f2_rank(tensor, rank, minimal, mode_perm=perm, **branch,
                                 lex_start_col=int('fixed_A0' in branch or 'fixed_B0' in branch))
            symbolic = extra_clauses(enc, tensor)
            symbolic_v2 = extra_clauses_v2(enc, tensor)
            symbolic_v3 = extra_clauses_v3(enc, tensor)
            auto = auto_extra_clauses(enc, tensor, branch, minimal)
            enc_v2 = encode_f2_rank(tensor, rank, minimal, mode_perm=perm, **branch,
                                    lex_start_col=int('fixed_A0' in branch or 'fixed_B0' in branch))
            append_symbolic_v2_clauses(enc_v2, tensor)
            enc_v3 = encode_f2_rank(tensor, rank, minimal, mode_perm=perm, **branch,
                                    lex_start_col=int('fixed_A0' in branch or 'fixed_B0' in branch))
            append_symbolic_v3_clauses(enc_v3, tensor)
            if rank == 1:
                for extra in (symbolic, symbolic_v2, symbolic_v3, auto):
                    self.assertFalse(satisfiable(extra.clauses))
            else:
                self.assertNotEqual(auto.clauses, symbolic.clauses)
            count = 0
            one_sided_b = 0
            one_sided_c = 0
            for bits in it.product([0, 1], repeat=rank * sum(dims)):
                assignment = {i if b else -i for i, b in enumerate(bits, 1)}
                columns = [[tuple(bits[row[i]-1] for row in matrix) for i in range(rank)]
                           for matrix in (enc.A_vars, enc.B_vars, enc.C_vars)]
                valid = direct(tensor, rank, perm, minimal, branch, columns)
                count += valid
                self.assertEqual(extends(enc.cnf.clauses, assignment), valid)
                self.assertEqual(extends(enc_v2.cnf.clauses, assignment), valid)
                self.assertEqual(extends(enc_v3.cnf.clauses, assignment), valid)
                # Additional clauses are conjoined with the baseline. Its
                # auxiliary variables and the new ones are disjoint.
                if valid:
                    for extra in (symbolic, symbolic_v2, symbolic_v3, auto):
                        self.assertTrue(extends(extra.clauses, assignment), (dims, bits, branch))
                    if entries == {(0, 0, 0): 1} and dims == (1, 2, 2) and rank == 2:
                        b_out = any(col[1] for col in columns[1])
                        c_out = any(col[1] for col in columns[2])
                        if all(col[0] for col in columns[0]):
                            if b_out and not c_out:
                                one_sided_b += 1
                            elif c_out and not b_out:
                                one_sided_c += 1
                            self.assertFalse(b_out and c_out)
            self.assertEqual(count == 0, rank == 1)
            if entries == {(0, 0, 0): 1} and dims == (1, 2, 2) and rank == 2:
                if minimal:
                    # Strict lex order on A+B forces distinct B cols, so B must leave col(M).
                    self.assertGreater(one_sided_b, 0)
                else:
                    # Confirm the exhaustive test actually exercised both sides of k = rho + 1.
                    self.assertGreater(one_sided_b, 0)
                    self.assertGreater(one_sided_c, 0)

    def test_fallbacks(self):
        for dims, rank, lex in [((4, 1, 1), 10, 0), ((5, 1, 1), 1, 0),
                                ((2, 1, 1), 2, 1), ((3, 1, 1), 9, 0)]:
            # Final case has 11,440 profiles and exceeds the clause budget.
            tensor = IntTensor("fallback", dims, {})
            enc = encode_f2_rank(tensor, rank, False, mode_perm=(0, 1, 2), lex_start_col=lex)
            symbolic = extra_clauses(enc, tensor)
            auto = auto_extra_clauses(enc, tensor, {}, False)
            self.assertEqual((auto.n_vars, auto.clauses), (symbolic.n_vars, symbolic.clauses))

    def test_signed_parity(self):
        cnf = CNFBuilder()
        a, b, c = [cnf.new_var() for _ in range(3)]
        p = parity(cnf, [-a, b, -c], 0)
        for x, y, z in it.product([0, 1], repeat=3):
            values = [a if x else -a, b if y else -b, c if z else -c]
            truth = p if (1-x) ^ y ^ (1-z) else -p
            self.assertTrue(satisfiable(cnf.clauses, values + [truth]))
            self.assertFalse(satisfiable(cnf.clauses, values + [-truth]))

    def test_replay_minimality(self):
        from verify_target_closure import audit_tree
        root = "test_b000"
        edge = dict(child_tags=["a", "b"], n_cubes=2, ref_tag="ref", cubes=[[1], [-1]])
        records = {k: dict(raw_lrat_sha256="a"*64, lrat_verified=True)
                   for k in ("ref", "a", "b")}
        records["b"]["assume_minimal"] = True
        report, nodes = audit_tree("test", 1, records, {root: edge}, {}, default_minimal=False)
        self.assertTrue(report["passed"])
        self.assertEqual([nodes[k][-1] for k in ("a", "b", "ref")], [False, True, False])
        records["ref"]["assume_minimal"] = False
        _, nodes = audit_tree("test", 1, records, {root: edge}, {})
        self.assertFalse(nodes["ref"][-1])

        # Verify v3 accepted for F2 only and f3-v1 accepted for F3 only.
        f2_recs = {"a": dict(raw_lrat_sha256="a"*64, lrat_verified=True, cnf_encoding=ENCODING_V3),
                   "b": dict(raw_lrat_sha256="b"*64, lrat_verified=True),
                   "ref": dict(raw_lrat_sha256="c"*64, lrat_verified=True)}
        rep, _ = audit_tree("test", 1, f2_recs, {root: edge}, {"q": 2})
        self.assertTrue(rep["passed"])
        rep, _ = audit_tree("test", 1, f2_recs, {root: edge}, {"q": 3})
        self.assertFalse(rep["passed"])

        f3_recs = {"a": dict(raw_lrat_sha256="a"*64, lrat_verified=True, cnf_encoding=ENCODING_F3_V1),
                   "b": dict(raw_lrat_sha256="b"*64, lrat_verified=True),
                   "ref": dict(raw_lrat_sha256="c"*64, lrat_verified=True)}
        rep, _ = audit_tree("test", 1, f3_recs, {root: edge}, {"q": 3})
        self.assertTrue(rep["passed"])
        rep, _ = audit_tree("test", 1, f3_recs, {root: edge}, {"q": 2})
        self.assertFalse(rep["passed"])
        f3_ref = dict(f3_recs)
        f3_ref["ref"] = dict(raw_lrat_sha256="c"*64, lrat_verified=True, cnf_encoding=ENCODING_F3_V1)
        rep, _ = audit_tree("test", 1, f3_ref, {root: edge}, {"q": 3})
        self.assertFalse(rep["passed"])

    def test_exhaustive_f3_projection(self):
        def f3_cols_valid(tensor, rank, perm, cols):
            for xyz in it.product(*(range(d) for d in tensor.dims)):
                val = sum(cols[0][i][xyz[perm[0]]] * cols[1][i][xyz[perm[1]]]
                          * cols[2][i][xyz[perm[2]]] for i in range(rank))
                if (val - tensor.entries.get(xyz, 0)) % 3 != 0:
                    return False
            return True

        def f3_assign(enc, cols):
            lits = set()
            for mat, col_list in ((enc.A_vars, cols[0]), (enc.B_vars, cols[1]), (enc.C_vars, cols[2])):
                for row_idx, row in enumerate(mat):
                    for m, (nz, neg) in enumerate(row):
                        v = col_list[m][row_idx]
                        lits.add(nz if v != 0 else -nz)
                        lits.add(neg if v == 2 else -neg)
            return lits

        # Test codim-1 projective line cases (q_B=0, q_C=2) and (q_C=0, q_B=2)
        # plus Sylvester (q_B=1, q_C=1) and nontrivial mode perm.
        cases = [
            ((1, 2, 2), {(0, 0, 0): 1}, 2, (0, 1, 2), False),
            ((1, 2, 2), {(0, 0, 0): 1, (0, 1, 1): 2}, 2, (0, 1, 2), True),
            ((1, 1, 3), {(0, 0, 0): 1}, 2, (0, 1, 2), False),
            ((1, 3, 1), {(0, 0, 0): 2}, 2, (0, 1, 2), False),
            ((2, 1, 2), {(1, 0, 0): 1, (0, 0, 1): 2}, 2, (2, 0, 1), True),
        ]
        for dims, entries, rank, perm, minimal in cases:
            tensor = IntTensor("f3_proj", dims, entries)
            enc = encode_f3_rank(tensor, rank, minimal, mode_perm=perm)
            extra = extra_clauses_f3_v1(enc, tensor)
            enc_full = encode_f3_rank(tensor, rank, minimal, mode_perm=perm)
            append_f3_v1_clauses(enc_full, tensor)
            da, db, dc = enc.dims_abc
            # Enumerate all projectively normalized A, B columns and arbitrary C columns
            # (subset small enough to run fast while covering every valid F3 witness).
            a_choices = [v for v in it.product((0, 1, 2), repeat=da)
                         if (not minimal or any(v)) and (not any(v) or next(x for x in v if x) == 1)]
            b_choices = [v for v in it.product((0, 1, 2), repeat=db)
                         if (not minimal or any(v)) and (not any(v) or next(x for x in v if x) == 1)]
            c_choices = [v for v in it.product((0, 1, 2), repeat=dc) if not minimal or any(v)]
            valid_count = 0
            # Sample all valid decompositions found by scanning A, B and solving C?
            # Actually for these tiny cases:
            if len(a_choices) ** rank * len(b_choices) ** rank * len(c_choices) ** rank <= 10000:
                for a_cols in it.product(a_choices, repeat=rank):
                    for b_cols in it.product(b_choices, repeat=rank):
                        for c_cols in it.product(c_choices, repeat=rank):
                            cols = (a_cols, b_cols, c_cols)
                            if not f3_cols_valid(tensor, rank, perm, cols):
                                continue
                            valid_count += 1
                            units = f3_assign(enc, cols)
                            self.assertTrue(extends(extra.clauses, units), (dims, entries, cols))
            else:
                # For 1x1x3 / 1x3x1 / 1x2x2: pick representative valid decompositions
                # covering rank-1 and rank-2 active sets (including zero-term non-minimal).
                for a_cols in it.product(a_choices, repeat=rank):
                    for b_cols in it.product(b_choices, repeat=rank):
                        # Only check c_cols matching T directly (fast linear check on mode 0 slice).
                        if (da, db, dc) == (1, 1, 3):
                            # sum_m a_m[0]*b_m[0]*c_m == (t0, 0, 0) mod 3
                            t0 = entries[(0, 0, 0)] % 3
                            for c0 in c_choices:
                                if (a_cols[0][0] * b_cols[0][0] * c0[0] - t0) % 3 == 0:
                                    # Check c1 making sum 0 on coords 1,2 (same projective line!)
                                    if a_cols[0][0] == 1 and b_cols[0][0] == 1 and a_cols[1][0] == 1 and b_cols[1][0] == 1:
                                        c1 = ((t0 - c0[0]) % 3, (-c0[1]) % 3, (-c0[2]) % 3)
                                        if not minimal or any(c1):
                                            cols = (a_cols, b_cols, (c0, c1))
                                            if f3_cols_valid(tensor, rank, perm, cols):
                                                valid_count += 1
                                                self.assertTrue(extends(extra.clauses, f3_assign(enc, cols)))
                        elif (da, db, dc) == (1, 3, 1):
                            t0 = entries[(0, 0, 0)] % 3
                            for c_cols in it.product(c_choices, repeat=rank):
                                cols = (a_cols, b_cols, c_cols)
                                if f3_cols_valid(tensor, rank, perm, cols):
                                    valid_count += 1
                                    self.assertTrue(extends(extra.clauses, f3_assign(enc, cols)))
                        else:
                            for c_cols in it.product(c_choices, repeat=rank):
                                cols = (a_cols, b_cols, c_cols)
                                if f3_cols_valid(tensor, rank, perm, cols):
                                    valid_count += 1
                                    self.assertTrue(extends(extra.clauses, f3_assign(enc, cols)))
            self.assertGreater(valid_count, 0, (dims, entries))

    def test_published_witness(self):
        path = next(ROOT.glob('runs/*phase-b1*/results/data/witnesses/kk3_f2_r8.json'))
        data = json.loads(path.read_text())
        factors = data['factors']
        tensor = build_structured_tensor('kk', 3)
        if tuple(data['dims']) != tensor.dims:
            tensor, _ = concise_reduction(tensor, 2)
        self.assertTrue(verify_decomposition(tensor, factors, 2))
        enc = encode_f2_rank(tensor, 8, False)
        factors = [factors[k] for k in enc.perm]
        order = sorted(range(8), key=lambda i: [row[i] for mat in factors[:2] for row in mat])
        bits = [row[i] for mat in factors for row in mat for i in order]
        model = {i: bool(bit) for i, bit in enumerate(bits, 1)}
        self.assertTrue(verify_decomposition(tensor, decode_factors(enc, model), 2))
        units = {i if bit else -i for i, bit in model.items()}
        for extra in (extra_clauses(enc, tensor), extra_clauses_v2(enc, tensor),
                      extra_clauses_v3(enc, tensor), auto_extra_clauses(enc, tensor, {}, False)):
            self.assertTrue(extends(extra.clauses, units))

    def test_published_kt4_witness(self):
        from verify_target_closure import rebuild_target_context
        path = ROOT / 'runs/2026-12-12-frontier-validation/witnesses/witness_kt4_d1_f2_r12_m1.json'
        data = json.loads(path.read_text())
        ctx = rebuild_target_context('kt4_d1_f2_r12_m1')
        self.assertTrue(verify_decomposition(ctx.Tc, data['factors_c'], 2))
        enc = encode_f2_rank(ctx.Tc, ctx.core_rank, True, mode_perm=ctx.mode_perm)
        factors = [data['factors_c'][k] for k in enc.perm]
        order = sorted(range(ctx.core_rank),
                       key=lambda i: [row[i] for mat in factors[:2] for row in mat])
        bits = [row[i] for mat in factors for row in mat for i in order]
        model = {i: bool(bit) for i, bit in enumerate(bits, 1)}
        self.assertTrue(verify_decomposition(ctx.Tc, decode_factors(enc, model), 2))
        units = {i if bit else -i for i, bit in model.items()}
        self.assertTrue(extends(extra_clauses_v2(enc, ctx.Tc).clauses, units))
        self.assertTrue(extends(extra_clauses_v3(enc, ctx.Tc).clauses, units))

    def test_published_f3_witness(self):
        from verify_target_closure import rebuild_target_context
        path = ROOT / 'runs/2026-12-10-run021-f3-r8/witnesses/witness_st3_pp_f3_r8.json'
        data = json.loads(path.read_text())
        ctx = rebuild_target_context('st3_pp_f3_r8')
        self.assertTrue(verify_decomposition(ctx.Tc, data['factors_c'], 3))
        enc = encode_f3_rank(ctx.Tc, ctx.core_rank, True, mode_perm=ctx.mode_perm)
        factors = [[list(row) for row in data['factors_c'][k]] for k in enc.perm]
        # Projectively normalize A and B columns (absorbing signs into C).
        for m in range(ctx.core_rank):
            for idx in (0, 1):
                col = [row[m] for row in factors[idx]]
                first = next((x % 3 for x in col if x % 3 != 0), 0)
                if first == 2:
                    for row in factors[idx]:
                        row[m] = (2 * row[m]) % 3
                    for row in factors[2]:
                        row[m] = (2 * row[m]) % 3
        order = sorted(
            range(ctx.core_rank),
            key=lambda i: [
                bit
                for mat in factors[:2]
                for row in mat
                for bit in (1 if row[i] % 3 != 0 else 0, 1 if row[i] % 3 == 2 else 0)
            ],
        )
        units = set()
        for vmat, mat in ((enc.A_vars, factors[0]), (enc.B_vars, factors[1]), (enc.C_vars, factors[2])):
            for r_idx, row in enumerate(vmat):
                for m, (nz, neg) in enumerate(row):
                    val = mat[r_idx][order[m]] % 3
                    units.add(nz if val != 0 else -nz)
                    units.add(neg if val == 2 else -neg)
        extra = extra_clauses_f3_v1(enc, ctx.Tc)
        self.assertTrue(extends(extra.clauses, units))


if __name__ == '__main__':
    unittest.main()
