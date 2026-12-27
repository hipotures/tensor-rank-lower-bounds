"""Independent factor-projection checks for the two versioned F2 encodings."""
import itertools as it
import json
from pathlib import Path
import unittest

from contraction_tight import (
    append_symbolic_v2_clauses, auto_extra_clauses, extra_clauses, extra_clauses_v2, parity,
)
from sat_tensor_rank import CNFBuilder, encode_f2_rank, verify_decomposition, decode_factors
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
            auto = auto_extra_clauses(enc, tensor, branch, minimal)
            enc_v2 = encode_f2_rank(tensor, rank, minimal, mode_perm=perm, **branch,
                                    lex_start_col=int('fixed_A0' in branch or 'fixed_B0' in branch))
            append_symbolic_v2_clauses(enc_v2, tensor)
            if rank == 1:
                for extra in (symbolic, symbolic_v2, auto):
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
                # Additional clauses are conjoined with the baseline. Its
                # auxiliary variables and the new ones are disjoint.
                if valid:
                    for extra in (symbolic, symbolic_v2, auto):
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
                      auto_extra_clauses(enc, tensor, {}, False)):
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


if __name__ == '__main__':
    unittest.main()
