#!/usr/bin/env python3
"""Emit experimental kg3 F2 rank-13 leaf CNFs with tight contraction constraints.

The kg3-tight-v1 proof format uses leaf-local selector variables. The cached tensor and base DIMACS files must be from the same run.
"""
import argparse
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from sat_tensor_rank import CNFBuilder
from structured_tensors import gf_rank


def kernel_basis(rows):
    """Return small independent parity checks orthogonal to the input rows."""
    basis = []
    span = {0}
    for mask in sorted(range(1, 512), key=int.bit_count):
        if mask not in span and all((mask & row).bit_count() % 2 == 0 for row in rows):
            basis.append(mask)
            span.update([mask ^ v for v in span])
    return basis


def contractions(spec):
    result = {}
    for u in range(1, 8):
        rows = [0] * 9
        cols = [0] * 9
        for a, b, c, value in spec["Tc_entries_list"]:
            if (u >> a) & 1 and value % 2:
                rows[b] ^= 1 << c
                cols[c] ^= 1 << b
        rank = gf_rank([[(row >> i) & 1 for i in range(9)] for row in rows], 2)
        result[u] = (rank, kernel_basis(cols), kernel_basis(rows))
    return result


def feasible_profiles(fixed, spaces):
    # Lex order compares A rows MSB first. Column zero is fixed separately.
    for tail in combinations_with_replacement(range(1, 8), 12):
        ordered = (fixed, *tail)
        # Switch to least-significant-bit first for tensor coordinates.
        profile = tuple(((v & 1) << 2) | (v & 2) | (v >> 2) for v in ordered)
        if all(sum((u & v).bit_count() % 2 for v in profile) >= rank
               for u, (rank, _, _) in spaces.items()):
            yield profile


def extra_clauses(meta, leaf, spaces, profiles):
    layout = meta["layout"]
    column_ids = {}
    for key in ("a_vars", "b_vars", "c_vars"):
        columns = [[] for _ in range(13)]
        for variable, col, _ in layout[key]:
            columns[col].append(variable)
        column_ids[key] = columns

    units = set(leaf["cube_lits"])
    cnf = CNFBuilder()
    cnf.n_vars = meta["n_vars"]
    choices = []
    for profile in profiles:
        literals = []
        for row in range(3):
            for col, variables in enumerate(column_ids["a_vars"]):
                variable = variables[row]
                literals.append(variable if (profile[col] >> row) & 1 else -variable)
        if all(-lit not in units for lit in literals):
            choices.append((cnf.new_var(), profile, literals))
    if not choices:
        # drat-trim emits no LRAT steps for an input empty clause. Use an
        # equivalent contradictory pair so the checker gets an explicit proof.
        sentinel = cnf.new_var()
        cnf.add(sentinel)
        cnf.add(-sentinel)
        return cnf
    cnf.add(*(sel for sel, _, _ in choices))
    for selector, profile, literals in choices:
        for lit in literals:
            cnf.add(-selector, lit)
        for u, (rank, b_checks, c_checks) in spaces.items():
            terms = [m for m, v in enumerate(profile) if (u & v).bit_count() % 2]
            if len(terms) != rank:
                continue
            # M is the sum of exactly rank(M) rank-one terms. Their left and
            # right vectors span the column and row spaces of M respectively.
            for key, checks in (("b_vars", b_checks), ("c_vars", c_checks)):
                for m in terms:
                    for mask in checks:
                        variables = [v for j, v in enumerate(column_ids[key][m]) if (mask >> j) & 1]
                        start = len(cnf.clauses)
                        cnf.add_xor_const(variables, 0)
                        for i in range(start, len(cnf.clauses)):
                            cnf.clauses[i] = (-selector, *cnf.clauses[i])
    return cnf


TARGET = "kg3_f2_r13_m1"
ENCODING = "kg3-tight-v1"


def export_templates(spec, cache_dir, base_cache):
    """Build the shared selector clauses once, checking the production cache first."""
    from export_target_base_cnf import _build_enc_for_branch, _extract_var_layout
    from overnight_frontier_orchestrator import load_or_build_target_context

    ctx = load_or_build_target_context(TARGET, cache_dir)
    layout = None
    for bid, branch in enumerate(ctx.branch_specs):
        if tuple(branch["fixed_A0"]) != (0, 0, 1):
            raise ValueError("Unexpected fixed A column for kg3-tight-v1")
        stem = f"{TARGET}_b{bid:03d}_m1"
        meta = json.loads((base_cache / (stem + ".meta.json")).read_text())
        enc = _build_enc_for_branch(ctx, bid, True)
        expected = "".join(" ".join(map(str, cl)) + " 0\n" for cl in enc.cnf.clauses)
        if (meta["layout"] != _extract_var_layout(enc) or meta["n_vars"] != enc.cnf.n_vars
                or meta["n_base_clauses"] != len(enc.cnf.clauses)
                or (base_cache / (stem + ".body")).read_bytes() != expected.encode()):
            raise ValueError(f"Base CNF mismatch for {stem}")
        if layout is not None and layout != meta["layout"]:
            raise ValueError("Expected identical factor layouts across kg3 branches")
        layout = meta["layout"]

    spaces = contractions(spec)
    profiles = list(feasible_profiles(1, spaces))[::-1]
    if len(profiles) != 809:
        raise ValueError("Unexpected kg3 profile count")
    cnf = extra_clauses(meta, {"cube_lits": []}, spaces, profiles)
    # All parity checks have width <= 3. Only selectors can be local variables.
    if cnf.n_vars != meta["n_vars"] + len(profiles):
        raise ValueError("Unsupported auxiliary variables in kg3-tight-v1")
    templates = [[] for _ in profiles]
    for guard, *clause in cnf.clauses[1:]:
        templates[-guard - meta["n_vars"] - 1].append(clause)
    json.dump(templates, sys.stdout, separators=(",", ":"))


def append_tight_clauses(enc, tensor, branch, units):
    """Reconstruct the leaf formula independently of the Rust template cache."""
    from export_target_base_cnf import _extract_var_layout

    if (enc.q != 2 or enc.rank != 13 or tuple(enc.perm) != (0, 1, 2)
            or tuple(tensor.dims) != (3, 9, 9) or tuple(branch["fixed_A0"]) != (0, 0, 1)):
        raise ValueError("Unexpected geometry for kg3-tight-v1")
    spaces = contractions({"Tc_entries_list": [(*key, v) for key, v in tensor.entries.items()]})
    meta = {"layout": _extract_var_layout(enc), "n_vars": enc.cnf.n_vars}
    profiles = list(feasible_profiles(1, spaces))[::-1]
    extra = extra_clauses(meta, {"cube_lits": units}, spaces, profiles)
    enc.cnf.n_vars = extra.n_vars
    enc.cnf.clauses.extend(extra.clauses)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--templates", action="store_true", help="Export selector templates for frontier-orch")
    parser.add_argument("--leaves", type=Path)
    parser.add_argument("--out-dir", type=Path)
    for name in ("spec", "base-cnf-cache"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    spec = json.loads(args.spec.read_text())
    target = TARGET
    if (spec["target_id"], spec["q"], spec["core_rank"], spec["Tc_dims"], spec["mode_perm"]) != (
            target, 2, 13, [3, 9, 9], [0, 1, 2]):
        parser.error("Expected the kg3 F2 rank-13 target in its original mode order")
    if args.templates:
        export_templates(spec, args.spec.parent, args.base_cnf_cache)
        return
    if not args.leaves or not args.out_dir:
        parser.error("--leaves and --out-dir are required to emit leaf CNFs")
    spaces = contractions(spec)
    args.out_dir.mkdir(parents=True, exist_ok=True)
    profiles_by_fixed = {}
    for idx, leaf in enumerate(json.loads(args.leaves.read_text())):
        if leaf["target_id"] != target or leaf["is_refutation"] or not leaf["assume_minimal"]:
            parser.error("Expected ordinary minimal-rank kg3 leaves")
        branch = leaf["branch_id"]
        fixed = spec["branch_specs"][branch]["fixed_A0"]
        fixed_value = sum(bit << (2-j) for j, bit in enumerate(fixed))
        if fixed_value not in profiles_by_fixed:
            profiles_by_fixed[fixed_value] = list(feasible_profiles(fixed_value, spaces))
            # Match the reference order from lexicographic enumeration of counts.
            profiles_by_fixed[fixed_value].reverse()
        stem = f"{target}_b{branch:03d}_m1"
        meta = json.loads((args.base_cnf_cache / (stem + ".meta.json")).read_text())
        extra = extra_clauses(meta, leaf, spaces, profiles_by_fixed[fixed_value])
        units = leaf["cube_lits"]
        size = meta["n_base_clauses"] + len(units) + len(extra.clauses)
        with (args.out_dir / f"{idx}-tight.cnf").open("x") as f:
            f.write(f"p cnf {extra.n_vars} {size}\n")
            f.write((args.base_cnf_cache / (stem + ".body")).read_text())
            for lit in units:
                f.write(f"{lit} 0\n")
            for clause in extra.clauses:
                f.write(" ".join(map(str, clause)) + " 0\n")


if __name__ == "__main__":
    main()
