#!/usr/bin/env python3
"""
Deterministic Lean 4.36.0 Certificate Generator for `StructuredMM.LowerBounds.Certificates`.

Computes and cross-verifies in Python, then emits pure Lean 4 core (`by decide`, zero
`native_decide`, zero Mathlib) proofs for:
  1. Any-field (`[CField K]`) peeling closures & reductions:
     - `uu3 >= 10`, `ut3 >= 10`
     - `ul3 >= 6 + R(mm222)`, `ug3 >= 6 + R(mm223)`, `gt3 >= 6 + R(mm223)`
     - `uu4 >= 12 + R(mm222)`, `ut4 >= 12 + R(mm222)`
  2. Any-field (`[CField K]`) peeling chains for SAT-refuted cores:
     - `uk3` (cost 2), `us3`/`uw3` (cost 4), `st3`/`wt3` (cost 1 and cost 2), `kt4` (cost 2)
  3. `F3` (and `Int` via `intToF3`) flattening & Koszul `K1` lower bounds:
     - `kt3 >= 6`, `kk3 >= 9`, `kg3 >= 14`, `uk3_core >= 8` -> `uk3 >= 10`
  4. Kernel-verified rank witnesses:
     - `kk3_f2_hasRank_8` -> Category A char-2 drop `kk3_char2_drop` (8 over F2 vs >= 9 over F3)
     - `ss2_f3_hasRank_5`, `uk3_f3_hasRank_10` (+ `uk3_f3_exact_rank_10`), `st3_f3_hasRank_10`
     - `kt4_d2_f2_hasRank_10`, `kt4_d2_f3_hasRank_10`
     - Dyadic `HasRank Q` separation UBs: `ss2_Q_hasRank_5`, `uk3_Q_hasRank_10`, `st3_Q_hasRank_10`
"""

from __future__ import annotations

import json
import math
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "code"))

import peeling
import structured_tensors as st


# ---------------------------------------------------------------------------
# Exact linear algebra helpers (over Z and F_3)
# ---------------------------------------------------------------------------

def gf_inv(mat: List[List[int]], q: int) -> List[List[int]]:
    n = len(mat)
    A = [[mat[i][j] % q for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] % q != 0), None)
        assert piv is not None, "Singular matrix mod q"
        A[col], A[piv] = A[piv], A[col]
        inv_p = pow(A[col][col], -1, q)
        A[col] = [(x * inv_p) % q for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [(A[r][c] - f * A[col][c]) % q for c in range(2 * n)]
    return [row[n:] for row in A]


def int_inv_unimodular(mat: List[List[int]]) -> List[List[int]]:
    """Exact inverse over Q, asserting all entries are integers (unimodular over Z)."""
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        assert piv is not None, f"Singular integer matrix: {mat}"
        A[col], A[piv] = A[piv], A[col]
        p = A[col][col]
        A[col] = [x / p for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][c] - f * A[col][c] for c in range(2 * n)]
    inv = []
    for row in A:
        irow = []
        for x in row[n:]:
            assert x.denominator == 1, f"Non-integer inverse entry {x} for matrix {mat}"
            irow.append(x.numerator)
        inv.append(irow)
    # Zero-trust check
    for i in range(n):
        for j in range(n):
            s = sum(mat[i][k] * inv[k][j] for k in range(n))
            assert s == (1 if i == j else 0)
    return inv


def find_submatrix_inv_f2(
    entries: Dict[Tuple[int, int], int], n_rows: int, n_cols: int, target_rank: int
) -> Tuple[List[int], List[int], List[List[int]], List[List[int]]]:
    M = [[entries.get((r, c), 0) % 2 for c in range(n_cols)] for r in range(n_rows)]
    A = [row[:] for row in M]
    piv_cols: List[int] = []
    r = 0
    for c in range(n_cols):
        piv = next((i for i in range(r, n_rows) if A[i][c] % 2 != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        for i in range(n_rows):
            if i != r and A[i][c] != 0:
                A[i] = [(A[i][j] ^ A[r][j]) for j in range(n_cols)]
        piv_cols.append(c)
        r += 1
        if len(piv_cols) == target_rank:
            break
    assert len(piv_cols) == target_rank
    B = [[M[i][c] for c in piv_cols] for i in range(n_rows)]
    BT = [[B[i][j] for i in range(n_rows)] for j in range(target_rank)]
    piv_rows: List[int] = []
    r = 0
    for c in range(n_rows):
        piv = next((i for i in range(r, target_rank) if BT[i][c] % 2 != 0), None)
        if piv is None:
            continue
        BT[r], BT[piv] = BT[piv], BT[r]
        for i in range(target_rank):
            if i != r and BT[i][c] != 0:
                BT[i] = [(BT[i][j] ^ BT[r][j]) for j in range(n_rows)]
        piv_rows.append(c)
        r += 1
        if len(piv_rows) == target_rank:
            break
    assert len(piv_rows) == target_rank
    sub = [[M[i][c] for c in piv_cols] for i in piv_rows]
    inv = gf_inv(sub, 2)
    for i in range(target_rank):
        for j in range(target_rank):
            s = sum(sub[i][k] * inv[k][j] for k in range(target_rank)) % 2
            assert s == (1 if i == j else 0)
    return piv_rows, piv_cols, sub, inv


def find_submatrix_inv_f3(
    entries: Dict[Tuple[int, int], int], n_rows: int, n_cols: int, target_rank: int
) -> Tuple[List[int], List[int], List[List[int]], List[List[int]]]:
    M = [[entries.get((r, c), 0) % 3 for c in range(n_cols)] for r in range(n_rows)]
    A = [row[:] for row in M]
    piv_cols: List[int] = []
    r = 0
    for c in range(n_cols):
        piv = next((i for i in range(r, n_rows) if A[i][c] % 3 != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv_p = pow(A[r][c], -1, 3)
        A[r] = [(x * inv_p) % 3 for x in A[r]]
        for i in range(n_rows):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % 3 for j in range(n_cols)]
        piv_cols.append(c)
        r += 1
        if len(piv_cols) == target_rank:
            break
    assert len(piv_cols) == target_rank
    B = [[M[i][c] for c in piv_cols] for i in range(n_rows)]
    BT = [[B[i][j] for i in range(n_rows)] for j in range(target_rank)]
    piv_rows: List[int] = []
    r = 0
    for c in range(n_rows):
        piv = next((i for i in range(r, target_rank) if BT[i][c] % 3 != 0), None)
        if piv is None:
            continue
        BT[r], BT[piv] = BT[piv], BT[r]
        inv_p = pow(BT[r][c], -1, 3)
        BT[r] = [(x * inv_p) % 3 for x in BT[r]]
        for i in range(target_rank):
            if i != r and BT[i][c] != 0:
                f = BT[i][c]
                BT[i] = [(BT[i][j] - f * BT[r][j]) % 3 for j in range(n_rows)]
        piv_rows.append(c)
        r += 1
        if len(piv_rows) == target_rank:
            break
    assert len(piv_rows) == target_rank
    sub = [[M[i][c] for c in piv_cols] for i in piv_rows]
    inv = gf_inv(sub, 3)
    for i in range(target_rank):
        for j in range(target_rank):
            s = sum(sub[i][k] * inv[k][j] for k in range(target_rank)) % 3
            assert s == (1 if i == j else 0)
    return piv_rows, piv_cols, sub, inv


def find_peel_z_and_inv(
    T: st.IntTensor, mode_x: int, idx_x: int, mode_y: int, idxs_y: Sequence[int]
) -> Tuple[List[int], List[List[int]]]:
    """
    Given a corner peel (mode_x, idx_x, mode_y, idxs_y) on IntTensor T,
    find r0 indices `idxs_z` in the remaining mode_z such that the r0 x r0
    submatrix V[s, q] = T[..., idx_x, idxs_y[s], idxs_z[q]] is unimodular over Z,
    and return (idxs_z, N) where V * N = I over Z.
    """
    mode_z = ({0, 1, 2} - {mode_x, mode_y}).pop()
    r0 = len(idxs_y)
    dz = T.dims[mode_z]

    def get_entry(ix: int, iy: int, iz: int) -> int:
        coord = [0, 0, 0]
        coord[mode_x] = ix
        coord[mode_y] = iy
        coord[mode_z] = iz
        return T.entries.get((coord[0], coord[1], coord[2]), 0)

    # Check corner condition over Z
    for ix in range(T.dims[mode_x]):
        if ix == idx_x:
            continue
        for iy in idxs_y:
            for iz in range(dz):
                assert get_entry(ix, iy, iz) == 0, f"Corner violated at ix={ix}, iy={iy}, iz={iz}"

    # Build r0 x dz matrix over Z and select r0 pivot columns
    rows_d = {(s, iz): get_entry(idx_x, idxs_y[s], iz) for s in range(r0) for iz in range(dz)}
    _, piv_cols, _, _ = find_submatrix_inv_f3(rows_d, r0, dz, r0)
    V = [[get_entry(idx_x, idxs_y[s], iz) for iz in piv_cols] for s in range(r0)]
    N = int_inv_unimodular(V)
    return piv_cols, N


def zero_slice(T: st.IntTensor, mode_x: int, idx_x: int) -> st.IntTensor:
    return st.IntTensor(
        T.name,
        T.dims,
        {k: v for k, v in T.entries.items() if k[mode_x] != idx_x},
    )


# ---------------------------------------------------------------------------
# Lean formatting helpers
# ---------------------------------------------------------------------------

def lean_fin(val: int) -> str:
    return f"⟨{val}, by decide⟩"


def lean_fin_vec(vals: Sequence[int], dom: int, cod: int) -> str:
    arms = " ".join(f"| {i} => ⟨{v}, by decide⟩" for i, v in enumerate(vals))
    return f"(fun i : Fin {dom} => (match i.val with {arms} | _ => ⟨0, by decide⟩ : Fin {cod}))"


def lean_int_vec(vals: Sequence[int], dom: int) -> str:
    arms = " ".join(f"| {i} => ({v} : Int)" for i, v in enumerate(vals))
    return f"(fun i : Fin {dom} => match i.val with {arms} | _ => 0)"


def lean_int_mat(mat: List[List[int]]) -> str:
    n = len(mat)
    pairs = []
    for i in range(n):
        for j in range(n):
            if mat[i][j] != 0:
                pairs.append(f"| {i}, {j} => ({mat[i][j]} : Int)")
    arms = " ".join(pairs) if pairs else "| _, _ => 0"
    return f"(fun i j : Fin {n} => match i.val, j.val with {arms} | _, _ => (0 : Int))"


def lean_f3(v: int) -> str:
    v = v % 3
    return f"(⟨{v}, by decide⟩ : F3)"


def int_scaled_inv(mat: List[List[int]]) -> Tuple[int, List[List[int]]]:
    """Exact rational inverse scaled by LCM denominator D > 0 so M * N = D * I over Z."""
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] + [Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] != 0), None)
        assert piv is not None, "Singular integer matrix over Q"
        A[col], A[piv] = A[piv], A[col]
        p = A[col][col]
        A[col] = [x / p for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [A[r][c] - f * A[col][c] for c in range(2 * n)]
    inv_q = [row[n:] for row in A]
    D = 1
    for row in inv_q:
        for x in row:
            D = math.lcm(D, x.denominator)
    inv_z = [[int(x * D) for x in row] for row in inv_q]
    for i in range(n):
        for j in range(n):
            s = sum(mat[i][k] * inv_z[k][j] for k in range(n))
            assert s == (D if i == j else 0)
    return D, inv_z


def lean_sparse_int_rows(mat: List[List[int]], transpose: bool = False) -> str:
    """Emit `Fin k -> List (Fin k × Int)` where row i contains sparse (j, mat[i][j]) (or col j if transpose)."""
    n = len(mat)
    lines = [f"fun i : Fin {n} => match i.val with"]
    for i in range(n):
        entries = []
        for j in range(n):
            v = mat[j][i] if transpose else mat[i][j]
            if v != 0:
                entries.append(f"(⟨{j}, by decide⟩, ({v} : Int))")
        lines.append(f"  | {i} => [{', '.join(entries)}]")
    lines.append("  | _ => []")
    return "\n".join(lines)


def lean_sparse_f3_rows(mat: List[List[int]], transpose: bool = False) -> str:
    """Emit `Fin k -> List (Fin k × F3)` where row i contains sparse (j, mat[i][j]) (or col j if transpose)."""
    n = len(mat)
    lines = [f"fun i : Fin {n} => match i.val with"]
    for i in range(n):
        entries = []
        for j in range(n):
            v = (mat[j][i] if transpose else mat[i][j]) % 3
            if v != 0:
                entries.append(f"(⟨{j}, by decide⟩, {lean_f3(v)})")
        lines.append(f"  | {i} => [{', '.join(entries)}]")
    lines.append("  | _ => []")
    return "\n".join(lines)


def lean_sparse_terms(terms: List[Tuple[int, List[Tuple[int, int]], List[Tuple[int, int]], List[Tuple[int, int]]]]) -> str:
    def fmt_vec(v: List[Tuple[int, int]]) -> str:
        return "[" + ", ".join(f"({idx}, {coef})" for idx, coef in v) + "]"
    items = []
    for c, u, v, w in terms:
        items.append(f"  ⟨{c}, {fmt_vec(u)}, {fmt_vec(v)}, {fmt_vec(w)}⟩")
    return "[\n" + ",\n".join(items) + "\n]"


def emit_peel_step_apply(
    mode_x: int, idx_x: int, mode_y: int, idxs_y: Sequence[int], idxs_z: Sequence[int], N: List[List[int]],
    dims: Tuple[int, int, int]
) -> str:
    r0 = len(idxs_y)
    mode_z = ({0, 1, 2} - {mode_x, mode_y}).pop()
    fn = f"rankGE_peel_int_m{mode_x}{mode_y}"
    x_str = lean_fin(idx_x)
    y_str = lean_fin_vec(idxs_y, r0, dims[mode_y])
    z_str = lean_fin_vec(idxs_z, r0, dims[mode_z])
    n_str = lean_int_mat(N)
    return f"{fn} {x_str} {y_str} {z_str} {n_str} (by decide)"


def peel_expr_str(base_name: str, steps: List[Tuple[int, int]]) -> str:
    expr = base_name
    for mx, ix in steps:
        fn = {0: "restrictXZero", 1: "restrictYZero", 2: "restrictZZero"}[mx]
        expr = f"({fn} {expr} {lean_fin(ix)})"
    return expr


# ---------------------------------------------------------------------------
# Parse witnesses (Phase B1 JSON & flip-cpd Q schemes)
# ---------------------------------------------------------------------------

def load_json_witness_terms(
    json_path: Path,
    base_tensor: st.IntTensor,
    lossy_steps_override: List[Tuple[int, int]] | None = None,
) -> Tuple[st.IntTensor, List[Tuple[int, List[Tuple[int, int]], List[Tuple[int, int]], List[Tuple[int, int]]]]]:
    """
    Load a Phase B1 JSON witness (factors = [A, B, C] where A is dA x r) and lift it
    onto the exact unshrunk tensor (after zeroing lossy_steps slices).
    """
    d = json.loads(json_path.read_text())
    q = d["q"]
    rank = d["rank"]
    A, B, C = d["factors"]
    steps = lossy_steps_override if lossy_steps_override is not None else [tuple(x) for x in d["lossy_steps"]]
    cur = base_tensor
    for mx, ix in steps:
        cur = zero_slice(cur, mx, ix)
    # When unpeeled (steps == []), witnesses are already on full ambient dims;
    # when peeled, lift concise factors back to ambient dims via exact concise_reduction bases!
    if not steps:
        Af, Bf, Cf = A, B, C
    else:
        Tc, (B0, B1, B2) = st.concise_reduction(cur, q)
        assert Tc.dims == (len(A), len(B), len(C)), (
            f"Shape mismatch for {json_path.name}: Tc.dims={Tc.dims} vs factors={[len(A), len(B), len(C)]}"
        )
        def lift_mat(M: List[List[int]], F: List[List[int]]) -> List[List[int]]:
            df, dc = len(M), len(M[0])
            r_ = len(F[0])
            return [[sum(M[i][k] * F[k][m] for k in range(dc)) % q for m in range(r_)] for i in range(df)]
        Af, Bf, Cf = lift_mat(B0, A), lift_mat(B1, B), lift_mat(B2, C)
    terms = []
    for m in range(rank):
        u = [(i, int(Af[i][m]) % q) for i in range(len(Af)) if int(Af[i][m]) % q != 0]
        v = [(j, int(Bf[j][m]) % q) for j in range(len(Bf)) if int(Bf[j][m]) % q != 0]
        w = [(k, int(Cf[k][m]) % q) for k in range(len(Cf)) if int(Cf[k][m]) % q != 0]
        terms.append((1, u, v, w))
    # Zero-trust verify mod q on full unshrunk cur!
    d0, d1, d2 = cur.dims
    for a in range(d0):
        for b in range(d1):
            for c in range(d2):
                s = 0
                for sc, u, v, w in terms:
                    s += sc * dict(u).get(a, 0) * dict(v).get(b, 0) * dict(w).get(c, 0)
                assert (s - cur.entries.get((a, b, c), 0)) % q == 0, (
                    f"Witness {json_path.name} failed at {(a,b,c)}: got {s}, exp {cur.entries.get((a,b,c), 0)} mod {q}"
                )
    return cur, terms


def parse_flip_cpd_q(path: Path, T: st.IntTensor) -> Tuple[int, List[Tuple[int, List[Tuple[int, int]], List[Tuple[int, int]], List[Tuple[int, int]]]]]:
    text = path.read_text()
    ms: Dict[int, Tuple[Dict[int, Fraction], Dict[int, Fraction]]] = {}
    cs: Dict[int, Dict[int, Fraction]] = {}
    for raw in text.splitlines():
        line = raw.strip()
        if not line:
            continue
        if line.startswith("m"):
            m = re.match(r"m(\d+)\s*=\s*\(([^)]+)\)\s*\(([^)]+)\)", line)
            assert m, f"bad m line: {line}"
            idx = int(m.group(1))

            def parse_lin(expr: str, prefix: str) -> Dict[int, Fraction]:
                res: Dict[int, Fraction] = {}
                expr = expr.replace(" ", "")
                if expr == "0":
                    return res
                for tok in re.findall(r"[+-]?[^+-]+", expr):
                    mm = re.match(r"([+-]?(?:\d+/\d+|\d+)?)?" + prefix + r"(\d+)$", tok)
                    assert mm, f"bad tok {tok} in {expr}"
                    c_str, var_str = mm.group(1), mm.group(2)
                    if c_str in ("", "+"):
                        frac = Fraction(1)
                    elif c_str == "-":
                        frac = Fraction(-1)
                    else:
                        frac = Fraction(c_str)
                    v = int(var_str) - 1
                    res[v] = res.get(v, Fraction(0)) + frac
                return res

            ms[idx] = (parse_lin(m.group(2), "a"), parse_lin(m.group(3), "b"))
        elif line.startswith("c"):
            m = re.match(r"c(\d+)\s*=\s*(.+)", line)
            assert m, f"bad c line: {line}"
            cidx = int(m.group(1)) - 1
            expr = m.group(2).replace(" ", "")
            res: Dict[int, Fraction] = {}
            if expr != "0":
                for tok in re.findall(r"[+-]?[^+-]+", expr):
                    mm = re.match(r"([+-]?(?:\d+/\d+|\d+)?)?m(\d+)$", tok)
                    assert mm, f"bad c tok {tok} in {expr}"
                    c_str, var_str = mm.group(1), mm.group(2)
                    if c_str in ("", "+"):
                        frac = Fraction(1)
                    elif c_str == "-":
                        frac = Fraction(-1)
                    else:
                        frac = Fraction(c_str)
                    res[int(var_str)] = res.get(int(var_str), Fraction(0)) + frac
            cs[cidx] = res

    D = 1
    raw_terms = []
    for k in sorted(ms.keys()):
        u_d, v_d = ms[k]
        w_d = {cidx: coef for cidx, mp in cs.items() for mk, coef in mp.items() if mk == k and coef != 0}
        du = 1
        for f in u_d.values():
            du = math.lcm(du, f.denominator)
        dv = 1
        for f in v_d.values():
            dv = math.lcm(dv, f.denominator)
        dw = 1
        for f in w_d.values():
            dw = math.lcm(dw, f.denominator)
        D = math.lcm(D, du * dv * dw)
        raw_terms.append((du, dv, dw, u_d, v_d, w_d))
    terms = []
    for du, dv, dw, u_d, v_d, w_d in raw_terms:
        sc = D // (du * dv * dw)
        u_int = sorted((i, int(f * du)) for i, f in u_d.items() if f != 0)
        v_int = sorted((i, int(f * dv)) for i, f in v_d.items() if f != 0)
        w_int = sorted((i, int(f * dw)) for i, f in w_d.items() if f != 0)
        terms.append((sc, u_int, v_int, w_int))
    # Zero-trust check
    d0, d1, d2 = T.dims
    for a in range(d0):
        for b in range(d1):
            for c in range(d2):
                val = sum(sc * dict(u).get(a, 0) * dict(v).get(b, 0) * dict(w).get(c, 0) for sc, u, v, w in terms)
                assert val == D * T.entries.get((a, b, c), 0), f"Q scheme mismatch at {(a,b,c)}"
    return D, terms


# ---------------------------------------------------------------------------
# Main certificate emitter
# ---------------------------------------------------------------------------

def main() -> None:
    out: List[str] = []
    out.append("import StructuredMM.LowerBounds.StructuredTensors")
    out.append("")
    out.append("/-!")
    out.append("# Concrete Kernel-Verified Lower-Bound & Witness Certificates (Zero Mathlib)")
    out.append("")
    out.append("Auto-generated deterministically by `tools/generate_lean_certificates.py`.")
    out.append("Every theorem is verified purely inside the Lean 4.36.0 kernel (`by decide`,")
    out.append("zero `native_decide`, zero `sorry`, zero external axioms):")
    out.append("1. Arbitrary-field (`[CField K]`) peeling closures (`uu3`, `ut3`) and exact")
    out.append("   base-core reductions (`ul3`, `ug3`, `gt3`, `uu4`, `ut4` -> `mm222`/`mm223`).")
    out.append("2. Arbitrary-field (`[CField K]`) peeling chains for all SAT-refuted cores")
    out.append("   (`uk3`, `us3`, `uw3`, `st3`, `wt3`, `kt4`).")
    out.append("3. `F3` (and `Int`) flattening & Koszul `K₁` lower bounds (`kt3 >= 6`, `kk3 >= 9`,")
    out.append("   `kg3 >= 14`, `uk3 >= 10`).")
    out.append("4. Explicit rank witnesses over `F2`, `F3`, and `Q` (including the 100%")
    out.append("   kernel-verified Category A characteristic-2 drop `kk3_char2_drop` and")
    out.append("   exact `F3` closure `uk3_f3_exact_rank_10`).")
    out.append("-/")
    out.append("")
    out.append("namespace StructuredMM.LowerBounds")
    out.append("")

    # =========================================================================
    # SECTION 1: Arbitrary-field peeling closures & MM_222 / MM_223 reductions
    # =========================================================================
    out.append("/-! ## 1. Arbitrary-Field (`[CField K]`) Peeling Closures & Base-Core Reductions -/")
    out.append("")

    # 1a. Complete closures: uu3 >= 10, ut3 >= 10
    for op, n, target_lb in [("uu", 3, 10), ("ut", 3, 10)]:
        T = st.build_structured_tensor(op, n)
        _, cost, steps, _ = peeling.recursive_lossless_peel(T, q=3)
        assert cost == target_lb
        cur = T
        peel_calls = []
        for s in steps:
            zs, N = find_peel_z_and_inv(cur, s.mode_x, s.idx_x, s.mode_y, s.idxs_y)
            peel_calls.append(emit_peel_step_apply(s.mode_x, s.idx_x, s.mode_y, s.idxs_y, zs, N, cur.dims))
            cur = zero_slice(cur, s.mode_x, s.idx_x)
        assert len(cur.entries) == 0
        out.append(f"/-- Over ANY field `K`, `R_K({op}{n}) ≥ {target_lb}` (complete Winograd peeling closure). -/")
        out.append(f"theorem {op}{n}_rank_ge_{target_lb} {{K : Type}} [CField K] : RankGE K (liftInt K {op}{n}) {target_lb} := by")
        nested_expr = "0"
        for s in reversed(steps):
            nested_expr = f"({s.rank_r0} + {nested_expr})"
        out.append(f"  have hEq : {target_lb} = {nested_expr} := rfl")
        out.append("  rw [hEq]")
        for call in peel_calls:
            out.append(f"  exact {call} (by")
        out.append("    exact rankGE_zero _")
        out.append("  " + ")" * len(peel_calls))
        out.append("")

    # 1b. Reductions to mm222 / mm223: ul3, ug3, gt3, uu4, ut4
    for op, n, cost_exp, core_name, core_T in [
        ("ul", 3, 6, "mm222", peeling.MM_222),
        ("ug", 3, 6, "mm223", peeling.MM_223),
        ("gt", 3, 6, "mm223", peeling.MM_223),
        ("uu", 4, 12, "mm222", peeling.MM_222),
        ("ut", 4, 12, "mm222", peeling.MM_222),
    ]:
        T = st.build_structured_tensor(op, n)
        _, cost, steps, _ = peeling.recursive_lossless_peel(T, q=3)
        assert cost == cost_exp
        cur = T
        peel_calls = []
        for s in steps:
            zs, N = find_peel_z_and_inv(cur, s.mode_x, s.idx_x, s.mode_y, s.idxs_y)
            peel_calls.append(emit_peel_step_apply(s.mode_x, s.idx_x, s.mode_y, s.idxs_y, zs, N, cur.dims))
            cur = zero_slice(cur, s.mode_x, s.idx_x)

        # Find exact coordinate embedding from core_T into (possibly mode-permuted) cur
        kept = [sorted({k[m] for k in cur.entries}) for m in range(3)]
        Tc = st.IntTensor(
            "c",
            tuple(len(x) for x in kept),
            {(kept[0].index(a), kept[1].index(b), kept[2].index(c)): v for (a, b, c), v in cur.entries.items()},
        )
        iso = peeling.find_coord_perm_iso(Tc, core_T, q=3)
        assert iso is not None
        mperm = iso["mode_perm"]  # maps Tc modes -> core_T modes: cur_perm(a,b,c) = cur at mperm
        # Note: in peeling.py, permute_tensor(Tc, mperm) has entry (x0, x1, x2) = Tc(orig)
        # where orig[mperm[k]] = x_k. Let's apply swaps so cur_sw has the exact mode order of core_T!
        swaps: List[str] = []
        if mperm == [0, 1, 2]:
            cur_sw = cur
            kept_sw = kept
        elif mperm == [2, 0, 1]:
            # swap02 turns (a,b,c) -> (c,b,a) [modes (2,1,0)], then swap12 turns (c,b,a) -> (c,a,b) [modes (2,0,1)]!
            swaps = ["rankGE_swap02_int", "rankGE_swap12_int"]
            cur_sw = st.IntTensor("sw", (cur.dims[2], cur.dims[0], cur.dims[1]),
                {(c, a, b): v for (a, b, c), v in cur.entries.items()})
            kept_sw = [kept[2], kept[0], kept[1]]
        else:
            raise AssertionError(f"Unhandled mode_perm {mperm} for {op}{n}")

        # Find f0, f1, f2 mapping core_T indices -> cur_sw indices such that cur_sw(f0 i, f1 j, f2 k) = core_T(i, j, k)
        # Check direction of iso['p0'], iso['p1'], iso['p2']!
        p0, p1, p2 = iso["p0"], iso["p1"], iso["p2"]
        # Try both forward and inverse permutations of p0,p1,p2 on kept_sw
        def inv_perm(p: List[int]) -> List[int]:
            inv = [0] * len(p)
            for i, v in enumerate(p):
                inv[v] = i
            return inv

        found_f = None
        for c0 in (p0, inv_perm(p0)):
            for c1 in (p1, inv_perm(p1)):
                for c2 in (p2, inv_perm(p2)):
                    f0 = [kept_sw[0][x] for x in c0]
                    f1 = [kept_sw[1][x] for x in c1]
                    f2 = [kept_sw[2][x] for x in c2]
                    ok = True
                    for i in range(core_T.dims[0]):
                        for j in range(core_T.dims[1]):
                            for k in range(core_T.dims[2]):
                                if cur_sw.entries.get((f0[i], f1[j], f2[k]), 0) != core_T.entries.get((i, j, k), 0):
                                    ok = False
                                    break
                            if not ok:
                                break
                        if not ok:
                            break
                    if ok:
                        found_f = (f0, f1, f2)
                        break
                if found_f:
                    break
            if found_f:
                break
        assert found_f is not None, f"Failed to verify reindex for {op}{n}"
        f0, f1, f2 = found_f
        e0, e1, e2 = core_T.dims
        d0, d1, d2 = cur_sw.dims
        s0 = lean_int_vec([1] * e0, e0)
        s1 = lean_int_vec([1] * e1, e1)
        s2 = lean_int_vec([1] * e2, e2)
        f0_s = lean_fin_vec(f0, e0, d0)
        f1_s = lean_fin_vec(f1, e1, d1)
        f2_s = lean_fin_vec(f2, e2, d2)

        out.append(f"/-- Over ANY field `K`, `R_K({core_name}) ≥ r → R_K({op}{n}) ≥ {cost_exp} + r`. -/")
        out.append(f"theorem {op}{n}_rank_ge_of_{core_name} {{K : Type}} [CField K] {{r : Nat}}")
        out.append(f"    (hCore : RankGE K (liftInt K {core_name}) r) :")
        out.append(f"    RankGE K (liftInt K {op}{n}) ({cost_exp} + r) := by")
        # Chain peel steps; adjust arithmetic associativity at the top via `have h : ...`
        r0s = [s.rank_r0 for s in steps]
        sum_expr = " + ".join(str(x) for x in r0s) + " + r"
        # Note: rankGE_peel_int produces `r0_0 + (r0_1 + (... + r))`
        nested_expr = "r"
        for x in reversed(r0s):
            nested_expr = f"({x} + {nested_expr})"
        out.append(f"  have hEq : {cost_exp} + r = {nested_expr} := by omega")
        out.append("  rw [hEq]")
        for call in peel_calls:
            out.append(f"  exact {call} (by")
        for sw in swaps:
            out.append(f"    apply {sw}")
        out.append(f"    exact rankGE_reindex_int _ {core_name} {f0_s} {f1_s} {f2_s} {s0} {s1} {s2} (by decide) hCore")
        out.append("  " + ")" * len(peel_calls))
        out.append("")

    # =========================================================================
    # SECTION 2: Arbitrary-field peeling chains for all SAT-refuted cores
    # =========================================================================
    out.append("/-! ## 2. Arbitrary-Field (`[CField K]`) Peeling Chains for SAT-Refuted Cores -/")
    out.append("")

    sat_peel_chains = [
        ("uk3_core", "uk3", "uk", 3, [(0, 5, 2, [6, 7])]),
        ("us3_core", "us3", "us", 3, [(0, 5, 2, [6, 7, 8]), (0, 0, 1, [0])]),
        ("uw3_core", "uw3", "uw", 3, [(0, 5, 2, [6, 7, 8]), (0, 0, 1, [0])]),
        ("st3_p1", "st3", "st", 3, [(1, 5, 0, [5])]),
        ("st3_core", "st3", "st", 3, [(1, 5, 0, [5]), (0, 0, 1, [0])]),
        ("wt3_p1", "wt3", "wt", 3, [(1, 5, 0, [5])]),
        ("wt3_core", "wt3", "wt", 3, [(1, 5, 0, [5]), (0, 0, 1, [0])]),
        ("kt4_d2_f2", "kt4", "kt", 4, [(0, 0, 1, [0]), (0, 2, 2, [2])]),
        ("kt4_d2_f3", "kt4", "kt", 4, [(0, 0, 1, [0]), (0, 3, 2, [6])]),
    ]
    for def_name, base_name, op, n, chain in sat_peel_chains:
        T = st.build_structured_tensor(op, n)
        cur = T
        peel_calls = []
        z_steps = []
        r0s = []
        for mx, ix, my, iys in chain:
            zs, N = find_peel_z_and_inv(cur, mx, ix, my, iys)
            peel_calls.append(emit_peel_step_apply(mx, ix, my, iys, zs, N, cur.dims))
            cur = zero_slice(cur, mx, ix)
            z_steps.append((mx, ix))
            r0s.append(len(iys))
        total_cost = sum(r0s)
        d0, d1, d2 = T.dims
        out.append(f"def {def_name} : Tensor3 Int {d0} {d1} {d2} := {peel_expr_str(base_name, z_steps)}")
        nested_expr = "r"
        for x in reversed(r0s):
            nested_expr = f"({x} + {nested_expr})"
        out.append(f"/-- Over ANY field `K`, `R_K({def_name}) ≥ r → R_K({base_name}) ≥ {total_cost} + r`. -/")
        out.append(f"theorem {base_name}_peel_to_{def_name} {{K : Type}} [CField K] {{r : Nat}}")
        out.append(f"    (hCore : RankGE K (liftInt K {def_name}) r) :")
        out.append(f"    RankGE K (liftInt K {base_name}) ({total_cost} + r) := by")
        out.append(f"  have hEq : {total_cost} + r = {nested_expr} := by omega")
        out.append("  rw [hEq]")
        for call in peel_calls:
            out.append(f"  exact {call} (by")
        out.append("    exact hCore")
        out.append("  " + ")" * len(peel_calls))
        out.append("")

    # =========================================================================
    # SECTION 3: char ≠ 2 (hence F3, Int, Q) & F2 Flattening / Koszul K1 Certs
    # =========================================================================
    out.append("/-! ## 3. `char K ≠ 2` (`F3`, `Int`, `Q`) & `F2` Flattening and Koszul `K₁` Certificates -/")
    out.append("")
    out.append("private theorem intToRing_F3_two_ne_zero : (intToRing F3).toFun 2 ≠ CRing.zero := by")
    out.append("  rw [intToRing_F3_eq]; decide")
    out.append("")

    # 3a. kt3 >= 6, kk3 >= 9 over ANY field of char != 2 (M * N = 2 • I), plus F3, Int, Q corollaries
    for name, op, target_k in [("kt3", "kt", 6), ("kk3", "kk", 9)]:
        T = st.build_structured_tensor(op, 3)
        d0, d1, d2 = T.dims
        rows_d = {(c, a * d1 + b): v for (a, b, c), v in T.entries.items()}
        pr, pc, _, _ = find_submatrix_inv_f3(rows_d, d2, d0 * d1, target_k)
        sub_z = [[rows_d.get((r, c), 0) for c in pc] for r in pr]
        D_q, inv_z = int_scaled_inv(sub_z)
        assert D_q == 2, f"Expected D=2 for {name}, got {D_q}"
        colA = [c // d1 for c in pc]
        colB = [c % d1 for c in pc]
        out.append(f"private def {name}_flat_rowM_int : Fin {target_k} → List (Fin {target_k} × Int) :=")
        out.append("  " + lean_sparse_int_rows(sub_z, transpose=False).replace("\n", "\n  "))
        out.append(f"private def {name}_flat_colN_int : Fin {target_k} → List (Fin {target_k} × Int) :=")
        out.append("  " + lean_sparse_int_rows(inv_z, transpose=True).replace("\n", "\n  "))
        out.append(f"/-- Mode-2 flattening certificate (`M * N = 2 • I`) over ANY field `K` with `char K ≠ 2`: `R_K({name}) ≥ {target_k}`. -/")
        out.append(f"theorem {name}_charNe2_rank_ge_{target_k} {{K : Type}} [CField K]")
        out.append(f"    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K {name}) {target_k} :=")
        out.append(f"  rankGE_sparse_flat_m2_charNe {name} 2 h2")
        out.append(f"    {lean_fin_vec(pr, target_k, d2)}")
        out.append(f"    {lean_fin_vec(colA, target_k, d0)}")
        out.append(f"    {lean_fin_vec(colB, target_k, d1)}")
        out.append(f"    {name}_flat_rowM_int {name}_flat_colN_int (by decide)")
        out.append(f"/-- Mode-2 flattening certificate over `F3`: `R_{{F3}}({name}) ≥ {target_k}`. -/")
        out.append(f"theorem {name}_f3_rank_ge_{target_k} : RankGE F3 (mapTensor intToF3 {name}) {target_k} := by")
        out.append(f"  rw [← liftInt_F3_eq]; exact {name}_charNe2_rank_ge_{target_k} intToRing_F3_two_ne_zero")
        out.append(f"/-- Integer rank lower bound via `intToF3`: `R_ℤ({name}) ≥ {target_k}`. -/")
        out.append(f"theorem {name}_int_rank_ge_{target_k} : RankGE Int {name} {target_k} :=")
        out.append(f"  rank_ge_of_hom intToF3 {name}_f3_rank_ge_{target_k}")
        out.append(f"/-- Direct rational mode-2 flattening certificate: `R_ℚ({name}) ≥ {target_k}`. -/")
        out.append(f"theorem {name}_Q_rank_ge_{target_k} : RankGE Q (mapTensor intToQ {name}) {target_k} := by")
        out.append(f"  rw [← liftInt_Q_eq]; exact {name}_charNe2_rank_ge_{target_k} (intToRing_Q_ne_zero 2 (by omega))")
        out.append("")

    # 3a-bis. kk3 >= 8 over ANY field of char = 2 (8x8 mode-2 flattening mod 2)
    Tkk = st.build_structured_tensor("kk", 3)
    d0, d1, d2 = Tkk.dims
    rows_kk = {(c, a * d1 + b): v for (a, b, c), v in Tkk.entries.items()}
    pr2, pc2, sub2, inv2 = find_submatrix_inv_f2(rows_kk, d2, d0 * d1, 8)
    colA2 = [c // d1 for c in pc2]
    colB2 = [c % d1 for c in pc2]
    out.append("private def kk3_f2_flat_rowM : Fin 8 → List (Fin 8 × Int) :=")
    out.append("  " + lean_sparse_int_rows(sub2, transpose=False).replace("\n", "\n  "))
    out.append("private def kk3_f2_flat_colN : Fin 8 → List (Fin 8 × Int) :=")
    out.append("  " + lean_sparse_int_rows(inv2, transpose=True).replace("\n", "\n  "))
    out.append("/-- Mode-2 flattening certificate (`8 × 8`) over ANY field `K` with `char K = 2`: `R_K(kk3) ≥ 8`. -/")
    out.append("theorem kk3_char2_rank_ge_8 {K : Type} [CField K]")
    out.append("    (h2 : (intToRing K).toFun 2 = CRing.zero) : RankGE K (liftInt K kk3) 8 :=")
    out.append("  rankGE_sparse_flat_m2_char2 h2 kk3")
    out.append(f"    {lean_fin_vec(pr2, 8, d2)}")
    out.append(f"    {lean_fin_vec(colA2, 8, d0)}")
    out.append(f"    {lean_fin_vec(colB2, 8, d1)}")
    out.append("    kk3_f2_flat_rowM kk3_f2_flat_colN (by decide)")
    out.append("/-- Mode-2 flattening certificate (`8 × 8`) over `F2`: `R_{F2}(kk3) ≥ 8`. -/")
    out.append("theorem kk3_f2_rank_ge_8 : RankGE F2 (mapTensor intToF2 kk3) 8 := by")
    out.append("  rw [← liftInt_F2_eq]; exact kk3_char2_rank_ge_8 intToRing_F2_two_eq_zero")
    out.append("")

    # 3b. kg3 >= 14 via 27x27 Koszul K1 (mode 0, dim 3) over ANY field of char != 2
    def skew3_entries(u0: int, u1: int, u2: int) -> List[Tuple[int, int, int]]:
        return [(0, 1, -u2), (0, 2, u1), (1, 0, u2), (1, 2, -u0), (2, 0, -u1), (2, 1, u0)]

    Tkg = st.build_structured_tensor("kg", 3)
    _, d1, d2 = Tkg.dims
    k1_kg_z: Dict[Tuple[int, int], int] = {}
    k1_kg: Dict[Tuple[int, int], int] = {}
    for b in range(d1):
        for c in range(d2):
            u = [Tkg.entries.get((a, b, c), 0) for a in range(3)]
            if any(u):
                for i, j, val in skew3_entries(*u):
                    if val != 0:
                        k1_kg_z[(i * d1 + b, j * d2 + c)] = val
                    if val % 3 != 0:
                        k1_kg[(i * d1 + b, j * d2 + c)] = val % 3
    pr, pc, _, _ = find_submatrix_inv_f3(k1_kg, 3 * d1, 3 * d2, 27)
    sub_z = [[k1_kg_z.get((r, c), 0) for c in pc] for r in pr]
    D_kg, inv_z = int_scaled_inv(sub_z)
    assert D_kg == 2
    rI, rB = [r // d1 for r in pr], [r % d1 for r in pr]
    cJ, cC = [c // d2 for c in pc], [c % d2 for c in pc]
    out.append("private def kg3_k1_rowM_int : Fin 27 → List (Fin 27 × Int) :=")
    out.append("  " + lean_sparse_int_rows(sub_z, transpose=False).replace("\n", "\n  "))
    out.append("private def kg3_k1_colN_int : Fin 27 → List (Fin 27 × Int) :=")
    out.append("  " + lean_sparse_int_rows(inv_z, transpose=True).replace("\n", "\n  "))
    out.append("/-- Koszul `K₁` (`27 × 27`, `M * N = 2 • I`) over ANY field `K` with `char K ≠ 2`: `R_K(kg3) ≥ 14`. -/")
    out.append("theorem kg3_charNe2_rank_ge_14 {K : Type} [CField K]")
    out.append("    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K kg3) 14 :=")
    out.append("  rankGE_sparse_koszul_m0_charNe kg3 2 h2")
    out.append(f"    {lean_fin_vec(rI, 27, 3)}")
    out.append(f"    {lean_fin_vec(rB, 27, 9)}")
    out.append(f"    {lean_fin_vec(cJ, 27, 3)}")
    out.append(f"    {lean_fin_vec(cC, 27, 9)}")
    out.append("    kg3_k1_rowM_int kg3_k1_colN_int (by decide)")
    out.append("/-- Koszul `K₁` certificate over `F3`: `R_{F3}(kg3) ≥ 14`. -/")
    out.append("theorem kg3_f3_rank_ge_14 : RankGE F3 (mapTensor intToF3 kg3) 14 := by")
    out.append("  rw [← liftInt_F3_eq]; exact kg3_charNe2_rank_ge_14 intToRing_F3_two_ne_zero")
    out.append("/-- Integer rank lower bound via `intToF3`: `R_ℤ(kg3) ≥ 14`. -/")
    out.append("theorem kg3_int_rank_ge_14 : RankGE Int kg3 14 :=")
    out.append("  rank_ge_of_hom intToF3 kg3_f3_rank_ge_14")
    out.append("/-- Direct rational Koszul `K₁` certificate: `R_ℚ(kg3) ≥ 14`. -/")
    out.append("theorem kg3_Q_rank_ge_14 : RankGE Q (mapTensor intToQ kg3) 14 := by")
    out.append("  rw [← liftInt_Q_eq]; exact kg3_charNe2_rank_ge_14 (intToRing_Q_ne_zero 2 (by omega))")
    out.append("")

    # 3c. uk3_core >= 8 -> uk3 >= 10 over ANY field of char != 2
    Tuk_z = zero_slice(st.build_structured_tensor("uk", 3), 0, 5)
    d0, _, d2 = Tuk_z.dims
    k1_uk_z: Dict[Tuple[int, int], int] = {}
    k1_uk: Dict[Tuple[int, int], int] = {}
    for a in range(d0):
        for c in range(d2):
            u = [Tuk_z.entries.get((a, b, c), 0) for b in range(3)]
            if any(u):
                for i, j, val in skew3_entries(*u):
                    if val != 0:
                        k1_uk_z[(i * d0 + a, j * d2 + c)] = val
                    if val % 3 != 0:
                        k1_uk[(i * d0 + a, j * d2 + c)] = val % 3
    pr, pc, _, _ = find_submatrix_inv_f3(k1_uk, 3 * d0, 3 * d2, 15)
    sub_z = [[k1_uk_z.get((r, c), 0) for c in pc] for r in pr]
    D_uk, inv_z = int_scaled_inv(sub_z)
    assert D_uk == 2
    rI, rA = [r // d0 for r in pr], [r % d0 for r in pr]
    cJ, cC = [c // d2 for c in pc], [c % d2 for c in pc]
    out.append("private def uk3_core_k1_rowM_int : Fin 15 → List (Fin 15 × Int) :=")
    out.append("  " + lean_sparse_int_rows(sub_z, transpose=False).replace("\n", "\n  "))
    out.append("private def uk3_core_k1_colN_int : Fin 15 → List (Fin 15 × Int) :=")
    out.append("  " + lean_sparse_int_rows(inv_z, transpose=True).replace("\n", "\n  "))
    out.append("/-- Koszul `K₁` (`15 × 15`, `M * N = 2 • I`) over ANY field `K` with `char K ≠ 2`: `R_K(uk3_core) ≥ 8`. -/")
    out.append("theorem uk3_core_charNe2_rank_ge_8 {K : Type} [CField K]")
    out.append("    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K uk3_core) 8 :=")
    out.append("  rankGE_sparse_koszul_m1_charNe uk3_core 2 h2")
    out.append(f"    {lean_fin_vec(rI, 15, 3)}")
    out.append(f"    {lean_fin_vec(rA, 15, 6)}")
    out.append(f"    {lean_fin_vec(cJ, 15, 3)}")
    out.append(f"    {lean_fin_vec(cC, 15, 9)}")
    out.append("    uk3_core_k1_rowM_int uk3_core_k1_colN_int (by decide)")
    out.append("/-- Combined peeling + Koszul `K₁` over ANY field `K` with `char K ≠ 2`: `R_K(uk3) ≥ 10`. -/")
    out.append("theorem uk3_charNe2_rank_ge_10 {K : Type} [CField K]")
    out.append("    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K uk3) 10 :=")
    out.append("  uk3_peel_to_uk3_core (K := K) (r := 8) (uk3_core_charNe2_rank_ge_8 h2)")
    out.append("/-- Koszul `K₁` certificate over `F3`: `R_{F3}(uk3_core) ≥ 8`. -/")
    out.append("theorem uk3_core_f3_rank_ge_8 : RankGE F3 (mapTensor intToF3 uk3_core) 8 := by")
    out.append("  rw [← liftInt_F3_eq]; exact uk3_core_charNe2_rank_ge_8 intToRing_F3_two_ne_zero")
    out.append("/-- Combined peeling + Koszul `K₁` theorem over `F3`: `R_{F3}(uk3) ≥ 10`. -/")
    out.append("theorem uk3_f3_rank_ge_10 : RankGE F3 (mapTensor intToF3 uk3) 10 := by")
    out.append("  rw [← liftInt_F3_eq]; exact uk3_charNe2_rank_ge_10 intToRing_F3_two_ne_zero")
    out.append("/-- Integer rank lower bound via `intToF3`: `R_ℤ(uk3) ≥ 10`. -/")
    out.append("theorem uk3_int_rank_ge_10 : RankGE Int uk3 10 :=")
    out.append("  rank_ge_of_hom intToF3 uk3_f3_rank_ge_10")
    out.append("/-- Direct rational Koszul `K₁` certificate: `R_ℚ(uk3_core) ≥ 8`. -/")
    out.append("theorem uk3_core_Q_rank_ge_8 : RankGE Q (mapTensor intToQ uk3_core) 8 := by")
    out.append("  rw [← liftInt_Q_eq]; exact uk3_core_charNe2_rank_ge_8 (intToRing_Q_ne_zero 2 (by omega))")
    out.append("/-- Combined peeling + Koszul `K₁` theorem directly over `Q`: `R_ℚ(uk3) ≥ 10`. -/")
    out.append("theorem uk3_Q_rank_ge_10 : RankGE Q (mapTensor intToQ uk3) 10 := by")
    out.append("  rw [← liftInt_Q_eq]; exact uk3_charNe2_rank_ge_10 (intToRing_Q_ne_zero 2 (by omega))")
    out.append("")

    # =========================================================================
    # SECTION 3d: Complete n=2 Classification (19/19 families over ANY field K!)
    # =========================================================================
    out.append("/-! ## 3d. Complete `n = 2` Arbitrary-Field (`[CField K]`) Lower-Bound Classification (19/19) -/")
    out.append("")

    # 10 lossless peeling closures to 0
    for op, target_lb in [
        ("uu", 4), ("ut", 4), ("kt", 1), ("ul", 5), ("uk", 3),
        ("ug", 6), ("gt", 6), ("kg", 4), ("sk", 3), ("kk", 1),
    ]:
        T = st.build_structured_tensor(op, 2)
        _, cost, steps, _ = peeling.recursive_lossless_peel(T, q=3)
        assert cost == target_lb, f"{op}2 peel cost {cost} != {target_lb}"
        cur = T
        peel_calls = []
        for s in steps:
            zs, N = find_peel_z_and_inv(cur, s.mode_x, s.idx_x, s.mode_y, s.idxs_y)
            peel_calls.append(emit_peel_step_apply(s.mode_x, s.idx_x, s.mode_y, s.idxs_y, zs, N, cur.dims))
            cur = zero_slice(cur, s.mode_x, s.idx_x)
        assert len(cur.entries) == 0
        nested_expr = "0"
        for s in reversed(steps):
            nested_expr = f"({s.rank_r0} + {nested_expr})"
        out.append(f"/-- Over ANY field `K`, `R_K({op}2) ≥ {target_lb}` (complete Winograd peeling closure). -/")
        out.append(f"theorem {op}2_rank_ge_{target_lb} {{K : Type}} [CField K] : RankGE K (liftInt K {op}2) {target_lb} := by")
        out.append(f"  change RankGE K (liftInt K {op}2) {nested_expr}")
        for call in peel_calls:
            out.append(f"  exact {call} (by")
        out.append("    exact rankGE_zero _")
        out.append("  " + ")" * len(peel_calls))
        out.append("")

    # 2 lossless peel (+2) + unimodular 3x3 mode-1 flattening closures (us2, uw2)
    for op in ("us", "uw"):
        T = st.build_structured_tensor(op, 2)
        _, cost, steps, _ = peeling.recursive_lossless_peel(T, q=3)
        assert cost == 2 and len(steps) == 1
        s = steps[0]
        zs, N = find_peel_z_and_inv(T, s.mode_x, s.idx_x, s.mode_y, s.idxs_y)
        peel_call = emit_peel_step_apply(s.mode_x, s.idx_x, s.mode_y, s.idxs_y, zs, N, T.dims)
        cur = zero_slice(T, s.mode_x, s.idx_x)
        d0, d1, d2 = cur.dims
        rows_m1 = {(b, a * d2 + c): v for (a, b, c), v in cur.entries.items()}
        pr, pc, _, _ = find_submatrix_inv_f3(rows_m1, d1, d0 * d2, 3)
        sub_z = [[rows_m1.get((r, c), 0) for c in pc] for r in pr]
        D_u, inv_z = int_scaled_inv(sub_z)
        assert D_u == 1
        colA = [c // d2 for c in pc]
        colC = [c % d2 for c in pc]
        out.append(f"private def {op}2_core_rowM_int : Fin 3 → List (Fin 3 × Int) :=")
        out.append("  " + lean_sparse_int_rows(sub_z, transpose=False).replace("\n", "\n  "))
        out.append(f"private def {op}2_core_colN_int : Fin 3 → List (Fin 3 × Int) :=")
        out.append("  " + lean_sparse_int_rows(inv_z, transpose=True).replace("\n", "\n  "))
        out.append(f"/-- Over ANY field `K`, `R_K({op}2) ≥ 5` (lossless peel +2 and unimodular `3 × 3` mode-1 flattening). -/")
        out.append(f"theorem {op}2_rank_ge_5 {{K : Type}} [CField K] : RankGE K (liftInt K {op}2) 5 := by")
        out.append(f"  change RankGE K (liftInt K {op}2) (2 + 3)")
        out.append(f"  exact {peel_call} (by")
        out.append(f"    exact rankGE_sparse_flat_m1_charNe _ 1 (intToRing_one_ne_zero K)")
        out.append(f"      {lean_fin_vec(pr, 3, d1)}")
        out.append(f"      {lean_fin_vec(colA, 3, d0)}")
        out.append(f"      {lean_fin_vec(colC, 3, d2)}")
        out.append(f"      {op}2_core_rowM_int {op}2_core_colN_int (by decide)")
        out.append("  )")
        out.append("")

    # 7 unimodular (D=1) Koszul K1 closures (st2, wt2, sg2, wg2, ss2, sw2, ww2)
    for op, target_M, target_lb in [
        ("st", 8, 4), ("wt", 8, 4), ("sg", 12, 6), ("wg", 12, 6),
        ("ss", 9, 5), ("sw", 9, 5), ("ww", 9, 5),
    ]:
        T = st.build_structured_tensor(op, 2)
        d0, d1, d2 = T.dims
        assert d0 == 3
        k1_z: Dict[Tuple[int, int], int] = {}
        for b in range(d1):
            for c in range(d2):
                u = [T.entries.get((a, b, c), 0) for a in range(3)]
                if any(u):
                    for i, j, val in skew3_entries(*u):
                        if val != 0:
                            k1_z[(i * d1 + b, j * d2 + c)] = val
        pr, pc, _, _ = find_submatrix_inv_f3({k: v % 3 for k, v in k1_z.items() if v % 3 != 0}, 3 * d1, 3 * d2, target_M)
        sub_z = [[k1_z.get((r, c), 0) for c in pc] for r in pr]
        D_k, inv_z = int_scaled_inv(sub_z)
        assert D_k == 1
        rI, rB = [r // d1 for r in pr], [r % d1 for r in pr]
        cJ, cC = [c // d2 for c in pc], [c % d2 for c in pc]
        out.append(f"private def {op}2_k1_rowM_int : Fin {target_M} → List (Fin {target_M} × Int) :=")
        out.append("  " + lean_sparse_int_rows(sub_z, transpose=False).replace("\n", "\n  "))
        out.append(f"private def {op}2_k1_colN_int : Fin {target_M} → List (Fin {target_M} × Int) :=")
        out.append("  " + lean_sparse_int_rows(inv_z, transpose=True).replace("\n", "\n  "))
        out.append(f"/-- Over ANY field `K`, `R_K({op}2) ≥ {target_lb}` (unimodular `{target_M} × {target_M}` Koszul `K₁`). -/")
        out.append(f"theorem {op}2_rank_ge_{target_lb} {{K : Type}} [CField K] : RankGE K (liftInt K {op}2) {target_lb} :=")
        out.append(f"  rankGE_sparse_koszul_m0_charNe {op}2 1 (intToRing_one_ne_zero K)")
        out.append(f"    {lean_fin_vec(rI, target_M, 3)}")
        out.append(f"    {lean_fin_vec(rB, target_M, d1)}")
        out.append(f"    {lean_fin_vec(cJ, target_M, 3)}")
        out.append(f"    {lean_fin_vec(cC, target_M, d2)}")
        out.append(f"    {op}2_k1_rowM_int {op}2_k1_colN_int (by decide)")
        out.append("")

    # =========================================================================
    # SECTION 4: Kernel-Checked Witnesses over Any Ring, Char=2, Char!=2, F2, F3, Q
    # =========================================================================
    out.append("/-! ## 4. Kernel-Checked Rank Witnesses (Any Ring, `char = 2`, `char ≠ 2`, `F2`, `F3`, `Q`) -/")
    out.append("")

    w_dir = REPO_ROOT / "runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/witnesses"
    json_witness_specs = [
        ("kk3_f2_r8", "kk3", "kk", 3, 2, 8, []),
        ("ss2_f3_r5", "ss2", "ss", 2, 3, 5, []),
        ("uk3_f3_r10", "uk3", "uk", 3, 3, 10, []),
        ("st3_f3_r10", "st3", "st", 3, 3, 10, []),
        ("kt4_d2_f2_r10", "kt4_d2_f2", "kt", 4, 2, 10, [(0, 0), (0, 2)]),
        ("kt4_d2_f3_r10", "kt4_d2_f3", "kt", 4, 3, 10, [(0, 0), (0, 3)]),
    ]
    for wid, tensor_name, op, n, q, rank, steps in json_witness_specs:
        _, terms = load_json_witness_terms(w_dir / f"{wid}.json", st.build_structured_tensor(op, n), steps)
        assert len(terms) == rank
        fq = "F2" if q == 2 else "F3"
        hom = "intToF2" if q == 2 else "intToF3"
        bridge = "hasRank_F2_of_sparse" if q == 2 else "hasRank_F3_of_sparse"
        thm_name = f"{tensor_name}_f{q}_hasRank_{rank}" if not tensor_name.endswith(f"_f{q}") else f"{tensor_name}_hasRank_{rank}"
        out.append(f"private def {wid}_terms : List SparseTerm :=")
        out.append(lean_sparse_terms(terms))
        if wid == "kk3_f2_r8":
            out.append("/-- Explicit rank-8 decomposition of `kk3` over ANY ring `K` with `char K = 2` (kernel-verified). -/")
            out.append("theorem kk3_char2_hasRank_8 {K : Type} [CRing K]")
            out.append("    (h2 : (intToRing K).toFun 2 = CRing.zero) : HasRank K (liftInt K kk3) 8 :=")
            out.append("  hasRank_char2_of_sparse h2 kk3 kk3_f2_r8_terms (by decide)")
            out.append("/-- Explicit rank-8 decomposition of `kk3` over `F2` (corollary of `kk3_char2_hasRank_8`). -/")
            out.append("theorem kk3_f2_hasRank_8 : HasRank F2 (mapTensor intToF2 kk3) 8 := by")
            out.append("  rw [← liftInt_F2_eq]; exact kk3_char2_hasRank_8 intToRing_F2_two_eq_zero")
            out.append("")
        else:
            out.append(f"/-- Explicit rank-{rank} decomposition of `{tensor_name}` over `{fq}` (kernel-verified). -/")
            out.append(f"theorem {thm_name} : HasRank {fq} (mapTensor {hom} {tensor_name}) {rank} :=")
            out.append(f"  {bridge} {tensor_name} {wid}_terms (by decide)")
            out.append("")

    # Trivial 3x3 -> rank <= 9 upper bound for kk3 over EVERY commutative ring R
    out.append("/-- Trivial `3 × 3` upper bound: `R_R(kk3) ≤ 9` over EVERY commutative ring `R`. -/")
    out.append("theorem kk3_hasRank_9 {R : Type} [CRing R] : HasRank R (liftInt R kk3) 9 :=")
    out.append("  hasRank_trivial_d0_d1 (liftInt R kk3)")
    out.append("")

    # Integer (D = 1) rank-6 scheme for kt3 from flip-cpd -> holds over EVERY commutative ring R!
    q_dir = REPO_ROOT / "work/ref/flip-cpd/data/schemes_paper"
    D_kt3, kt3_terms = parse_flip_cpd_q(q_dir / "kt-333-rank6-rec-0-0-0-z.txt", st.build_structured_tensor("kt", 3))
    assert D_kt3 == 1 and len(kt3_terms) == 6
    out.append("private def kt3_z_r6_terms : List SparseTerm :=")
    out.append(lean_sparse_terms(kt3_terms))
    out.append("/-- Exact integer (`D = 1`) rank-6 decomposition of `kt3` over EVERY commutative ring `R`. -/")
    out.append("theorem kt3_hasRank_6 {R : Type} [CRing R] : HasRank R (liftInt R kt3) 6 :=")
    out.append("  hasRank_anyRing_of_sparse kt3 kt3_z_r6_terms (by decide)")
    out.append("")

    # Dyadic (D = 2) witnesses from flip-cpd -> hold over EVERY field K with char K ≠ 2!
    q_specs = [
        ("ss2_Q_r5", "ss2", "ss", 2, 5, "ss-222-rank5-rec-0-2-0-q.txt", False),
        ("uk3_Q_r10", "uk3", "uk", 3, 10, "uk-333-rank10-rec-0-3-0-q.txt", False),
        ("st3_Q_r10", "st3", "st", 3, 10, "st-333-rank10-rec-0-3-0-q.txt", False),
        ("kg3_Q_r14", "kg3", "kg", 3, 14, "kg-333-rank14-rec-0-0-0-q.txt", True),
    ]
    for qid, tensor_name, op, n, rank, fname, emit_f3 in q_specs:
        D, terms = parse_flip_cpd_q(q_dir / fname, st.build_structured_tensor(op, n))
        assert len(terms) == rank and D == 2
        out.append(f"private def {qid}_terms : List SparseTerm :=")
        out.append(lean_sparse_terms(terms))
        out.append(f"/-- Exact dyadic (`D = 2`) rank-{rank} decomposition of `{tensor_name}` over ANY field `K` with `char K ≠ 2`. -/")
        out.append(f"theorem {tensor_name}_charNe2_hasRank_{rank} {{K : Type}} [CField K]")
        out.append(f"    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K {tensor_name}) {rank} :=")
        out.append(f"  hasRank_charNe_of_sparse {tensor_name} 2 h2 {qid}_terms (by decide)")
        out.append(f"/-- Exact dyadic (`D = 2`) rank-{rank} decomposition of `{tensor_name}` over `Q` (corollary). -/")
        out.append(f"theorem {tensor_name}_Q_hasRank_{rank} : HasRank Q (mapTensor intToQ {tensor_name}) {rank} := by")
        out.append(f"  rw [← liftInt_Q_eq]; exact {tensor_name}_charNe2_hasRank_{rank} (intToRing_Q_ne_zero 2 (by omega))")
        out.append("")
        if emit_f3:
            out.append(f"/-- Exact rank-{rank} decomposition of `{tensor_name}` over `F3` (corollary of `{tensor_name}_charNe2_hasRank_{rank}`). -/")
            out.append(f"theorem {tensor_name}_f3_hasRank_{rank} : HasRank F3 (mapTensor intToF3 {tensor_name}) {rank} := by")
            out.append(f"  rw [← liftInt_F3_eq]; exact {tensor_name}_charNe2_hasRank_{rank} intToRing_F3_two_ne_zero")
            out.append("")

    # =========================================================================
    # SECTION 5: Headline Self-Contained Category A Theorems
    # =========================================================================
    out.append("/-! ## 5. Headline Self-Contained Category A Theorems -/")
    out.append("")
    out.append("/-- **Category A Characteristic-2 Rank Drop (`kk3_char2_drop`)**:")
    out.append("100% kernel-verified separation: `R_{F2}(kk3) ≤ 8` while `R_{F3}(kk3) ≥ 9` (and `R_ℚ(kk3) ≥ 9`). -/")
    out.append("theorem kk3_char2_drop :")
    out.append("    HasRank F2 (mapTensor intToF2 kk3) 8 ∧ RankGE F3 (mapTensor intToF3 kk3) 9 :=")
    out.append("  ⟨kk3_f2_hasRank_8, kk3_f3_rank_ge_9⟩")
    out.append("")
    out.append("/-- **Category A Full All-Fields Dichotomy for `kk3` (Characteristic 2)**:")
    out.append("For ANY field `K` with `char K = 2`, `R_K(kk3) = 8`. -/")
    out.append("theorem kk3_char2_exact_rank_8 {K : Type} [CField K]")
    out.append("    (h2 : (intToRing K).toFun 2 = CRing.zero) :")
    out.append("    HasRank K (liftInt K kk3) 8 ∧ RankGE K (liftInt K kk3) 8 :=")
    out.append("  ⟨kk3_char2_hasRank_8 h2, kk3_char2_rank_ge_8 h2⟩")
    out.append("")
    out.append("/-- **Category A Full All-Fields Dichotomy for `kk3` (Characteristic ≠ 2)**:")
    out.append("For ANY field `K` with `char K ≠ 2`, `R_K(kk3) = 9`. -/")
    out.append("theorem kk3_charNe2_exact_rank_9 {K : Type} [CField K]")
    out.append("    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :")
    out.append("    HasRank K (liftInt K kk3) 9 ∧ RankGE K (liftInt K kk3) 9 :=")
    out.append("  ⟨kk3_hasRank_9, kk3_charNe2_rank_ge_9 h2⟩")
    out.append("")
    out.append("/-- **Category A Exact `F2` Rank Closure (`kk3_f2_exact_rank_8`)**:")
    out.append("100% kernel-verified exact rank over `F2`: `R_{F2}(kk3) = 8`. -/")
    out.append("theorem kk3_f2_exact_rank_8 :")
    out.append("    HasRank F2 (mapTensor intToF2 kk3) 8 ∧ RankGE F2 (mapTensor intToF2 kk3) 8 :=")
    out.append("  ⟨kk3_f2_hasRank_8, kk3_f2_rank_ge_8⟩")
    out.append("")
    out.append("/-- **Category A Exact `char ≠ 2` Rank Closure (`ss2_charNe2_exact_rank_5`)**:")
    out.append("For ANY field `K` with `char K ≠ 2`, `R_K(ss2) = 5`. -/")
    out.append("theorem ss2_charNe2_exact_rank_5 {K : Type} [CField K]")
    out.append("    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :")
    out.append("    HasRank K (liftInt K ss2) 5 ∧ RankGE K (liftInt K ss2) 5 :=")
    out.append("  ⟨ss2_charNe2_hasRank_5 h2, ss2_rank_ge_5⟩")
    out.append("")
    out.append("/-- **Category A Exact `char ≠ 2` Rank Closure (`kt3_charNe2_exact_rank_6`)**:")
    out.append("For ANY field `K` with `char K ≠ 2`, `R_K(kt3) = 6`. -/")
    out.append("theorem kt3_charNe2_exact_rank_6 {K : Type} [CField K]")
    out.append("    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :")
    out.append("    HasRank K (liftInt K kt3) 6 ∧ RankGE K (liftInt K kt3) 6 :=")
    out.append("  ⟨kt3_hasRank_6, kt3_charNe2_rank_ge_6 h2⟩")
    out.append("")
    out.append("/-- **Category A Exact `char ≠ 2` Rank Closure (`uk3_charNe2_exact_rank_10`)**:")
    out.append("For ANY field `K` with `char K ≠ 2`, `R_K(uk3) = 10`. -/")
    out.append("theorem uk3_charNe2_exact_rank_10 {K : Type} [CField K]")
    out.append("    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :")
    out.append("    HasRank K (liftInt K uk3) 10 ∧ RankGE K (liftInt K uk3) 10 :=")
    out.append("  ⟨uk3_charNe2_hasRank_10 h2, uk3_charNe2_rank_ge_10 h2⟩")
    out.append("")
    out.append("/-- **Category A Exact `char ≠ 2` Rank Closure (`kg3_charNe2_exact_rank_14`)**:")
    out.append("For ANY field `K` with `char K ≠ 2`, `R_K(kg3) = 14`. -/")
    out.append("theorem kg3_charNe2_exact_rank_14 {K : Type} [CField K]")
    out.append("    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :")
    out.append("    HasRank K (liftInt K kg3) 14 ∧ RankGE K (liftInt K kg3) 14 :=")
    out.append("  ⟨kg3_charNe2_hasRank_14 h2, kg3_charNe2_rank_ge_14 h2⟩")
    out.append("")
    out.append("/-- **Category A Exact `F3` Rank Closure (`uk3_f3_exact_rank_10`)**:")
    out.append("100% kernel-verified exact rank over `F3`: `R_{F3}(uk3) = 10`. -/")
    out.append("theorem uk3_f3_exact_rank_10 :")
    out.append("    HasRank F3 (mapTensor intToF3 uk3) 10 ∧ RankGE F3 (mapTensor intToF3 uk3) 10 :=")
    out.append("  ⟨uk3_f3_hasRank_10, uk3_f3_rank_ge_10⟩")
    out.append("")
    out.append("/-- **Category A Exact `Q` Rank Closure (`uk3_Q_exact_rank_10`)**:")
    out.append("100% kernel-verified exact rank over `Q`: `R_ℚ(uk3) = 10`. -/")
    out.append("theorem uk3_Q_exact_rank_10 :")
    out.append("    HasRank Q (mapTensor intToQ uk3) 10 ∧ RankGE Q (mapTensor intToQ uk3) 10 :=")
    out.append("  ⟨uk3_Q_hasRank_10, uk3_Q_rank_ge_10⟩")
    out.append("")
    out.append("/-- **Category A Exact `F3` Rank Closure (`kg3_f3_exact_rank_14`)**:")
    out.append("100% kernel-verified exact rank over `F3`: `R_{F3}(kg3) = 14`. -/")
    out.append("theorem kg3_f3_exact_rank_14 :")
    out.append("    HasRank F3 (mapTensor intToF3 kg3) 14 ∧ RankGE F3 (mapTensor intToF3 kg3) 14 :=")
    out.append("  ⟨kg3_f3_hasRank_14, kg3_f3_rank_ge_14⟩")
    out.append("")
    out.append("/-- **Category A Exact `Q` Rank Closure (`kg3_Q_exact_rank_14`)**:")
    out.append("100% kernel-verified exact rank over `Q`: `R_ℚ(kg3) = 14`. -/")
    out.append("theorem kg3_Q_exact_rank_14 :")
    out.append("    HasRank Q (mapTensor intToQ kg3) 14 ∧ RankGE Q (mapTensor intToQ kg3) 14 :=")
    out.append("  ⟨kg3_Q_hasRank_14, kg3_Q_rank_ge_14⟩")
    out.append("")
    out.append("end StructuredMM.LowerBounds")
    out.append("")

    dest = REPO_ROOT / "formal/StructuredMM/LowerBounds/Certificates.lean"
    dest.write_text("\n".join(out))
    print(f"Wrote {dest} ({len(out)} lines)")


if __name__ == "__main__":
    main()
