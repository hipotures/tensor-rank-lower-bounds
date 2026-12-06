#!/usr/bin/env python3
"""Export self-contained algebraic lower-bound certificates (`algebraic_py_certificates.json`).

Serializes explicit peeling chains, integer mode projections `pi`, flattening /
Koszul submatrix row/column indices, prime `p` (`2` or `3`), and explicit
mod-`p` right inverses `N` for EVERY remaining non-Lean `Py` lower bound across
`n = 3` and `n = 4` (including `kg4` over `F2` and `Q` via `det_Z != 0` mod 2!).

Zero third-party dependencies (pure Python 3 stdlib + `code/structured_tensors.py`
and `code/peeling.py`). Output is independently verified in < 3s by
`tools/verify_proof_bundle.py --verify-py-certs`.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import random
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO_ROOT / "code"))

import peeling
import structured_tensors as st


def gf_inv(mat: List[List[int]], q: int) -> List[List[int]]:
    n = len(mat)
    A = [
        [mat[i][j] % q for j in range(n)] + [1 if i == j else 0 for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = next((r for r in range(col, n) if A[r][col] % q != 0), None)
        assert piv is not None, f"Singular matrix mod {q}"
        A[col], A[piv] = A[piv], A[col]
        inv_p = pow(A[col][col], -1, q)
        A[col] = [(x * inv_p) % q for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [(A[r][c] - f * A[col][c]) % q for c in range(2 * n)]
    return [row[n:] for row in A]


def find_full_rank_submatrix_and_inv(
    rows_sparse: List[Dict[int, int]],
    n_cols: int,
    q: int,
    target_rank: int,
) -> Optional[Tuple[List[int], List[int], List[List[int]]]]:
    """Find `target_rank` pivot rows & cols with `M_sub * N = I (mod q)`."""
    n_rows = len(rows_sparse)
    if n_rows < target_rank or n_cols < target_rank:
        return None

    # Sparse/bitset-accelerated Gaussian elimination to locate pivot rows & cols
    basis: Dict[int, Dict[int, int]] = {}
    piv_rows: List[int] = []
    piv_cols: List[int] = []

    if q == 2:
        basis_bits: Dict[int, int] = {}
        for r_idx, row_d in enumerate(rows_sparse):
            bits = 0
            for c, v in row_d.items():
                if v & 1:
                    bits |= 1 << c
            while bits:
                lsb = bits & -bits
                c = lsb.bit_length() - 1
                if c in basis_bits:
                    bits ^= basis_bits[c]
                else:
                    basis_bits[c] = bits
                    piv_rows.append(r_idx)
                    piv_cols.append(c)
                    break
            if len(piv_rows) == target_rank:
                break
    else:
        for r_idx, row_d in enumerate(rows_sparse):
            cur = {c: v % q for c, v in row_d.items() if v % q != 0}
            while cur:
                c = min(cur.keys())
                if c in basis:
                    b_row = basis[c]
                    f = cur[c]
                    for bc, bv in b_row.items():
                        nv = (cur.get(bc, 0) - f * bv) % q
                        if nv:
                            cur[bc] = nv
                        elif bc in cur:
                            del cur[bc]
                else:
                    inv_p = pow(cur[c], -1, q)
                    basis[c] = {k: (v * inv_p) % q for k, v in cur.items()}
                    piv_rows.append(r_idx)
                    piv_cols.append(c)
                    break
            if len(piv_rows) == target_rank:
                break

    if len(piv_rows) < target_rank:
        return None

    # Note: piv_cols from row reduction are guaranteed linearly independent on piv_rows!
    # Double-check & compute exact mod-q inverse of M[piv_rows, piv_cols].
    sub = [[rows_sparse[r].get(c, 0) % q for c in piv_cols] for r in piv_rows]
    inv = gf_inv(sub, q)
    # Zero-trust verification
    for i in range(target_rank):
        for j in range(target_rank):
            s = sum(sub[i][k] * inv[k][j] for k in range(target_rank)) % q
            assert s == (1 if i == j else 0)
    return piv_rows, piv_cols, inv


def build_koszul_sparse_rows(
    T: st.IntTensor, mode: int, p: int, q: int, proj: Optional[List[List[int]]] = None
) -> Tuple[List[Dict[int, int]], List[Tuple[List[int], int]], List[Tuple[List[int], int]]]:
    """Build sparse rows of Koszul K_p along `mode` (with optional integer projection `proj`)."""
    perm = [mode] + [m for m in range(3) if m != mode]
    Tp = st.permute_tensor(T, perm)
    if proj is not None:
        Tp = st.project_mode0(Tp, proj, q)
    d0, d1, d2 = Tp.dims
    comb_p = [list(x) for x in itertools.combinations(range(d0), p)]
    comb_p1 = [list(x) for x in itertools.combinations(range(d0), p + 1)]
    idx_p1 = {tuple(c): i for i, c in enumerate(comb_p1)}

    by_ab: Dict[Tuple[int, int], List[Tuple[int, int]]] = {}
    for (a, b, c), val in Tp.entries.items():
        vm = val % q
        if vm:
            by_ab.setdefault((a, b), []).append((c, vm))

    row_labels: List[Tuple[List[int], int]] = []
    col_labels: List[Tuple[List[int], int]] = [(J, c) for J in comb_p1 for c in range(d2)]
    rows_sparse: List[Dict[int, int]] = []

    for I in comb_p:
        I_set = set(I)
        wedges: List[Tuple[int, int, int]] = []
        for a in range(d0):
            if a in I_set:
                continue
            pos = sum(1 for x in I if x < a)
            J = tuple(I[:pos] + [a] + I[pos:])
            sgn = 1 if (pos % 2 == 0) else (q - 1)
            wedges.append((a, idx_p1[J], sgn))
        for b in range(d1):
            row_labels.append((I, b))
            rd: Dict[int, int] = {}
            for a, j_idx, sgn in wedges:
                ents = by_ab.get((a, b))
                if not ents:
                    continue
                base = j_idx * d2
                for c, vm in ents:
                    col = base + c
                    nv = (rd.get(col, 0) + sgn * vm) % q
                    if nv:
                        rd[col] = nv
                    elif col in rd:
                        del rd[col]
            rows_sparse.append(rd)
    return rows_sparse, row_labels, col_labels


def find_peel_cert_dict(
    T: st.IntTensor, mx: int, ix: int, my: int, iys: Sequence[int], q: int
) -> Tuple[dict, st.IntTensor]:
    """Verify a corner peel step mod q and emit explicit `(idxs_z, inv_N)` cert."""
    mz = ({0, 1, 2} - {mx, my}).pop()
    r0 = len(iys)
    dz = T.dims[mz]

    def get_e(x: int, y: int, z: int) -> int:
        c = [0, 0, 0]
        c[mx], c[my], c[mz] = x, y, z
        return T.entries.get((c[0], c[1], c[2]), 0) % q

    # Check corner condition mod q
    for (a, b, c), v in T.entries.items():
        if v % q == 0:
            continue
        coord = (a, b, c)
        if coord[my] in iys:
            assert coord[mx] == ix, f"Corner condition violated at {coord}"

    # Build r0 x dz matrix and find r0 pivot columns
    mat_cols = [[get_e(ix, y, z) for z in range(dz)] for y in iys]
    rows_sp = [{z: mat_cols[s][z] for z in range(dz) if mat_cols[s][z] != 0} for s in range(r0)]
    res = find_full_rank_submatrix_and_inv(rows_sp, dz, q, r0)
    assert res is not None, f"Peel submatrix singular mod {q}"
    pr, pc, inv_N = res
    assert pr == list(range(r0))
    step_dict = {
        "mode_x": mx,
        "idx_x": ix,
        "mode_y": my,
        "idxs_y": list(iys),
        "idxs_z": list(pc),
        "rank_r0": r0,
        "inv_N": inv_N,
    }
    new_entries = {k: v for k, v in T.entries.items() if k[mx] != ix}
    return step_dict, st.IntTensor(T.name, T.dims, new_entries)


def search_koszul_cert(
    T: st.IntTensor,
    mode: int,
    p: int,
    q: int,
    target_rank: int,
    proj_dim: Optional[int],
    seed: int = 20261206,
    max_trials: int = 60,
) -> dict:
    """Find an explicit (full or projected) Koszul K_p submatrix of rank `target_rank` mod q."""
    d_mode = T.dims[mode]
    if proj_dim is None or d_mode <= proj_dim:
        rows_sp, r_lbls, c_lbls = build_koszul_sparse_rows(T, mode, p, q, proj=None)
        res = find_full_rank_submatrix_and_inv(rows_sp, len(c_lbls), q, target_rank)
        assert res is not None, f"Full K_{p} on {T.name} mode {mode} q={q} failed target_rank={target_rank}"
        pr, pc, inv = res
        return {
            "core_method": "koszul",
            "mode": mode,
            "p": p,
            "proj_matrix": None,
            "submatrix_rank": target_rank,
            "divisor": st.math.comb(d_mode - 1, p),
            "row_indices": [r_lbls[i] for i in pr],
            "col_indices": [c_lbls[j] for j in pc],
            "inv_rows_compact": ["".join(str(v) for v in row) for row in inv],
        }

    # Try coordinate subsets first, then seeded integer projections in {0, 1, ..., q-1}
    rng = random.Random(seed)
    candidates: List[List[List[int]]] = []
    if st.math.comb(d_mode, proj_dim) <= 20:
        for subset in itertools.combinations(range(d_mode), proj_dim):
            P = [[1 if j == idx else 0 for j in range(d_mode)] for idx in subset]
            candidates.append(P)
    for _ in range(max_trials):
        P = [[rng.randrange(q) for _ in range(d_mode)] for _ in range(proj_dim)]
        candidates.append(P)

    for P in candidates:
        rows_sp, r_lbls, c_lbls = build_koszul_sparse_rows(T, mode, p, q, proj=P)
        res = find_full_rank_submatrix_and_inv(rows_sp, len(c_lbls), q, target_rank)
        if res is not None:
            pr, pc, inv = res
            return {
                "core_method": "koszul",
                "mode": mode,
                "p": p,
                "proj_matrix": P,
                "submatrix_rank": target_rank,
                "divisor": st.math.comb(proj_dim - 1, p),
                "row_indices": [r_lbls[i] for i in pr],
                "col_indices": [c_lbls[j] for j in pc],
                "inv_rows_compact": ["".join(str(v) for v in row) for row in inv],
            }
    raise RuntimeError(
        f"Failed to find projected K_{p} (proj_dim={proj_dim}) rank {target_rank} for {T.name} mode {mode} q={q}"
    )


def build_flattening_cert(T: st.IntTensor, mode: int, q: int, target_rank: int) -> dict:
    perm = [mode] + [m for m in range(3) if m != mode]
    Tp = st.permute_tensor(T, perm)
    d0, d1, d2 = Tp.dims
    rows_sp: List[Dict[int, int]] = [{} for _ in range(d0)]
    for (a, b, c), v in Tp.entries.items():
        vm = v % q
        if vm:
            rows_sp[a][b * d2 + c] = vm
    res = find_full_rank_submatrix_and_inv(rows_sp, d1 * d2, q, target_rank)
    assert res is not None, f"Flattening mode {mode} rank {target_rank} failed for {T.name} q={q}"
    pr, pc, inv = res
    col_pairs = [[c // d2, c % d2] for c in pc]
    return {
        "core_method": "flattening",
        "mode": mode,
        "submatrix_rank": target_rank,
        "divisor": 1,
        "row_indices": list(pr),
        "col_indices": col_pairs,
        "inv_rows_compact": ["".join(str(v) for v in row) for row in inv],
    }


def make_cert(
    cert_id: str,
    op: str,
    n: int,
    q: int,
    fields: List[str],
    target_lb: int,
    peel_chain: List[Tuple[int, int, int, List[int]]],
    core_kind: str,
    mode: int,
    target_rank: int,
    p: int = 1,
    proj_dim: Optional[int] = None,
    note: str = "",
) -> dict:
    T = st.build_structured_tensor(op, n)
    cur = T
    peel_dicts: List[dict] = []
    peel_cost = 0
    for mx, ix, my, iys in peel_chain:
        sd, cur = find_peel_cert_dict(cur, mx, ix, my, iys, q)
        peel_dicts.append(sd)
        peel_cost += len(iys)

    if core_kind == "koszul":
        core_cert = search_koszul_cert(cur, mode=mode, p=p, q=q, target_rank=target_rank, proj_dim=proj_dim)
        core_lb = (target_rank + core_cert["divisor"] - 1) // core_cert["divisor"]
    elif core_kind == "flattening":
        core_cert = build_flattening_cert(cur, mode=mode, q=q, target_rank=target_rank)
        core_lb = target_rank
    else:
        raise ValueError(core_kind)

    assert peel_cost + core_lb == target_lb, f"{cert_id}: {peel_cost}+{core_lb} != {target_lb}"
    return {
        "cert_id": cert_id,
        "family": f"{op}{n}",
        "op": op,
        "n": n,
        "prime": q,
        "fields_certified": fields,
        "peel_cost": peel_cost,
        "core_lb": core_lb,
        "total_lb": target_lb,
        "peel_steps": peel_dicts,
        "core_cert": core_cert,
        "note": note,
    }


def main() -> None:
    t0 = time.monotonic()
    certs: List[dict] = []

    # ------------------------------------------------------------------
    # n = 3 remaining Py certificates (note: all n=2 are now in Lean 4!)
    # ------------------------------------------------------------------
    # st3, wt3 over F3/Q: full K_2 on mode 0 (d=6 -> divisor C(5,2)=10, rk=81 -> 9)
    for op in ("st", "wt"):
        certs.append(make_cert(
            f"{op}3_f3_q", op, 3, 3, ["F3", "Q"], 9, [],
            "koszul", mode=0, target_rank=81, p=2, proj_dim=None,
            note=f"Full mode-0 Koszul K2 (81x81 mod 3 => det_Z != 0): R_{{F3}}, R_Q({op}3) >= 9"
        ))

    # us3, uw3 over F3/Q: cost-4 peel (same chain as Lean us3_peel_to_us3_core) + proj K_1 (4->3, rk=15 -> 8) => 4+8=12
    for op in ("us", "uw"):
        certs.append(make_cert(
            f"{op}3_f3_q", op, 3, 3, ["F3", "Q"], 12,
            [(0, 5, 2, [6, 7, 8]), (0, 0, 1, [0])],
            "koszul", mode=0, target_rank=15, p=1, proj_dim=3,
            note=f"Cost-4 peel + mode-0 projected Koszul K1 (15x15 mod 3): R_{{F3}}, R_Q({op}3) >= 12"
        ))

    # sg3, wg3 over F2 and F3/Q: proj K_2 (6->5, rk=90 -> 15)
    for op in ("sg", "wg"):
        certs.append(make_cert(
            f"{op}3_f2", op, 3, 2, ["F2"], 15, [],
            "koszul", mode=0, target_rank=90, p=2, proj_dim=5,
            note=f"Mode-0 projected Koszul K2 (6->5, 90x90 mod 2): R_{{F2}}({op}3) >= 15"
        ))
        certs.append(make_cert(
            f"{op}3_f3_q", op, 3, 3, ["F3", "Q"], 15, [],
            "koszul", mode=0, target_rank=90, p=2, proj_dim=5,
            note=f"Mode-0 projected Koszul K2 (6->5, 90x90 mod 3 => det_Z != 0): R_{{F3}}, R_Q({op}3) >= 15"
        ))

    # kg3 over F2: full K_1 on mode 0 (3x9x9, rk=24 -> 12)
    certs.append(make_cert(
        "kg3_f2", "kg", 3, 2, ["F2"], 12, [],
        "koszul", mode=0, target_rank=24, p=1, proj_dim=None,
        note="Full mode-0 Koszul K1 (24x24 mod 2): R_{F2}(kg3) >= 12"
    ))

    # ss3, sw3, ww3 over F2 and F3/Q: proj K_2 (6->5, rk=57 -> 10)
    for op in ("ss", "sw", "ww"):
        certs.append(make_cert(
            f"{op}3_f2", op, 3, 2, ["F2"], 10, [],
            "koszul", mode=0, target_rank=57, p=2, proj_dim=5,
            note=f"Mode-0 projected Koszul K2 (6->5, 57x57 mod 2): R_{{F2}}({op}3) >= 10"
        ))
        certs.append(make_cert(
            f"{op}3_f3_q", op, 3, 3, ["F3", "Q"], 10, [],
            "koszul", mode=0, target_rank=57, p=2, proj_dim=5,
            note=f"Mode-0 projected Koszul K2 (6->5, 57x57 mod 3 => det_Z != 0): R_{{F3}}, R_Q({op}3) >= 10"
        ))

    # sk3 over F3/Q: full K_1 on mode 1 (6x3x9, rk=18 -> 9)
    certs.append(make_cert(
        "sk3_f3_q", "sk", 3, 3, ["F3", "Q"], 9, [],
        "koszul", mode=1, target_rank=18, p=1, proj_dim=None,
        note="Full mode-1 Koszul K1 (18x18 mod 3 => det_Z != 0): R_{F3}, R_Q(sk3) >= 9"
    ))

    # ------------------------------------------------------------------
    # n = 4 remaining Py certificates (including kg4 LB_Q = 27 via mod 2!)
    # ------------------------------------------------------------------
    # st4, wt4: proj K_2 (10->5, rk=92 -> 16)
    for op in ("st", "wt"):
        certs.append(make_cert(
            f"{op}4_f2", op, 4, 2, ["F2"], 16, [],
            "koszul", mode=0, target_rank=92, p=2, proj_dim=5,
            note=f"Mode-0 projected Koszul K2 (10->5, 92x92 mod 2): R_{{F2}}({op}4) >= 16"
        ))
        certs.append(make_cert(
            f"{op}4_f3_q", op, 4, 3, ["F3", "Q"], 16, [],
            "koszul", mode=0, target_rank=92, p=2, proj_dim=5,
            note=f"Mode-0 projected Koszul K2 (10->5, 92x92 mod 3): R_{{F3}}, R_Q({op}4) >= 16"
        ))

    # ul4: lossless peel (+8) + proj K_2 (rk=74 -> 13) => 21
    ul4_peel = [(0, 9, 2, [12, 13, 14, 15]), (1, 9, 2, [3, 7, 11]), (0, 0, 1, [0])]
    certs.append(make_cert(
        "ul4_f2", "ul", 4, 2, ["F2"], 21, ul4_peel,
        "koszul", mode=0, target_rank=74, p=2, proj_dim=5,
        note="Cost-8 peel + mode-0 projected Koszul K2 (74x74 mod 2): R_{F2}(ul4) >= 21"
    ))
    certs.append(make_cert(
        "ul4_f3_q", "ul", 4, 3, ["F3", "Q"], 21, ul4_peel,
        "koszul", mode=0, target_rank=74, p=2, proj_dim=5,
        note="Cost-8 peel + mode-0 projected Koszul K2 (74x74 mod 3): R_{F3}, R_Q(ul4) >= 21"
    ))

    # us4, uw4: peel (+5) + proj K_2 (rk=86 -> 15) => 20
    us4_peel = [(0, 9, 2, [12, 13, 14, 15]), (0, 0, 1, [0])]
    for op in ("us", "uw"):
        certs.append(make_cert(
            f"{op}4_f2", op, 4, 2, ["F2"], 20, us4_peel,
            "koszul", mode=0, target_rank=86, p=2, proj_dim=5,
            note=f"Cost-5 peel + mode-0 projected Koszul K2 (86x86 mod 2): R_{{F2}}({op}4) >= 20"
        ))
        certs.append(make_cert(
            f"{op}4_f3_q", op, 4, 3, ["F3", "Q"], 20, us4_peel,
            "koszul", mode=0, target_rank=86, p=2, proj_dim=5,
            note=f"Cost-5 peel + mode-0 projected Koszul K2 (86x86 mod 3): R_{{F3}}, R_Q({op}4) >= 20"
        ))

    # ug4, gt4: lossless peel (+8) + proj K_2 (rk=116 -> 20) => 28
    ug4_peel = [(0, 0, 1, [0, 1, 2, 3]), (0, 9, 2, [12, 13, 14, 15])]
    gt4_peel = [(2, 0, 1, [0, 1, 2, 3]), (2, 9, 0, [12, 13, 14, 15])]
    certs.append(make_cert(
        "ug4_f2", "ug", 4, 2, ["F2"], 28, ug4_peel,
        "koszul", mode=0, target_rank=116, p=2, proj_dim=5,
        note="Cost-8 peel + mode-0 projected Koszul K2 (116x116 mod 2): R_{F2}(ug4) >= 28"
    ))
    certs.append(make_cert(
        "ug4_f3_q", "ug", 4, 3, ["F3", "Q"], 28, ug4_peel,
        "koszul", mode=0, target_rank=116, p=2, proj_dim=5,
        note="Cost-8 peel + mode-0 projected Koszul K2 (116x116 mod 3): R_{F3}, R_Q(ug4) >= 28"
    ))
    certs.append(make_cert(
        "gt4_f2", "gt", 4, 2, ["F2"], 28, gt4_peel,
        "koszul", mode=2, target_rank=116, p=2, proj_dim=5,
        note="Cost-8 peel + mode-2 projected Koszul K2 (116x116 mod 2): R_{F2}(gt4) >= 28"
    ))
    certs.append(make_cert(
        "gt4_f3_q", "gt", 4, 3, ["F3", "Q"], 28, gt4_peel,
        "koszul", mode=2, target_rank=116, p=2, proj_dim=5,
        note="Cost-8 peel + mode-2 projected Koszul K2 (116x116 mod 3): R_{F3}, R_Q(gt4) >= 28"
    ))

    # sg4, wg4: proj K_2 (10->5, rk=160 -> 27)
    for op in ("sg", "wg"):
        certs.append(make_cert(
            f"{op}4_f2", op, 4, 2, ["F2"], 27, [],
            "koszul", mode=0, target_rank=160, p=2, proj_dim=5,
            note=f"Mode-0 projected Koszul K2 (10->5, 160x160 mod 2): R_{{F2}}({op}4) >= 27"
        ))
        certs.append(make_cert(
            f"{op}4_f3_q", op, 4, 3, ["F3", "Q"], 27, [],
            "koszul", mode=0, target_rank=160, p=2, proj_dim=5,
            note=f"Mode-0 projected Koszul K2 (10->5, 160x160 mod 3): R_{{F3}}, R_Q({op}4) >= 27"
        ))

    # kg4: proj K_2 (6->5, rk=160 -> 27) invertible mod 2 => odd det_Z != 0 => proves BOTH F2 AND Q >= 27!
    # Plus F3: check if same K_2 works mod 3 or K_1 gives 24.
    certs.append(make_cert(
        "kg4_f2_q", "kg", 4, 2, ["F2", "Q"], 27, [],
        "koszul", mode=0, target_rank=160, p=2, proj_dim=5,
        note="Mode-0 projected Koszul K2 (6->5, 160x160 invertible mod 2 => odd det_Z != 0): R_{F2}, R_Q(kg4) >= 27"
    ))
    certs.append(make_cert(
        "kg4_f3", "kg", 4, 3, ["F3"], 24, [],
        "koszul", mode=0, target_rank=48, p=1, proj_dim=3,
        note="Mode-0 projected Koszul K1 (6->3, 48x48 mod 3): R_{F3}(kg4) >= 24"
    ))

    # ss4, sw4, ww4: proj K_2 (10->5, rk=99 -> 17)
    for op in ("ss", "sw", "ww"):
        certs.append(make_cert(
            f"{op}4_f2", op, 4, 2, ["F2"], 17, [],
            "koszul", mode=0, target_rank=99, p=2, proj_dim=5,
            note=f"Mode-0 projected Koszul K2 (10->5, 99x99 mod 2): R_{{F2}}({op}4) >= 17"
        ))
        certs.append(make_cert(
            f"{op}4_f3_q", op, 4, 3, ["F3", "Q"], 17, [],
            "koszul", mode=0, target_rank=99, p=2, proj_dim=5,
            note=f"Mode-0 projected Koszul K2 (10->5, 99x99 mod 3): R_{{F3}}, R_Q({op}4) >= 17"
        ))

    # sk4: proj K_2 on mode 1 (6->5, rk=100 -> 17)
    certs.append(make_cert(
        "sk4_f2", "sk", 4, 2, ["F2"], 17, [],
        "koszul", mode=1, target_rank=100, p=2, proj_dim=5,
        note="Mode-1 projected Koszul K2 (6->5, 100x100 mod 2): R_{F2}(sk4) >= 17"
    ))
    certs.append(make_cert(
        "sk4_f3_q", "sk", 4, 3, ["F3", "Q"], 17, [],
        "koszul", mode=1, target_rank=99, p=2, proj_dim=5,
        note="Mode-1 projected Koszul K2 (6->5, 99x99 mod 3): R_{F3}, R_Q(sk4) >= 17"
    ))

    # kk4: mode-2 flattening (15x15 mod 2, 16x16 mod 3 => F3/Q >= 16)
    certs.append(make_cert(
        "kk4_f2", "kk", 4, 2, ["F2"], 15, [],
        "flattening", mode=2, target_rank=15,
        note="Mode-2 flattening (15x15 mod 2): R_{F2}(kk4) >= 15"
    ))
    certs.append(make_cert(
        "kk4_f3_q", "kk", 4, 3, ["F3", "Q"], 16, [],
        "flattening", mode=2, target_rank=16,
        note="Mode-2 flattening (16x16 mod 3 => det_Z != 0): R_{F3}, R_Q(kk4) >= 16"
    ))

    doc = {
        "schema_version": 1,
        "description": (
            "Self-contained machine-checkable algebraic lower-bound certificates "
            "(peeling chains, integer projections, flattening/Koszul submatrix "
            "indices, and explicit mod-p right inverses) for every non-Lean Py "
            "lower bound in Tables 2 and 3. An integer matrix invertible mod p "
            "has nonzero integer determinant and is therefore invertible over Q."
        ),
        "n_certificates": len(certs),
        "certificates": certs,
    }

    data_dir = REPO_ROOT / "runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data"
    out_path = data_dir / "algebraic_py_certificates.json"
    out_path.write_text(json.dumps(doc, separators=(",", ":")) + "\n", encoding="utf-8")

    # Update data/SHA256SUMS ONLY (never touch ZENODO_SHA256SUMS or work/zenodo_bundle/!)
    sha_path = data_dir / "SHA256SUMS"
    new_sha = hashlib.sha256(out_path.read_bytes()).hexdigest()
    lines = [ln for ln in sha_path.read_text(encoding="utf-8").splitlines() if not ln.endswith("  algebraic_py_certificates.json")]
    lines.append(f"{new_sha}  algebraic_py_certificates.json")
    lines.sort(key=lambda ln: ln.split(None, 1)[1])
    sha_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

    dt = time.monotonic() - t0
    size_kb = out_path.stat().st_size / 1024
    print(f"[OK] Exported {len(certs)} certificates to {out_path} ({size_kb:.1f} KB) in {dt:.2f}s.")
    print(f"[OK] Updated {sha_path} (SHA-256: {new_sha}); ZENODO_SHA256SUMS untouched.")


if __name__ == "__main__":
    main()
