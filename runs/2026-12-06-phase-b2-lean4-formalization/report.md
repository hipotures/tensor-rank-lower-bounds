# Run 012 — Phase B2: Lean 4.36.0 Formalization (Zero Mathlib, Machina Mundi Category B Audit)

**Date:** 2026-12-06  
**Status:** **100% PASS (4/4 Machina Mundi Audit Checks, Cold `lake build` in `9.74s`, 68 Headline Theorems Audited, 0 Violations)**  
**Toolchain:** `leanprover/lean4:v4.36.0` (pure Lean 4 core — **ZERO Mathlib, ZERO external packages**)  
**Audit JSON:** `runs/2026-12-06-phase-b2-lean4-formalization/results/lean_audit.json`  
**Healthcheck:** `tools/healthcheck.sh -> HEALTH: OK`

---

## 1. Executive Summary

We formalized the entire algebraic, combinatorial, and SAT-encoding lower-bound framework of the project—together with concrete kernel-verified lower-bound and witness certificates—in pure Lean 4.36.0 core inside `formal/StructuredMM/LowerBounds/`, matching the Machina Mundi (`https://github.com/hipotures/conjectures`) Category B standards bit-for-bit:

| Audit Check (`tools/audit_lean.py --clean`) | Result | Measured Metric |
| :--- | :--- | :--- |
| **1. Toolchain & Zero-Mathlib Check** | **PASS** | `formal/lean-toolchain = leanprover/lean4:v4.36.0`, 0 external `lakefile.toml` deps |
| **2. Forbidden-Construct Scan** | **PASS** | `8` Lean files, `5,225` total lines, **0 violations** (`sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom`, `ofReduceBool`, `trustCompiler`) |
| **3. Cold `lake build` + `Audit.lean` Axioms** | **PASS** | Cold `lake build`: **`9.74s`** (`< 120s` cap); `Audit.lean`: **`0.169s`**; **`68` headline theorems** depend **ONLY** on `{propext, Classical.choice, Quot.sound}` |
| **4. Python-to-Lean Tensor Cross-Check** | **PASS** | **`19/19`** tensors (`uu3..kt4`, `mm222`, `mm223`) bit-for-bit identical between Lean 4.36 `#eval` and `code/structured_tensors.py` / `code/peeling.py` |

### Key Self-Contained Category A Milestones Verified Purely in the Lean 4 Kernel

1. **`kk3_char2_drop`**: `HasRank F2 (mapTensor intToF2 kk3) 8 ∧ RankGE F3 (mapTensor intToF3 kk3) 9` (with `kk3_int_rank_ge_9` via `rank_ge_of_hom intToF3`) — 100% kernel-verified characteristic-2 rank drop ($R_{\mathbb{F}_2}(\mathrm{kk}_3) \le 8 < 9 \le R_{\mathbb{F}_3}(\mathrm{kk}_3), R_{\mathbb{Z}}(\mathrm{kk}_3)$).
2. **`uk3_f3_exact_rank_10`**: `HasRank F3 (mapTensor intToF3 uk3) 10 ∧ RankGE F3 (mapTensor intToF3 uk3) 10` — 100% kernel-verified exact rank over $\mathbb{F}_3$ (combining any-field peeling cost `2` + `15×15` Koszul $K_1$ lower bound `8` + explicit rank-10 $\mathbb{F}_3$ decomposition).
3. **Complete arbitrary-field (`[CField K]`) peeling closures & base-core reductions**:
   - `uu3_rank_ge_10` and `ut3_rank_ge_10` over **every** field `K`.
   - `ul3_rank_ge_of_mm222` (`+6`), `ug3_rank_ge_of_mm223` (`+6`), `gt3_rank_ge_of_mm223` (`+6`), `uu4_rank_ge_of_mm222` (`+12`), `ut4_rank_ge_of_mm222` (`+12`) over **every** field `K`.
4. **Arbitrary-field (`[CField K]`) peeling chains for all SAT-refuted cores**: `uk3` (`+2`), `us3`/`uw3` (`+4`), `st3`/`wt3` (`+1` and `+2`), `kt4` (`+2`, both `F2` and `F3` depth-2 cores).
5. **Exact $\mathbb{F}_3$ & $\mathbb{Z}$ flattening and Koszul $K_1$ lower bounds**: `kt3 ≥ 6`, `kk3 ≥ 9`, `kg3 ≥ 14` (`27×27` sparse Koszul $K_1$ right-inverse certificate verified in the kernel via `sumSparseF3`), `uk3 ≥ 10` (`+2` peel + `15×15` sparse Koszul $K_1$).
6. **Kernel-verified rational (`Q`) and finite-field (`F2`/`F3`) separation witnesses**: dyadic `D = 2` schemes `ss2_Q_hasRank_5`, `uk3_Q_hasRank_10`, `st3_Q_hasRank_10` (via `hasRank_Q_of_scaled_int` matching `work/ref/flip-cpd/data/schemes_paper/`), plus all 6 Phase-B1 finite-field witnesses (`kk3_f2_hasRank_8`, `ss2_f3_hasRank_5`, `uk3_f3_hasRank_10`, `st3_f3_hasRank_10`, `kt4_d2_f2_hasRank_10`, `kt4_d2_f3_hasRank_10`).
7. **Complete end-to-end SAT/CNF & Cube-and-Conquer soundness**: `cube_split_sound`, `andClauses_sound`, `xorTreeClauses_sound` (balanced 3/4-ary XOR tree), `lexClauses_sound` (Sinz/Knuth equality-chain comparator), `f2_encoding_sound_base`, `f2_encoding_sound_minimal`, and `f2_orbit_partition_sound` (sequential $G$-orbit decomposition with `fixed_A0` and $G$-invariant `forbidden_A_vecs`).

---

## 2. File Inventory & Line Counts

| File | Lines | Role |
| :--- | ---: | :--- |
| `formal/lean-toolchain` | 1 | Pinned to `leanprover/lean4:v4.36.0` |
| `formal/lakefile.toml` | 8 | Library `StructuredMM`, zero external dependencies |
| `formal/StructuredMM.lean` | 1 | Root library import |
| `formal/StructuredMM/LowerBounds.lean` | 16 | Umbrella module re-exporting all 5 submodules |
| `formal/StructuredMM/LowerBounds/Algebra.lean` | 825 | `CRing`, `CField`, `Int`/`F2`/`F3`/`Q` instances, `HasRank`, `RankGE`, `RingHom`, `rank_ge_of_hom`, `intToRing`, `hasRank_Q_of_scaled_int` |
| `formal/StructuredMM/LowerBounds/Reductions.lean` | 1,105 | `identity_rank_ge`, `mat_rank_ge_of_right_inv`, `restrict_rank_le`, `aut_orbit_reduction` (1- & 2-level), `assume_minimal_sound`, `corner_peeling_lower_bound` (all 6 mode pairs), `flattening_rank_lb_m2`, `skew3_rank_le_2`, `koszul_k1_rank_lb_m0/m1` |
| `formal/StructuredMM/LowerBounds/CNFSoundness.lean` | 1,794 | Propositional CNF semantics, `cube_split_sound`, `andClauses_sound`, `xorTreeClauses_sound`, `lexClauses_sound`, `encodeF2RankCNF`, `f2_encoding_sound_base`, `f2_encoding_sound_minimal`, `f2_orbit_partition_sound` |
| `formal/StructuredMM/LowerBounds/StructuredTensors.lean` | 825 | Machina Mundi `Kind`/`pk`/`ent`/`coef`/`T_spec`/`TP_spec`, all 17 structured tensors + `mm222`/`mm223`, fast kernel-verified peeling/reindex/sparse-`F3`-matrix/sparse-witness reflection bridges |
| `formal/StructuredMM/LowerBounds/Certificates.lean` | 564 | Deterministically generated concrete peeling closures, reductions, flattening/Koszul certificates, and `F2`/`F3`/`Q` witnesses |
| `formal/Audit.lean` | 95 | `#print axioms` audit across all 68 headline theorems |
| **Total Lean (`8` `.lean` files)** | **5,225** | **Cold `lake build`: `9.74s`** |
| `tools/generate_lean_certificates.py` | 785 | Deterministic certificate extractor & Python zero-trust verifier |
| `tools/audit_lean.py` | 280 | 4-stage Machina Mundi zero-trust Lean audit harness |

---

## 3. Complete Audited Theorem Inventory (68 Theorems)

Axiom distribution across all 68 audited theorems in `formal/Audit.lean`:
- `{propext}` only: **7 theorems**
- `{propext, Quot.sound}` only: **11 theorems**
- `{propext, Classical.choice, Quot.sound}`: **50 theorems**
- **Disallowed axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms): `0`**

| Module | Headline Theorems Audited | Scope |
| :--- | :--- | :--- |
| `Algebra` (4) | `hasRank_map`, `rank_ge_of_hom`, `hasRank_of_scaled_int`, `hasRank_Q_of_scaled_int` | Theorem 1 (homomorphism monotonicity) & rational lifting |
| `Reductions` (21) | `identity_rank_ge`, `mat_rank_ge_of_right_inv`, `restrict_rank_le`, `hasRank_swap01/12/02`, `hasRank_reindex`, `aut_orbit_reduction`, `aut_orbit_reduction_2level`, `assume_minimal_sound`, `corner_peeling_lower_bound`, `rankGE_of_corner_peel_m01/m02/m10/m12/m20/m21`, `flattening_rank_lb_m2`, `skew3_rank_le_2`, `koszul_k1_rank_lb_m0/m1` | Theorems 2–6 over arbitrary `[CField K]` |
| `CNFSoundness` (7) | `cube_split_sound`, `andClauses_sound`, `xorTreeClauses_sound`, `lexClauses_sound`, `f2_encoding_sound_base`, `f2_encoding_sound_minimal`, `f2_orbit_partition_sound` | Theorem 7 (exact `F2` CNF + orbit-split + C&C soundness) |
| `Certificates` — Any-Field Closures & Reductions (7) | `uu3_rank_ge_10`, `ut3_rank_ge_10`, `ul3_rank_ge_of_mm222`, `ug3_rank_ge_of_mm223`, `gt3_rank_ge_of_mm223`, `uu4_rank_ge_of_mm222`, `ut4_rank_ge_of_mm222` | Complete peeling closures & base-core reductions over any `[CField K]` |
| `Certificates` — SAT-Core Peeling Chains (9) | `uk3_peel_to_uk3_core`, `us3_peel_to_us3_core`, `uw3_peel_to_uw3_core`, `st3_peel_to_st3_p1`, `st3_peel_to_st3_core`, `wt3_peel_to_wt3_p1`, `wt3_peel_to_wt3_core`, `kt4_peel_to_kt4_d2_f2`, `kt4_peel_to_kt4_d2_f3` | Unconditional peeling reductions over any `[CField K]` |
| `Certificates` — `F3`/`Int` Flattening & Koszul `K₁` (9) | `kt3_f3_rank_ge_6`, `kt3_int_rank_ge_6`, `kk3_f3_rank_ge_9`, `kk3_int_rank_ge_9`, `kg3_f3_rank_ge_14`, `kg3_int_rank_ge_14`, `uk3_core_f3_rank_ge_8`, `uk3_f3_rank_ge_10`, `uk3_int_rank_ge_10` | Sparse kernel-checked `F3` right-inverses + `Int` lifting |
| `Certificates` — Witnesses & Category A (11) | `kk3_f2_hasRank_8`, `ss2_f3_hasRank_5`, `uk3_f3_hasRank_10`, `st3_f3_hasRank_10`, `kt4_d2_f2_hasRank_10`, `kt4_d2_f3_hasRank_10`, `ss2_Q_hasRank_5`, `uk3_Q_hasRank_10`, `st3_Q_hasRank_10`, `kk3_char2_drop`, `uk3_f3_exact_rank_10` | Pure kernel-checked `F2`/`F3`/`Q` UBs & Category A theorems |

---

## 4. Alignment with Machina Mundi (`../conjectures/`)

Read-only inspection of `../conjectures/` confirmed 100% structural alignment (zero files in `../conjectures/` were modified):
- `formal/lean-toolchain` (`leanprover/lean4:v4.36.0`) matches `../conjectures/lean/lean-toolchain` identically.
- `Kind`, `pk`, `ent`, `coef`, `sumBelow`, `T_spec` (`StructuredMM.T`), and `TP_spec` (`StructuredMM.TP`) in `formal/StructuredMM/LowerBounds/StructuredTensors.lean` match `../conjectures/lean/StructuredMM/{Basic,Product}.lean` bit-for-bit across all 17 structured tensors.
- `formal/StructuredMM/LowerBounds/` can be copied directly into `../conjectures/lean/StructuredMM/LowerBounds/` as a self-contained pure-core namespace with zero dependency conflicts.

---

## 5. Readiness for Phase B3 (`paper.tex` / `paper.pdf`)

Both Phase B1 (deterministic `27.14 GB` Zenodo LRAT archive + `1.67 MB` Machina Mundi Git `data/` package + stdlib replay verifier) and Phase B2 (`5,225`-line zero-Mathlib Lean 4.36.0 formalization passing `4/4` Machina Mundi audit checks in `9.74s` cold build) are complete and frozen. The repository is ready for Phase B3 (paper manuscript drafting and LaTeX compilation).
