# Phase B3.7 (Run 016): Pre-Release Finalization Report

**Date:** 2026-12-06  
**Scope:** Full Lean 4.36.0 all-fields `kk3` dichotomy and `char ≠ 2` exact closures, `uk4` standalone Koszul `Q` baseline check, live-verified `Pan66` & `Yan26` citations and `Mar26data` Zenodo title sync, Table 1 `G3` provenance fix, attribution/cosmetic/layout polish, Mode B CI instructions, and full triple verification.  
**Read-Only Guards Respected:** `../machina-mundi/`, `work/zenodo_bundle/`, and `runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/ZENODO_SHA256SUMS` were NOT modified.

## 1. Lean 4.36.0 Enhancements (`formal/`, Zero Mathlib, Zero `native_decide`)

- Generalized scaled-integer witness lifting in `Algebra.lean` (`hasRank_charNe_of_scaled_int`) to arbitrary `[CField K]` with `(intToRing K).toFun D ≠ 0`, and proved the trivial `R_R(T) ≤ d0 * d1` upper bound (`hasRank_trivial_d0_d1`) over any `[CRing R]`.
- Added characteristic-2 reflection bridges in `Algebra.lean` and `StructuredTensors.lean` (`intToRing_eq_of_intToF2_eq`, `checkSparseMatInvMod2_sound_char2`, `rankGE_sparse_flat_m2_char2`, `hasRank_char2_of_sparse`, `hasRank_charNe_of_sparse`, `hasRank_anyRing_of_sparse`).
- Proved the complete all-fields dichotomy for `kk3` in `Certificates.lean`:
  - `kk3_char2_exact_rank_8`: `R_K(kk3) = 8` for every `[CField K]` with `(2 : K) = 0`.
  - `kk3_charNe2_exact_rank_9`: `R_K(kk3) = 9` for every `[CField K]` with `(2 : K) ≠ 0` (combining `kk3_hasRank_9` and `kk3_charNe2_rank_ge_9`).
- Proved exact `char ≠ 2` closures in `Certificates.lean`: `ss2_charNe2_exact_rank_5`, `kt3_charNe2_exact_rank_6` (using the integer `D = 1` rank-6 scheme `kt3_hasRank_6` from `flip-cpd`), `uk3_charNe2_exact_rank_10`, and `kg3_charNe2_exact_rank_14`, plus `st3_charNe2_hasRank_10`, while preserving all existing `_f3_`, `_Q_`, `_int_`, and `kk3_f2_*` corollaries.
- **Lean Audit (`runs/2026-12-06-phase-b37-prerelease-final/results/lean_audit_v4.json`):** **4/4 PASS**
  - `8` Lean files, `6,523` lines, `0` forbidden constructs.
  - Cold `lake build`: `11.541s`, `Audit.lean`: `0.185s`.
  - `120` audited theorems depending solely on `{propext, Classical.choice, Quot.sound}` (`7` on `propext`, `21` on `propext + Quot.sound`, `92` on all three).
  - `37/37` formalized tensors cross-checked bit-for-bit against Python.

## 2. Live API Verification, `uk4` Baseline & Zenodo Title Sync

- **Pan (1966)** (`Pan66`): verified live via Crossref (`10.1070/RM1966v021n01ABEH004147`) — *Russian Math. Surveys* 21(1), 1966, pp. 105–136.
- **Yang et al. (2026)** (`Yan26`): verified live via arXiv API (`2609.18722`, 16 authors, Lean formalization of `R_{F_2}(<3,3,3>) >= 21`).
- **`Mar26data` title:** synced verbatim with `tools/upload_zenodo_bundle.py` (`Machine-checked LRAT proof bundle for tensor rank lower bounds of small structured matrix products`).
- **`uk4` standalone Koszul baseline:** verified in Python (`mode=1`, projected `K_2` `6 -> 5`): `100x100` mod-2 invertible integer submatrix (`det_Z ≠ 0`) gives `17` over BOTH `F2` and `Q`, while `F3` gives `16` (`91/6`), so peeling gives `17 -> 20` (`F2, Q`) and `16 -> 20` (`F3`).

## 3. Paper, Provenance, Layout & Checklist Polish

- Fixed Table 1 (`tab:n2`) and Table 5 (`tab:archive`) `G3` provenance: only families genuinely covered by `G3` (`uu2, ut2, ul2, uk2, ug2, sg2, kg2, ss2, sw2, ww2, sk2`) carry `Lean, G3`, while `st2, wt2, us2, uw2, gt2, wg2, kt2, kk2` carry simply `Lean` (Category A).
- Updated substitution-method attribution (`Pan66`, `AFT11`, and `Win71` specifically for matrix multiplication & `<2,2,2> = 7`), added `Yan26` to §1.2, clarified that `G1` and `Py` share the same pure-stdlib Python JSON verification trust level, tightened Abstract (`~177` words), moved Table 3 provenance notes to a compact footnote row, placed `\FloatBarrier` before Section 2 (Tables 1–3 now sit cleanly on pages 4–5 ahead of Section 2 / Proposition 2.1 on page 5), and replaced `2.17 MiB` with `2.28 MB` (`2,278,621 B`).
- Updated `paper/INTEGRATION_CHECKLIST.md` with v4 Lean stats (`6,523` lines, `120` theorems, `+11.54s`), `2.28 MB`, and Mode B CI instructions (pinned `marijnheule/drat-trim` commit `2e3b2dc0ecf938addbd779d42877b6ed69d9a985` + `G4` `proofs.tar` SHA-256 `8bc4d2006b2d5f2f6c01da51b84274d6bc49f99f7ab1cf8c13518212ab4132eb`).

## 4. Final Triple Verification

1. `python3 tools/audit_lean.py --clean` -> **4/4 PASS** (`120` theorems, `6,523` lines, `11.541s` cold build, `37/37` tensors).
2. `python3 tools/verify_proof_bundle.py --bundle runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data --only thm1_algebraic_peeling --verify-py-certs` -> **100% PASS** (`18` SHA-256 entries, `6` witnesses, `27` `G1` certs, `46/46` serialized `Py` certs in `0.148s`).
3. `python3 tools/audit_paper.py --clean-aux --strict-doi --json-out runs/2026-12-06-phase-b37-prerelease-final/results/paper_audit_v4.json` -> **6/6 PASS** (`15` pages, `641,557` bytes, `0` errors, `0` warnings, `0` overfulls, `31` Type 1 fonts / `0` Type 3, `Proposition 2.1` & `4.1` verified, `57/57` scorecard rows, `88` Lean IDs, `27/27` BibTeX entries cited).
4. `tools/cleanup_scratch.sh && tools/healthcheck.sh` -> **`HEALTH: OK`**.
