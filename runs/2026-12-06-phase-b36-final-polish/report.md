# Phase B3.6 (Run 015): Final Polish & Literature Update Report

**Date:** 2026-12-06  
**Scope:** Lean 4.36.0 `char != 2` / `kk3_f2` / `19/19` `n=2` upgrades, serialized `Py` certificates (`algebraic_py_certificates.json` + `--verify-py-certs`), mathematical/provenance/typography fixes in `paper/`, verified literature integration (`AFT11`, `Bla04`, `Wan26a`, `Wan26b`, `TPSR26`, `RR26`, `Tom26`, `Mar26data`), hardened `audit_paper.py`, and updated `INTEGRATION_CHECKLIST.md`.  
**Read-Only Guards Respected:** `../machina-mundi/`, `work/zenodo_bundle/`, and `runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/ZENODO_SHA256SUMS` were NOT modified.

## 1. Lean 4.36.0 Upgrades (`formal/`, Zero Mathlib, Zero `native_decide`)

- Generalized scaled integer submatrix-inverse certificates (`MN = D * I`) to arbitrary fields `[CField K]` with `(intToRing D : K) ≠ 0` (`checkSparseMatInvScaledInt_sound_charNe` in `formal/StructuredMM/LowerBounds/StructuredTensors.lean`), proving `kt3_charNe2_rank_ge_6`, `kk3_charNe2_rank_ge_9`, `kg3_charNe2_rank_ge_14`, and `uk3_charNe2_rank_ge_10` over every field of characteristic `≠ 2` (retaining `_f3_`, `_int_`, `_Q_` as immediate corollaries).
- Closed exact binary rank `R_{F_2}(kk3) = 8` inside Lean (`kk3_f2_rank_ge_8` via explicit `8x8` mode-2 flattening right inverse + `kk3_f2_hasRank_8` -> `kk3_f2_exact_rank_8`).
- Formalized all `19/19` `n = 2` lower bounds over every field `[CField K]` (`uu2_rank_ge_4` .. `kk2_rank_ge_1`, all unimodular `D = 1`) via `tools/generate_lean_certificates.py`, moving the entire `n = 2` `LB_Q` classification into **Category A (Lean)**.
- **Clean Audit (`python3 tools/audit_lean.py --clean --json-out runs/2026-12-06-phase-b36-final-polish/results/lean_audit_v3.json`):** **4/4 PASS**
  - `8` Lean files, `6,215` lines, `0` forbidden constructs.
  - Cold `lake build`: `12.346s` (`< 25s`), `Audit.lean`: `0.198s`.
  - `104` audited theorems depending solely on `{propext, Classical.choice, Quot.sound}` (`7` on `propext`, `12` on `propext + Quot.sound`, `85` on all three).
  - `37/37` formalized tensors cross-checked bit-for-bit against `code/structured_tensors.py` and `code/peeling.py`.

## 2. Serialized `Py` Certificates & Verifier (`algebraic_py_certificates.json`)

- Verified `kg4` over `Q`: the `160x160` mode-0 projected Koszul `K_2` (`6 -> 5`) integer submatrix invertible mod `2` has odd integer determinant (`det_Z != 0`), certifying **`LB_Q(kg4) = 27`** (tightening `gap_Q` from `12` to `9` in Table 3; `LB_{F3}(kg4) = 24`).
- Verified `us3`/`uw3` over `Q`: cost-4 peel (`4x5x6` core) + mode-0 projected `K_1` (`4 -> 3`, `15x15` mod 3 => `ceil(15/2) = 8`), total `4 + 8 = 12`.
- Exported all `46` remaining non-Lean `Py` lower-bound certificates across `n = 3` and `n = 4` to `runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/algebraic_py_certificates.json` (`515.0 KB`) via `tools/export_py_certificates.py` and synced `data/SHA256SUMS` (`18` entries; `ZENODO_SHA256SUMS` untouched).
- Added pure-stdlib `--verify-py-certs` mode (and offline `specs/` layout support) to `tools/verify_proof_bundle.py`.
- **Verification (`verify_proof_bundle.py --bundle .../data --only thm1_algebraic_peeling --verify-py-certs`):** **100% PASS** (`18` SHA-256 files in `0.002s`, `6` witnesses in `0.001s`, `46/46` serialized `Py` certificates in `0.145s`, `27` `G1` algebraic/peeling certs).

## 3. Paper, BibTeX, Typography & Hardened Audit

- Resolved all mathematical, provenance, and consistency items in `paper/paper.tex`:
  - Fixed Table 4 (`tab:peeling`) so `kg3` and `uk3` never claim `R = 14` or `R = 10` over `Z`, reflected `char != 2` generality and `R_{F_2}(kk3) = 8`, and replaced `"Remarkably..."` with the skew-symmetric factor-2 explanation.
  - Corrected `kt4` framing across Abstract, Theorem 1.1(iii), Table 3, and §6 (removing `"first beyond-peeling n=4 bound"`), and added concrete standalone-Koszul -> peeled improvements for all `7` further `n = 4` families plus `uu4/ut4`.
  - Updated Table 1 (`cert` = `Lean, G3` / `Lean`, exact `14` `G3` problems: `6` over `F2`, `8` over `F3`), Table 2 (`us3`/`uw3` `peel +4 + proj K_1 (Q)`, `kk3` `8x8` flat/wit), Table 3 (`kg4` `LB_Q = 27`, `gap_Q = 9`; `uw4` `G1, Py`), Table 5 (`G1` description + `---` replay CPU), §1.2(b) (`p in {2,3}`), §2.2 (`ss3/sw3/ww3` projected to 5 dims), §5.1 vs §5.3 witness count reconciliation (`6` frozen in `data/witnesses/` vs `7` in Lean), and final `hipotures/machina-mundi` paths (`lean/StructuredMM/LowerBounds/`, `results/structured-matrix-products-lower-bounds/{src,data}/`).
  - Added `@misc{Mar26data}` (`10.5281/zenodo.24905754`) plus the `7` verified literature entries (`AFT11`, `Bla04`, `Wan26a`, `Wan26b`, `TPSR26`, `RR26`, `Tom26`) verbatim to `paper/references.bib` and integrated them cleanly into §1.2 Related Work and §2.1.
  - Fixed `cleveref` `Proposition` labeling via `\usepackage{aliascnt}` + clean `latexmk -C` rebuild, replaced `\usepackage[section]{placeins}` with `\usepackage{placeins}`, standardized `\grp{G1}`--`\grp{G9}`, and put one non-breaking `\leanid{...}` per line in Tables 4 & 6.
- Updated `paper/INTEGRATION_CHECKLIST.md` (`read -rs ZENODO_TOKEN`, publish Zenodo draft `24905754` before GitHub release / distributing `paper.pdf`, `related_identifiers` update note, Mode A `--verify-py-certs`).
- Hardened `tools/audit_paper.py` with `latexmk -C` clean build, PDF text regression check (`Proposition 2.1` / `Proposition 4.1` present; zero `Theorem 2.1` / `Theorem 4.1`), `lean_audit_v3.json`, `algebraic_py_certificates.json`, and `\leanid{...}` checking.
- **Paper Audit (`python3 tools/audit_paper.py --clean-aux --strict-doi --json-out runs/2026-12-06-phase-b36-final-polish/results/paper_audit_v3.json`):** **6/6 PASS**
  - `15` pages (`636,424` bytes), `0` errors, `0` warnings, `0` `Overfull \hbox` (`total=0`).
  - `31` embedded `Type 1` fonts (`0` Type 3), Title/Author/Keywords metadata present, `{'Proposition 2.1': 3, 'Proposition 4.1': 3}` verified (`0` forbidden `Theorem 2.1`/`Theorem 4.1`).
  - `\zenododatasetdoi = 10.5281/zenodo.24905754` (`--strict-doi` PASS).
  - `57/57` scorecard rows + `9/9` archive groups + `21` headline stats match ground truth identically.
  - `81` Lean identifiers & `8` `.lean` files verified against `formal/`.
  - `25/25` `references.bib` entries cited, `0` missing, `0` placeholders, `0` dropped DOIs.
- **Healthcheck (`tools/cleanup_scratch.sh && tools/healthcheck.sh`):** `HEALTH: OK`.
