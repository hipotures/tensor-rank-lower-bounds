# Run 011 Report (Phase B1): Deterministic Zenodo LRAT Proof Bundle Export, Machina Mundi `data/` Package & Independent Zero-Trust Replay

**Date:** 2026-12-06  
**Directory:** `runs/2026-12-06-phase-b1-zenodo-proof-bundle/`  
**Target Upstream Repository:** `https://github.com/hipotures/conjectures` (Machina Mundi, Category B, concept DOI `10.5281/zenodo.24588312`, CC0 1.0)  
**Hardware:** 16-core Linux VM, 125 GB RAM (`CaDiCaL 3.1.0 --lrat --binary=false --modelalllits=true`, `lrat-check`, `march_cu`, `zstd 1.5.7`)  
**Verification Verdict:** **100% PASS — 6 / 6 Independent Zero-Trust Checks across ALL 9 Headline Theorem Groups (`1,747` leaves+refs, `444,069,562` conflicts replayed in `98.65s` wall at `15.95 / 16` cores).**

---

## 1. Format Compatibility, Compression & Archive Sizing

### Step 0: Empirical LRAT Format Check (`ss2_f2_r5`)
Testing `work/bin/lrat-check` (compiled from `drat-trim`) against both CaDiCaL 3.1.0 LRAT modes revealed a critical compatibility constraint:

| Mode | CaDiCaL Flags | `lrat-check` Exit Code | Raw LRAT Size | `zstd -9` Size | `gzip -6` Size | Selected? |
|---|---|---:|---:|---:|---:|---|
| Binary LRAT | `--lrat --binary=true` | `1` (FAILED) | 419,091 B | 281,004 B (67.1%) | 268,569 B (64.1%) | No |
| **ASCII LRAT** | **`--lrat --binary=false`** | **`0` (`VERIFIED`)** | **948,196 B** | **279,790 B (29.5%)** | 299,012 B (31.5%) | **YES** |

ASCII LRAT with `zstd -9` both passes `work/bin/lrat-check` with exit code `0` (`VERIFIED`) and compresses even tighter than binary LRAT + `zstd -9` (`~61.1 B/conflict` across the full 444M-conflict bundle!).

### Archive & Package Sizes
- **Full Zenodo Proof Archive (`work/zenodo_bundle/`, git-ignored):** **`27.139 GB`** decimal (`26 GiB` on disk, **`29` files total** — one `spec.json` + one `proofs.tar` per SAT/LRAT theorem, plus `witnesses/`, `lib/`, `verify_bundle.py`, `bundle_manifest.json`, `README.md`, `SHA256SUMS`). Fits at **`54.3%` of Zenodo's `50 GB` free per-record limit** (`22.86 GB` headroom).
- **Lightweight Git-Ready Machina Mundi `data/` Mirror (`results/data/`):** **`1.67 MB`** (`1,710.1 KB`, `17` files — `bundle_manifest.json`, `witnesses/*.json`, `specs/*.json`, `SHA256SUMS`, `ZENODO_SHA256SUMS`), verified with `sha256sum -c --quiet SHA256SUMS` and well below `< 5 MB`.

---

## 2. Per-Theorem Export & Independent Zero-Trust Replay Table

Both `tools/export_proof_bundle.py` (16-core LPT export) and `work/zenodo_bundle/verify_bundle.py` (independent 6-check replay from scratch, never reading any Run 006–010 JSON logs) ran cleanly across all 9 headline theorem groups:

- **Export Telemetry:** Queue wall = **`1,334.37s` (`22.24 min`)** | Total CPU = **`20,062.87s` (`5.57 CPU-h`)** | **Effective Parallelism = `15.04 / 16` cores** (`>= 12/16` target exceeded).
- **Independent Replay Telemetry:** Total wall = **`125.29s` (`2.09 min`)** (including `12.07s` streaming SHA-256 over all `27.14 GB`) | Parallel CNF re-emission + `lrat-check` replay wall = **`98.65s`** | Replay CPU = **`1,573.61s`** | **Replay Effective Parallelism = `15.95 / 16` cores** (`~282k` conflicts/CPU-sec!).

| Theorem ID | Leaves + Refs | Conflicts | Archive Size | Export CPU | Replay CPU | 6/6 Checks |
|---|---:|---:|---:|---:|---:|:-:|
| `thm1_algebraic_peeling` | 27 algebraic certs | 0 | 29.1 KB (`spec.json`) | 0.0s | 0.36s | **PASS** |
| `thm2_base_cores_mm222_mm223` | 473 | 161,597,480 | 9,772.78 MB | 7,355.8s | 552.5s | **PASS** |
| `thm3_n2_complete_19` | 14 | 487,211 | 38.68 MB | 16.6s | 2.2s | **PASS** |
| `thm4_kt3_and_kk3` | 2 | 195,547 | 17.17 MB | 6.8s | 0.9s | **PASS** |
| `thm5_uk3_char2_sep` | 26 | 1,195,416 | 76.44 MB | 31.2s | 4.7s | **PASS** |
| `thm6_us3_uw3_f2_eq_14` | 213 | 15,375,181 | 966.35 MB | 438.7s | 60.8s | **PASS** |
| `thm7_sk3_f2_eq_11` | 420 | 117,024,690 | 6,583.89 MB | 4,887.5s | 396.2s | **PASS** |
| `thm8_st3_wt3_f2_eq_11` | 567 | 146,545,305 | 9,574.32 MB | 7,276.5s | 549.4s | **PASS** |
| `thm9_kt4_f2_ge_12` | 32 | 1,648,732 | 107.43 MB | 49.8s | 6.8s | **PASS** |
| **TOTAL (All 9 Groups)** | **1,747 + 27 certs** | **444,069,562** | **27.139 GB** | **20,062.9s** | **1,573.6s** | **9/9 PASS** |

### Independent 6-Check Audit Summary (`results/replay_verification_report.json`)
1. **Check 1 (`SHA256SUMS`):** `29/29` bundle files matched cryptographic SHA-256 (`12.071s`).
2. **Check 2 (Tensor Reconstruction & Winograd Peeling):** Every target tensor reconstructed from scratch; all `27` Theorem-1 algebraic/peeling certificates and all SAT core peeling chains passed `verify_peel_step`, base-core isomorphism checks (`<2,2,2>`, `<2,2,3>`), and Koszul lower-bound checks.
3. **Check 3 (`Aut(T)` Generators & 100% Orbit Coverage):** Every generator passed `verify_tensor_automorphism`; every mode-swap passed `verify_mode_swap_01`; generated group closures independently proved **100% coverage of all nonzero projective A-vectors**, exact `forbidden_A_vecs`/`forbidden_B_vecs` equality, and **100% 2-level stabilizer coverage of all nonzero projective B-vectors** across all problems.
4. **Check 4 (Fresh CNF Re-Emission Hash Match):** All `1,747` DIMACS CNFs were independently re-emitted in pure Python from verified tensors, orbits, and cube trees and matched the archived `.cnf.zst` files **byte-for-byte (SHA-256)**.
5. **Check 5 (Cube-Tree Completeness, `assume_minimal` Chains & `lrat-check`):** Every `assume_minimal=True` problem linked to a verified prerequisite problem in the same theorem; every base branch passed recursive cube-tree completeness; all `1,747` leaves and cube-exhaustiveness refutations returned `lrat-check` exit code `0` (`VERIFIED`).
6. **Check 6 (Headline Witnesses):** All `6` verified witnesses (`ss2_f3_r5`, `kk3_f2_r8`, `uk3_f3_r10`, `st3_f3_r10`, `kt4_d2_f2_r10`, `kt4_d2_f3_r10`) verified identically modulo `q` in `0.002s`.

---

## 3. Machina Mundi CI Smoke-Test Benchmark & Pure-Stdlib Audit

- **Pure-Stdlib Audit:** Automated AST import scan confirmed **zero non-stdlib imports** across `tools/verify_proof_bundle.py` and `code/{structured_tensors,peeling,sat_tensor_rank}.py`.
- **CI Smoke-Test Command (for `../conjectures/.github/workflows/verify.yml`):**
  ```bash
  python3 tools/verify_proof_bundle.py \
    --bundle work/zenodo_bundle \
    --only thm4_kt3_and_kk3 \
    --workers 2 \
    --lrat-check work/bin/lrat-check
  ```
- **Measured Runtime:** **`0.786s` wall** (`0.8s` CPU; `14` scoped files verified in `0.01s`, `6` witnesses in `0.002s`, `195,547` conflicts replayed via `lrat-check` in `0.786s`) — well under the `< 5s` CI budget.

---

## 4. Phase B2 / B3 Environment Probe & `StructuredMM/Basic.lean` Alignment

- **Lean 4 Toolchain (Ready for Phase B2):**
  - `elan`: `/home/user/.elan/bin/elan` — `elan 4.5.0`
  - `lean`: `/home/user/.elan/bin/lean` — **`Lean 4.36.0`** (`commit 611c117bfaf7`, exact match to `../conjectures/lean/lean-toolchain` `leanprover/lean4:v4.36.0`!)
  - `lake`: `/home/user/.elan/bin/lake` — `Lake 5.0.0-src+611c117 (Lean 4.36.0)`
- **LaTeX / PDF Toolchain (Ready for Phase B3):**
  - `pdflatex`: `/usr/bin/pdflatex` — `pdfTeX 3.141592653-2.6-1.40.28 (TeX Live 2025/Debian)`
  - `latexmk`: `/usr/bin/latexmk` — `Latexmk 4.87`
  - `bibtex`: `/usr/bin/bibtex` — `BibTeX 0.99d`
  - `tectonic`: `/home/user/.local/bin/tectonic` — `Tectonic 0.17.0`
  - `zstd`: `/usr/bin/zstd` — `Zstandard CLI v1.5.7`
- **Bit-for-Bit Parameter Alignment with `../conjectures/lean/StructuredMM/`:**
  Verified programmatically across `n = 2..6` and all 5 matrix kinds (`g, u, s, w, k`) that `pk` and `ent` in `../conjectures/lean/StructuredMM/Basic.lean` (and `TP` in `Product.lean`) match `code/structured_tensors.py` (`_entry_policy`, `sym_pack`, `skew_pack`) **identically for every matrix entry `(r, c)`**.
- **System Hygiene:** Scratch cleaned via `tools/cleanup_scratch.sh` (`work/scratch = 24K`), `tools/healthcheck.sh -> HEALTH: OK`, `70 GB` free disk space remaining.
