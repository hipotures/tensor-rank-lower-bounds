# Machina Mundi Integration Checklist (`../machina-mundi/`)

Concise handoff guide for integrating this Category B result into
`https://github.com/hipotures/machina-mundi` (`../machina-mundi/` was kept strictly
read-only during Phases B1–B3.5).

## 1. Upload Heavy LRAT Proof Bundle & Reserve Zenodo Dataset DOI

1. Upload the verified local bundle `work/zenodo_bundle/` (`29` SHA-256-indexed
   payload files + `SHA256SUMS` + generated `ZENODO_FILENAME_MAP.json`;
   `27.14 GB < 50 GB`) as a **DRAFT** Zenodo Dataset record using the safe
   streaming uploader:
   ```bash
   export ZENODO_TOKEN='<your-production-token>'
   python3 tools/upload_zenodo_bundle.py --bundle work/zenodo_bundle
   ```
   The script pre-fills CC0 1.0 metadata, ORCID `0009-0006-6148-2965`, and
   `related_identifiers` (`isSupplementTo` -> `10.5281/zenodo.24588312`), sets
   `prereserve_doi: true`, verifies MD5 + size after every `PUT`, and prints
   the reserved DOI and draft URL without auto-publishing.
2. Reserved Zenodo Dataset DOI (already updated in `paper/paper.tex`):
   ```latex
   \newcommand{\zenododatasetdoi}{10.5281/zenodo.24905754}
   ```
   (Draft URL: `https://zenodo.org/deposit/24905754`; if upload is interrupted, resume with `--deposition-id 24905754`.)
3. Recompile `paper/paper.pdf` and run the hardened audit with `--strict-doi`:
   ```bash
   python3 tools/audit_paper.py --clean-aux --strict-doi
   ```
4. Inspect the draft on Zenodo in the browser and publish manually when ready.

## 2. Copy Files into `../machina-mundi/`

Choose a result slug, e.g. `results/structured-matrix-products-lower-bounds/`:

1. **Preprint & lightweight data (`< 2 MB` total in Git):**
   - Copy `paper/paper.tex`, `paper/references.bib`, `paper/paper.pdf` into
     `../machina-mundi/results/structured-matrix-products-lower-bounds/`.
   - Copy `runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/` (`1.67 MB`,
     `17` files: `bundle_manifest.json`, `specs/*.json`, `witnesses/*.json`,
     `SHA256SUMS`, `ZENODO_SHA256SUMS`) into
     `../machina-mundi/results/structured-matrix-products-lower-bounds/data/`.
2. **Verifier, generators, and audit scripts:**
   - Copy `tools/verify_proof_bundle.py` ->
     `../machina-mundi/results/structured-matrix-products-lower-bounds/src/verify_proof_bundle.py`
     (pure Python 3 stdlib, zero third-party deps), together with
     `code/structured_tensors.py`, `code/peeling.py`, and
     `code/sat_tensor_rank.py` into `src/`.
   - Copy `tools/generate_lean_certificates.py`, `tools/audit_lean.py`, and
     `tools/audit_paper.py` into `src/` (or `scripts/`), updating the repo-relative
     paths (`REPO_ROOT`, `FORMAL_DIR`, `PAPER_DIR`, JSON paths, and `q_dir` for
     `flip-cpd` schemes) to match the `../machina-mundi/` directory layout.
3. **Lean 4.36.0 formalization (zero Mathlib, drop-in compatible):**
   - Confirm `../machina-mundi/lean/lean-toolchain` matches
     `leanprover/lean4:v4.36.0` (identical to `formal/lean-toolchain`).
   - Copy `formal/StructuredMM/LowerBounds.lean` and
     `formal/StructuredMM/LowerBounds/` (`Algebra.lean`, `Reductions.lean`,
     `CNFSoundness.lean`, `StructuredTensors.lean`, `Certificates.lean`;
     `5,712` total lines across `8` `.lean` files including `Audit.lean` and
     root imports) into `../machina-mundi/lean/StructuredMM/`.
   - Add `import StructuredMM.LowerBounds` to `../machina-mundi/lean/StructuredMM.lean`
     and append the `78` `#print axioms` lines from `formal/Audit.lean` to
     `../machina-mundi/lean/Audit.lean`.
   - Verify inside `../machina-mundi/lean/`:
     - `lake build` (`+11.34s` cold build for `LowerBounds`)
     - `python3 ../scripts/check_forbidden.py`
     - `python3 ../scripts/check_axioms.py`

## 3. Wire CI Verification Modes into `.github/workflows/verify.yml`

Separate the two CI modes cleanly using the exact `--bundle` CLI flag of
`verify_proof_bundle.py`:

- **Mode A — Offline Git-only check (zero external downloads, runs on every PR):**
  Verifies `SHA256SUMS`, `bundle_manifest.json`, all `6` JSON witnesses in
  `data/witnesses/`, and all `27` algebraic peeling certificates in group `G1`
  (`thm1_algebraic_peeling`) using only the committed `1.67 MB` `data/` mirror:
  ```bash
  python3 results/structured-matrix-products-lower-bounds/src/verify_proof_bundle.py \
    --bundle results/structured-matrix-products-lower-bounds/data \
    --only thm1_algebraic_peeling --workers 2
  ```
- **Mode B — Fast `G4` LRAT smoke test (`0.786s` wall, requires `lrat-check` + `17.2 MB` `G4` archive):**
  When `lrat-check` and the `17.2 MB` `thm4_kt3_and_kk3/proofs.tar` archive
  (downloaded/cached from the Zenodo Dataset record) are available:
  ```bash
  python3 results/structured-matrix-products-lower-bounds/src/verify_proof_bundle.py \
    --bundle /path/to/zenodo_bundle \
    --only thm4_kt3_and_kk3 --workers 2 --lrat-check /path/to/lrat-check
  ```

## 4. Update Top-Level `../machina-mundi/README.md` & Cross-Link Zenodo Records

1. Add a Category B row under **Structured matrix multiplication** linking to
   the PDF, TeX, Lean (`lean/StructuredMM/LowerBounds`), Python verifier,
   lightweight Git `data/`, and the Zenodo Dataset DOI.
2. Confirm the Zenodo Dataset record links back to the Machina Mundi concept
   DOI (`10.5281/zenodo.24588312`) via `related_identifiers` (`isSupplementTo`,
   already populated automatically by `tools/upload_zenodo_bundle.py`).
