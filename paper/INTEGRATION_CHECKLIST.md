# Machina Mundi Integration Checklist (`../machina-mundi/`)

Concise handoff guide for integrating this Category B result into
`https://github.com/hipotures/machina-mundi` (`../machina-mundi/` was kept strictly
read-only during Phases B1–B3.7).

## 1. Upload Heavy LRAT Proof Bundle & Publish Zenodo Dataset DOI

1. Upload the verified local bundle `work/zenodo_bundle/` (`29` SHA-256-indexed
   payload files + `SHA256SUMS` + generated `ZENODO_FILENAME_MAP.json`;
   `27.14 GB < 50 GB`) as a **DRAFT** Zenodo Dataset record using the safe
   streaming uploader (never put tokens on the command line or shell history —
   read interactively via `read -rs`):
   ```bash
   read -rs ZENODO_TOKEN && export ZENODO_TOKEN
   python3 tools/upload_zenodo_bundle.py --bundle work/zenodo_bundle --deposition-id 24905754 --chunk-mb 1024 --parallel 8
   ```
   The script pre-fills CC0 1.0 metadata, ORCID `0009-0006-6148-2965`, and
   `related_identifiers` (`isSupplementTo` -> `10.5281/zenodo.24588312`), sets
   `prereserve_doi: true`, verifies MD5 + size after every `PUT`, and prints
   the reserved DOI and draft URL without auto-publishing.
2. Reserved Zenodo Dataset DOI (already pinned in `paper/paper.tex` and
   `paper/references.bib` as `@misc{Mar26data}`):
   ```latex
   \newcommand{\zenododatasetdoi}{10.5281/zenodo.24905754}
   ```
   (Draft URL: `https://zenodo.org/deposit/24905754`.)
3. Recompile `paper/paper.pdf` and run the hardened audit with `--strict-doi`:
   ```bash
   python3 tools/audit_paper.py --clean-aux --strict-doi
   ```
4. **IMPORTANT — Publish Zenodo draft `24905754` BEFORE publishing the GitHub
   release or distributing `paper.pdf`**, so that `https://doi.org/10.5281/zenodo.24905754`
   resolves immediately for every reader. Once the preprint / GitHub release DOI
   is minted, add it to the Zenodo dataset record's `related_identifiers`
   (e.g., `isSupplementTo` -> the new release/preprint DOI alongside the Machina
   Mundi concept DOI `10.5281/zenodo.24588312`).

## 2. Copy Files into `../machina-mundi/`

Choose the result slug `results/structured-matrix-products-lower-bounds/`:

1. **Preprint & lightweight data (`2.28 MB` total in Git):**
   - Copy `paper/paper.tex`, `paper/references.bib`, `paper/paper.pdf` into
     `../machina-mundi/results/structured-matrix-products-lower-bounds/`.
   - Copy `runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/` (`2.28 MB`,
     `19` files: `bundle_manifest.json`, `algebraic_py_certificates.json`,
     `specs/*.json`, `witnesses/*.json`, `SHA256SUMS`, `ZENODO_SHA256SUMS`) into
     `../machina-mundi/results/structured-matrix-products-lower-bounds/data/`.
2. **Verifier, generators, and audit scripts:**
   - Copy `tools/verify_proof_bundle.py` ->
     `../machina-mundi/results/structured-matrix-products-lower-bounds/src/verify_proof_bundle.py`
     (pure Python 3 stdlib, zero third-party deps), together with
     `code/structured_tensors.py`, `code/peeling.py`, and
     `code/sat_tensor_rank.py` into `src/`.
   - Copy `tools/generate_lean_certificates.py`, `tools/export_py_certificates.py`,
     `tools/audit_lean.py`, and `tools/audit_paper.py` into `src/` (or `scripts/`),
     updating the repo-relative paths (`REPO_ROOT`, `FORMAL_DIR`, `PAPER_DIR`,
     JSON paths, and `q_dir` for `flip-cpd` schemes) to match the
     `../machina-mundi/` directory layout.
3. **Lean 4.36.0 formalization (zero Mathlib, drop-in compatible):**
   - Confirm `../machina-mundi/lean/lean-toolchain` matches
     `leanprover/lean4:v4.36.0` (identical to `formal/lean-toolchain`).
   - Copy `formal/StructuredMM/LowerBounds.lean` and
     `formal/StructuredMM/LowerBounds/` (`Algebra.lean`, `Reductions.lean`,
     `CNFSoundness.lean`, `StructuredTensors.lean`, `Certificates.lean`;
     `6,523` total lines across `8` `.lean` files including `Audit.lean` and
     root imports) into `../machina-mundi/lean/StructuredMM/`.
   - Add `import StructuredMM.LowerBounds` to `../machina-mundi/lean/StructuredMM.lean`
     and append the `120` `#print axioms` lines from `formal/Audit.lean` to
     `../machina-mundi/lean/Audit.lean`.
   - Verify inside `../machina-mundi/lean/`:
     - `lake build` (`+11.54s` cold build for `LowerBounds`)
     - `python3 ../scripts/check_forbidden.py`
     - `python3 ../scripts/check_axioms.py`

## 3. Wire CI Verification Modes into `.github/workflows/verify.yml`

Separate the two CI modes cleanly using the exact `--bundle` CLI flag of
`verify_proof_bundle.py`:

- **Mode A — Offline Git-only check (zero external downloads, runs on every PR):**
  Verifies `SHA256SUMS`, `bundle_manifest.json`, all `6` JSON witnesses in
  `data/witnesses/`, all `27` algebraic peeling/Koszul certificates in group `G1`
  (`thm1_algebraic_peeling`), AND all `46` serialized algebraic/Koszul/peeling
  certificates in `data/algebraic_py_certificates.json` (`--verify-py-certs`,
  `0.15s` wall) using only the committed `2.28 MB` `data/` mirror:
  ```bash
  python3 results/structured-matrix-products-lower-bounds/src/verify_proof_bundle.py \
    --bundle results/structured-matrix-products-lower-bounds/data \
    --only thm1_algebraic_peeling --verify-py-certs --workers 2
  ```
- **Mode B — Fast `G4` LRAT smoke test (`0.786s` wall, requires `lrat-check` + `17.2 MB` `G4` archive):**
  1. Build `lrat-check` from the pinned commit of `marijnheule/drat-trim`
     (`2e3b2dc0ecf938addbd779d42877b6ed69d9a985`, cached by commit SHA in CI):
     ```bash
     git clone https://github.com/marijnheule/drat-trim.git /tmp/drat-trim
     git -C /tmp/drat-trim checkout 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
     make -C /tmp/drat-trim lrat-check
     ```
  2. Download and cache the `17.2 MB` `G4` archive (`thm4_kt3_and_kk3__proofs.tar`
     on Zenodo record `10.5281/zenodo.24905754`, placed at
     `theorems/thm4_kt3_and_kk3/proofs.tar`), keyed in `actions/cache` by its
     exact SHA-256 from `data/ZENODO_SHA256SUMS`:
     `8bc4d2006b2d5f2f6c01da51b84274d6bc49f99f7ab1cf8c13518212ab4132eb`.
  3. Run the zero-trust replay smoke test:
     ```bash
     python3 results/structured-matrix-products-lower-bounds/src/verify_proof_bundle.py \
       --bundle /path/to/zenodo_bundle \
       --only thm4_kt3_and_kk3 --workers 2 --lrat-check /tmp/drat-trim/lrat-check
     ```

## 4. Update Top-Level `../machina-mundi/README.md` & Cross-Link Zenodo Records

1. Add a Category B row under **Structured matrix multiplication** linking to
   the PDF, TeX, Lean (`lean/StructuredMM/LowerBounds`), Python verifier,
   lightweight Git `data/`, and the Zenodo Dataset DOI.
2. Confirm the Zenodo Dataset record links back to the Machina Mundi concept
   DOI (`10.5281/zenodo.24588312`) via `related_identifiers` (`isSupplementTo`,
   already populated automatically by `tools/upload_zenodo_bundle.py`).
