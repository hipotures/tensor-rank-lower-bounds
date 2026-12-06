# Machina Mundi Integration Checklist (`../conjectures/`)

Concise handoff guide for integrating this Category B result into
`https://github.com/hipotures/conjectures` (`../conjectures/` was kept strictly
read-only during Phases B1–B3).

## 1. Reserve Zenodo Dataset DOI & Upload Heavy LRAT Bundle

1. Upload the `29` verified files in `work/zenodo_bundle/` (`27.139 GB`,
   checked against `work/zenodo_bundle/SHA256SUMS`) to a new Zenodo Dataset
   record (License: CC0 1.0, Author: Andrzej Marszałek, ORCID
   `0009-0006-6148-2965`).
2. Update the single macro in `paper/paper.tex`:
   ```latex
   \newcommand{\zenododatasetdoi}{10.5281/zenodo.<RECORD_ID>}
   ```
3. Recompile `paper/paper.pdf` (`cd paper && latexmk -pdf -interaction=nonstopmode paper.tex`)
   and re-run `python3 tools/audit_paper.py`.

## 2. Copy Files into `../conjectures/`

Choose a result slug, e.g. `results/structured-matrix-products-lower-bounds/`:

1. **Preprint & lightweight data (`< 2 MB` total in Git):**
   - Copy `paper/paper.tex`, `paper/references.bib`, `paper/paper.pdf` into
     `../conjectures/results/structured-matrix-products-lower-bounds/`.
   - Copy `runs/2026-12-06-phase-b1-zenodo-proof-bundle/results/data/` (`1.67 MB`,
     `17` files: `bundle_manifest.json`, `specs/*.json`, `witnesses/*.json`,
     `SHA256SUMS`, `ZENODO_SHA256SUMS`) into
     `../conjectures/results/structured-matrix-products-lower-bounds/data/`.
   - Copy `tools/verify_proof_bundle.py` (pure Python 3 stdlib, zero external
     deps) and `code/structured_tensors.py` / `code/peeling.py` /
     `code/sat_tensor_rank.py` into `src/` (or `verify_bundle.py` alongside `data/`).
2. **Lean 4.36.0 formalization (zero Mathlib, drop-in compatible):**
   - Copy `formal/StructuredMM/LowerBounds.lean` and
     `formal/StructuredMM/LowerBounds/` (`Algebra.lean`, `Reductions.lean`,
     `CNFSoundness.lean`, `StructuredTensors.lean`, `Certificates.lean`) into
     `../conjectures/lean/StructuredMM/`.
   - Add `import StructuredMM.LowerBounds` to `../conjectures/lean/StructuredMM.lean`
     and append the `#print axioms` lines from `formal/Audit.lean` to
     `../conjectures/lean/Audit.lean`.
   - Verify inside `../conjectures/lean/`:
     - `lake build` (`+9.74s` cold build for `LowerBounds`)
     - `python3 ../scripts/check_forbidden.py`
     - `python3 ../scripts/check_axioms.py`

## 3. Wire Fast CI Smoke Test into `.github/workflows/verify.yml`

Add a job/step running the `< 1s` (`0.786s` measured) pure-stdlib smoke test:

```bash
python3 results/structured-matrix-products-lower-bounds/verify_bundle.py \
  --bundle-dir results/structured-matrix-products-lower-bounds/data \
  --only thm4_kt3_and_kk3 --workers 2
```

(Or verify `SHA256SUMS` + all 6 JSON witnesses + algebraic peeling certificates
when the Zenodo `.tar` files are not downloaded in CI, and run the full
`thm4_kt3_and_kk3` LRAT replay when the `17.2 MB` `thm4` archive is cached.)

## 4. Update Top-Level `../conjectures/README.md`

Add a Category B row under **Structured matrix multiplication** linking to the
PDF, TeX, Lean (`lean/StructuredMM/LowerBounds`), Python verifier, lightweight
Git `data/`, and the Zenodo Dataset DOI.
