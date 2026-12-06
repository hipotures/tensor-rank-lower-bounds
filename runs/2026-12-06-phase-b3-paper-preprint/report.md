# Run 013 — Phase B3: Publication-Ready Preprint (`paper/paper.tex`, `paper/paper.pdf`) & Automated Audit

**Date:** 2026-12-06  
**Status:** **100% PASS (4/4 Paper Audit Checks, 12-Page PDF, 0 Errors, 0 Warnings, 0 Overfull Hboxes)**  
**Audit JSON:** `runs/2026-12-06-phase-b3-paper-preprint/results/paper_audit.json`  
**Healthcheck:** `tools/healthcheck.sh -> HEALTH: OK`

---

## 1. Executive Summary

We drafted, compiled, and audited the complete Machina Mundi Category B preprint in `paper/`, strictly aligned with the house style of `../conjectures/` (read-only; zero files modified in `../conjectures/`) and backed programmatically by the four frozen ground-truth JSON artifacts from Runs 010–012:

| Audit Check (`tools/audit_paper.py --clean-aux`) | Status | Measured Result |
| :--- | :--- | :--- |
| **1. Clean LaTeX Build & Log Audit** | **PASS** | **`12` pages (`438,717` bytes)** via `latexmk -pdf -g`; **0 errors**, **0 undefined refs/citations**, **0 hyperref warnings**, **0 `Overfull \hbox`** (total `0`, strictly `< 3pt`) |
| **2. Numeric Ground-Truth Audit** | **PASS** | **`57/57`** scorecard rows ($n=2,3,4$) + **`9/9`** archive theorem rows + **`19`** headline stats verified bit-for-bit against `final_frozen_scorecard.json`, `bundle_manifest.json`, `replay_verification_report.json`, and `lean_audit.json` |
| **3. Lean 4 Identifier & Filename Audit** | **PASS** | **`58`** `\lean{...}` identifiers & **`6`** `.lean` filenames verified directly against `formal/Audit.lean` and `formal/StructuredMM/LowerBounds/` |
| **4. BibTeX Hygiene Audit** | **PASS** | **`13/13`** entries in `paper/references.bib` cited in `paper/paper.tex`, **0 uncited**, **0 missing**, **0 placeholder/corrupted fields** |

---

## 2. Deliverables

| File | Size | Description |
| :--- | ---: | :--- |
| `paper/paper.tex` | 45.5 KB | Complete `amsart` preprint (`Machine-checked tensor rank lower bounds for small structured matrix products`), matching Machina Mundi macros/disclosures, single-macro `\zenododatasetdoi` placeholder |
| `paper/references.bib` | 4.1 KB | `13` locally verified BibTeX entries (zero guessed arXiv IDs, DOIs, or page numbers) |
| `paper/paper.pdf` | 438.7 KB | Clean 12-page compiled PDF (0 warnings, 0 overfull hboxes) |
| `paper/INTEGRATION_CHECKLIST.md` | 3.2 KB | Handoff guide for Zenodo Dataset upload, updating `\zenododatasetdoi`, copying into `../conjectures/`, and wiring the `0.786s` CI smoke test |
| `tools/audit_paper.py` | 11.4 KB | Automated 4-stage zero-trust LaTeX/numeric/Lean/BibTeX verification script |
| `runs/2026-12-06-phase-b3-paper-preprint/results/paper_audit.json` | 0.9 KB | Machine-readable audit telemetry |

---

## 3. Verified Bibliography Sources (Zero Hallucinated Metadata)

Every entry in `paper/references.bib` (`13` entries total) was verified directly from local repositories (`../conjectures/results/structured-matrix-products-n4-10/paper.tex`, `../conjectures/results/structured-matrix-products-n6/paper.tex`, `../conjectures/results/tutte-coxeter-lifts-without-32-cycles/paper.tex`, and `work/ref/flip-cpd/README.md`):

- **Structured matrix multiplication & tensor rank:** `KGP26`, `flipcpd`, `Mar26a`, `Mar26b`, `AS81`, `LO15`, `YL18`, `DPS20`, `SD21`.
- **Formal verification & SAT/LRAT tooling:** `Lean4`, `CaDiCaL2024`, `HeuleKullmannWieringaBiere2012`, `DRATtrim2014`.

Classical results whose exact publication metadata was not present locally (Winograd 1971, Hopcroft–Kerr 1971) are attributed accurately in prose without inventing unverified bibliographic fields, and our $\FF_2/\ZZ$ proof chain re-proves both $\langle 2,2,2\rangle=7$ and $\langle 2,2,3\rangle=11$ via self-contained LRAT certificates in Theorem Group~2.

---

## 4. End-to-End Release Readiness (Phases B1 + B2 + B3)

All three release phases are now frozen, independently audited, and ready for external publication:
- **Phase B1 (`0979838`):** `27.139 GB` (`29` files) Zenodo ASCII LRAT + `zstd -9` bundle (`444,069,562` conflicts, `1,747` leaves+refs, 6/6 replay checks PASS in `98.65s` on 16 cores) + `1.67 MB` Git-ready `data/` mirror + `0.786s` stdlib CI smoke test.
- **Phase B2 (`7eec121`):** `5,225`-line zero-Mathlib Lean 4.36.0 formalization (`68` audited theorems, `9.74s` cold build, ONLY `{propext, Classical.choice, Quot.sound}`, `19/19` tensors bit-identical).
- **Phase B3 (this run):** `12`-page audited preprint (`paper/paper.tex`, `paper/paper.pdf`, `paper/references.bib`, `paper/INTEGRATION_CHECKLIST.md`) passing `4/4` automated checks in `tools/audit_paper.py`.
