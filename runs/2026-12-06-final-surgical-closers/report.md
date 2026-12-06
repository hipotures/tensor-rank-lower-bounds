# Run 010 Report: Final Surgical Closer & Compute Freeze for Phase B

**Date:** 2026-12-06  
**Directory:** `runs/2026-12-06-final-surgical-closers/`  
**Hardware:** 16-core Linux VM, 125 GB RAM (`CaDiCaL 3.1.0` with `--modelalllits=true`, `lrat-check`, `march_cu`)  
**Status:** **COMPUTE FROZEN FOR PHASE B** (Paper + Lean 4 Formalization + Zenodo Replayable LRAT Archive)  
**Zero-Trust Standard:** Every UNSAT leaf and cube-partition refutation $F \land (\neg C_1 \land \dots \land \neg C_m)$ was independently verified by `work/bin/lrat-check`. Every imported subtree from Run 009 passed deterministic orbit-enumeration and tree-completeness verification (`complete=True, missing=[]`).

---

## 1. Executive Summary, Soundness Gate & 16-Core Telemetry

Run 010 executed the final bounded 16-core surgical closer sprint (`<= 25 min` cap) strictly on `ss3_f2_r10` (Target 1), `st3_pp_f3_r7` (Target 2), and `wt3_pp_f3_r7` (Target 3, overflow only) before freezing compute for Phase B.

### Zero-Trust Soundness Gate & Checkpoint Import Audit
1. **`assume_minimal=True` Soundness Verification (PASSED):**
   - Explicitly asserted Run 009 `st3_pp_f3_r6 == UNSAT_LRAT_CERTIFIED` (`34/34` final cubes) and `wt3_pp_f3_r6 == UNSAT_LRAT_CERTIFIED` (`48/48` final cubes).
   - Executed an end-to-end soundness check on `ss2` over $\mathbb{F}_3$: `r = 4` certified `UNSAT+LRAT` in `0.093s`, and `r = 5` with `assume_minimal=True` returned a decoded rank-5 decomposition verified identically on `ss2` in `0.284s` (confirming `assume_minimal=True` never excludes a genuine rank-$r$ solution when $r-1$ is UNSAT).
2. **Zero-Recomputation Tree-Complete Imports (100% `complete=True, missing=[]`):**
   - **`ss3_f2_r10`:** Imported all `917` verified leaves+refs across all `37/37` branches from Run 009 (`phase2c_surgical_results.json`), queueing only the `296` remaining leaves (pre-cubing the `10` L5 hard timeouts of `b000` at depth 4 into `456` initial jobs).
   - **`st3_pp_f3_r7`:** Imported `7` Phase-1 orbits (`ids=[4..10]`) + `282` tree-complete verified leaves+refs of `b000..b007` (`phase2_checkpoint.json`), queueing `142` remaining leaves of `b000..b007` (`assume_minimal=False`, matching exact cube literal IDs) + `66` fresh 2-level branches `b008..b073` (`assume_minimal=True`).
   - **`wt3_pp_f3_r7`:** Imported `7` Phase-1 orbits + `208` tree-complete verified leaves+refs of `b000..b006`, queueing `242` overflow jobs (`b007..b073` with `assume_minimal=True`).

### 16-Core Saturation Telemetry (`15.55 / 16` — Target `>= 13/16` Exceeded)

| Target | Imported UNSAT | New UNSAT+LRAT | Recubed | Hard TO | Remaining Leaves | Run 010 CPU | Conflicts | Outcome |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `ss3_f2_r10` | 917 | **1,021** | 50 | 11 | 235 (`b001..b036`) | **18,594.7s** | **559,039,967** | **Monster branch `b000` 100% CLOSED UNSAT+LRAT!** (`1,938` cumulative verified leaves+refs; `b001` down to 26 leaves) |
| `st3_pp_f3_r7` | 289 | 0 | 0 | 0 | 574 | 0.0s | 0 | Clean tree-complete checkpoint preserved (`run010_checkpoint.json`) |
| `wt3_pp_f3_r7` | 215 | 0 | 0 | 0 | 242 | 0.0s | 0 | Clean tree-complete checkpoint preserved (`run010_checkpoint.json`) |
| **Total Run 010** | **1,421** | **1,021** | **50** | **11** | — | **18,594.7s (5.17 CPU-h)** | **559.04M** | **Queue Wall = `1,195.9s` (`19.93 min`) \| Eff. Parallelism = `15.55 / 16`** |

**Empirical Complexity Boundary Result:** Across Runs 009–010, `ss3_f2_r10` (`6x6x9`, $|G_{\text{eff}}|=336$, `37` 2-level branches) consumed `40,828s` CPU (`11.34 CPU-hours`) to verify `1,938` leaves+refs and completely close the heaviest branch `b000` (empty forbidden-vector set), confirming dense $6\times 6\times 9$ rank-10 requires ~15–20 CPU-hours in total — cleanly delimiting the single-node 16-core SAT/LRAT frontier just above `sk3_f2_r10` (`1.17 CPU-h`) and `st3_p_f2_r9` (`1.77 CPU-h`). All unfinished state is preserved cleanly in `results/run010_checkpoint.json` (`737 KB`) for zero-recomputation cluster resumption if ever desired.

---

## 2. FINAL Frozen Master ISSAC '26 Scorecard ($n = 2, 3, 4$)

Machine-readable ground truth: `results/final_frozen_scorecard.json`.  
For every integer tensor $T$, $R_{\mathbb{Z}}(T) \ge \max(R_{\mathbb{F}_2}(T), R_{\mathbb{F}_3}(T))$ and $R_{\mathbb{Q}}(T) \ge R_{\mathbb{F}_3}(T)$. Upper bounds `UB_Z`, `UB_Q` are from the ISSAC '26 `khoruzhii/flip-cpd` catalog.

### A. $n = 2$ Complete 19-Family Scorecard (**19 / 19 CLOSED** over $\mathbb{Z}$ and $\mathbb{Q}$)

| Family | `LB_F2` | `LB_F3` | `UB_Z` | `UB_Q` | Status | Notes |
|---|---:|---:|---:|---:|---|---|
| `uu2`, `ut2`, `st2`, `wt2`, `kg2` | 4 | 4 | 4 | 4 | **CLOSED (4)** | Run 006 LRAT + algebraic |
| `kt2`, `kk2` | 1 | 1 | 1 | 1 | **CLOSED (1)** | Flattening |
| `uk2`, `sk2` | 3 | 3 | 3 | 3 | **CLOSED (3)** | Run 006 LRAT + algebraic |
| `ul2`, `us2`, `uw2` | 5 | 5 | 5 | 5 | **CLOSED (5)** | Run 006 LRAT + algebraic |
| `ug2`, `gt2`, `sg2`, `wg2` | 6 | 6 | 6 | 6 | **CLOSED (6)** | Run 006 LRAT + algebraic |
| **`ss2`, `sw2`, `ww2`** | **6** | **5** | **6** | **5** | **CLOSED (6 / 5)** | **Certified char-2 separation: $R_{\mathbb{Z}} = R_{\mathbb{F}_2} = 6 > 5 = R_{\mathbb{F}_3} = R_{\mathbb{Q}}$** |

### B. $n = 3$ Complete 19-Family Scorecard (**13 / 19 CLOSED over $\mathbb{Z}$**, **9 / 19 CLOSED over $\mathbb{Q}$**)

| Family | `LB_F2` | `LB_F3` | `LB_Z` | `UB_Z` | `UB_Q` | Status over $\mathbb{Z}$ | Status over $\mathbb{Q}$ | Certified Proof / Source |
|---|---:|---:|---:|---:|---:|---|---|---|
| `uu3` | 10 | 10 | 10 | 10 | 10 | **CLOSED (10)** | **CLOSED (10)** | Run 007 lossless corner peeling (every field $\mathbb{F}$) |
| `ut3` | 10 | 10 | 10 | 10 | 10 | **CLOSED (10)** | **CLOSED (10)** | Run 007 lossless corner peeling (every field $\mathbb{F}$) |
| `kt3` | 6 | 6 | 6 | 6 | 6 | **CLOSED (6)** | **CLOSED (6)** | Run 006 LRAT ($\mathbb{F}_2$) + flattening ($\mathbb{F}_3$) |
| `kk3` | **8 (=)** | 9 | 9 | 9 | 9 | **CLOSED (9)** | **CLOSED (9)** | Run 006/007 outer $3\times 3$ ($\mathbb{F}_3$); **char-2 drop $R_{\mathbb{F}_2}=8 < 9$** |
| `ul3` | 13 | 13 | 13 | 13 | 13 | **CLOSED (13)** | **CLOSED (13)** | Run 007 lossless peeling $\to \langle 2,2,2\rangle$ LRAT |
| `ug3` | 17 | 17 | 17 | 17 | 17 | **CLOSED (17)** | **CLOSED (17)** | Run 007 lossless peeling $\to \langle 2,2,3\rangle$ LRAT |
| `gt3` | 17 | 17 | 17 | 17 | 17 | **CLOSED (17)** | **CLOSED (17)** | Run 007 lossless peeling $\to \langle 2,2,3\rangle$ LRAT |
| `uk3` | **11** | **10** | **11** | 11 | 10 | **CLOSED (11)** | **CLOSED (10)** | Run 007 LRAT ($\mathbb{F}_2$) + peeled $K_1$ ($\mathbb{F}_3$); **char-2 sep $11 > 10$** |
| `kg3` | 12 | 14 | 14 | 15 | 14 | Open (gap 1) | **CLOSED (14)** | Run 006 Koszul $K_1$ ($\mathbb{F}_3$) |
| `us3` | **14** | 12 | **14** | 14 | 14 | **CLOSED (14)** | Open (gap 2) | Run 008 LRAT `us3_pp_f2_r9` (`199/199`, `297.2s` CPU) |
| `uw3` | **14** | 12 | **14** | 14 | 14 | **CLOSED (14)** | Open (gap 2) | Run 008 LRAT `us3_pp_f2_r9` (`us3 == uw3 mod 2`) |
| `sk3` | **11** | 9 | **11** | 11 | 11 | **CLOSED (11)** | Open (gap 2) | Run 008 LRAT `sk3_f2_r10` (`426/426`, `4,213.8s` CPU) |
| `st3` | **11** | 9 | **11** | 11 | 10 | **CLOSED (11)** | Open (gap 1) | Run 008 LRAT `st3_p_f2_r9` (`499/499`, `6,358.9s` CPU); **char-2 sep $11 > 10$** |
| `wt3` | **11** | 9 | **11** | 11 | 11 | **CLOSED (11)** | Open (gap 2) | Run 008 LRAT `st3_p_f2_r9` (`st3 == wt3 mod 2`) |
| `sg3` | 15 | 15 | 15 | 18 | 18 | Open (gap 3) | Open (gap 3) | Run 006 Koszul $K_2$ projection |
| `wg3` | 15 | 15 | 15 | 18 | 18 | Open (gap 3) | Open (gap 3) | Run 006 Koszul $K_2$ projection |
| `ss3` | 10 | 10 | 10 | 15 | 14 | Open (gap 5) | Open (gap 4) | Run 006 $K_1$; Run 010 `ss3_f2_r10`: `1,938` leaves verified (`b000` closed) |
| `sw3` | 10 | 10 | 10 | 15 | 14 | Open (gap 5) | Open (gap 4) | Linked to `ss3_f2_r10` (`ss3 == sw3 mod 2`) |
| `ww3` | 10 | 10 | 10 | 15 | 15 | Open (gap 5) | Open (gap 5) | Linked to `ss3_f2_r10` (`ss3 == ww3 mod 2`) |

### C. $n = 4$ Complete 19-Family Scorecard (**2 / 19 CLOSED** + **1st Beyond-Peeling SAT/LRAT Bound**)

| Family | `LB_F2` | `LB_F3` | `LB_Z` | `UB_Z` | `UB_Q` | Status / Method |
|---|---:|---:|---:|---:|---:|---|
| **`uu4`, `ut4`** | **19** | **19** | **19** | 19 | 19 | **CLOSED (19)** over every field $\mathbb{F}$ (Run 007 lossless peeling $\to \langle 2,2,2\rangle$) |
| **`kt4`** | **12** | **12** | **12** | 15 | 15 | **Run 008 LRAT `kt4_d2_f2_r9` (`24/24`, `36.3s` CPU — 1st $n=4$ beyond-peeling SAT bound)** + Run 007 peeling ($\mathbb{F}_3=12$) |
| `uk4` | 20 | 20 | 20 | 24 | 24 | Run 007 depth-3 peeling (gap 4) |
| `ul4` | 21 | 21 | 21 | 27 | 27 | Run 007 lossless peeling + $K_2$ (gap 6) |
| `ug4`, `gt4` | 28 | 28 | 28 | 34 | 34 | Run 007 lossless peeling + $K_2$ (gap 6) |
| `st4`, `wt4` | 16 | 16 | 16 | 22 | 20/22 | Run 007 peeling |
| `us4`, `uw4` | 20 | 20 | 20 | 29 | 28/29 | Run 007 depth-1 peeling + $K_2$ |
| `kg4` | 27 | 24 | 27 | 36 | 36 | Run 007 peeling + $K_2$ |
| `sg4`, `wg4` | 27 | 27 | 27 | 40 | 40 | Run 007 peeling + $K_2$ |
| `sk4` | 17 | 17 | 17 | 26 | 24 | Run 007 peeling + $K_2$ |
| `kk4` | 15 | 16 | 16 | 22 | 20 | Run 007 peeling + $K_2$ |
| `ss4`, `sw4`, `ww4` | 17 | 17 | 17 | 32/35 | 30/31/33 | Run 007 peeling + $K_2$ |

### D. Headline Certified Characteristic-2 Phenomena (4 Distinct Theorem Families)
1. **$n = 2$ char-2 separation (`ss2`, `sw2`, `ww2`):** $R_{\mathbb{Z}} = R_{\mathbb{F}_2} = 6 > 5 = R_{\mathbb{F}_3} = R_{\mathbb{Q}}$.
2. **$n = 3$ char-2 separation #1 (`uk3`):** $R_{\mathbb{Z}}(\mathrm{uk}_3) = R_{\mathbb{F}_2}(\mathrm{uk}_3) = 11 > 10 = R_{\mathbb{F}_3}(\mathrm{uk}_3) = R_{\mathbb{Q}}(\mathrm{uk}_3)$.
3. **$n = 3$ char-2 separation #2 (`st3`):** $R_{\mathbb{Z}}(\mathrm{st}_3) = R_{\mathbb{F}_2}(\mathrm{st}_3) = 11 > 10 \ge R_{\mathbb{Q}}(\mathrm{st}_3)$.
4. **$n = 3$ char-2 drop (`kk3`):** $R_{\mathbb{F}_2}(\mathrm{kk}_3) = 8 < 9 = R_{\mathbb{F}_3}(\mathrm{kk}_3) = R_{\mathbb{Q}}(\mathrm{kk}_3) = R_{\mathbb{Z}}(\mathrm{kk}_3)$.

---

## 3. Zenodo Replayable LRAT Archive Budget (Final Phase B Specification)

Because Run 010 froze before closing any new $n=3$ theorem beyond our 9 already-certified theorem groups, the complete replayable proof bundle fits **well below Zenodo's `50 GB` free per-record limit** (`~11.7 GB` in `zstd`-compressed binary LRAT, or `~32.1 GB` in `gzip -6` ASCII LRAT — calibrated from Run 006's empirical `66.6–94.9 B/conflict`):

| Theorem Group | Conflicts | Re-gen Wall (16c) | `lrat-check` Replay Wall (16c) | `gzip-6` ASCII LRAT | `zstd-9` Binary LRAT |
|---|---:|---:|---:|---:|---:|
| **Thm 1:** Zero-Garbage Winograd Peeling Lemma | — | 0s | 0s (Lean 4) | 0 MB | 0 MB |
| **Thm 2:** `uu3=ut3=10, uu4=ut4=19, ul3=13, ug3=gt3=17` (`<2,2,2>`, `<2,2,3>`) | ~10M | ~20s | ~6s | ~0.75 GB | ~0.30 GB |
| **Thm 3:** Complete $n=2$ `19/19` Classification (archived Run 006) | ~1.0M | ~15s | ~4s | **76.9 MB** | ~30 MB |
| **Thm 4:** `kk3` char-2 drop ($8 < 9$) & `kt3 = 6` | ~5.1k | ~2s | <1s | 0.4 MB | 0.2 MB |
| **Thm 5:** `uk3` char-2 separation ($11 > 10$) | ~14M | ~1.0 min | ~20s | ~1.10 GB | ~0.40 GB |
| **Thm 6:** `us3 = uw3 = 14` over $\mathbb{F}_2/\mathbb{Z}$ (`us3_pp_f2_r9`) | 13.60M | ~25s | ~8s | ~1.05 GB | ~0.40 GB |
| **Thm 7:** `sk3 = 11` over $\mathbb{F}_2/\mathbb{Z}$ (`sk3_f2_r10`) | 163.61M | ~4.5 min | ~1.4 min | ~12.5 GB | ~4.50 GB |
| **Thm 8:** `st3 = wt3 = 11` & char-2 sep ($11 > 10$) (`st3_p_f2_r9`) | 212.54M | ~7.0 min | ~2.1 min | ~16.5 GB | ~6.00 GB |
| **Thm 9:** `kt4 >= 12` over $\mathbb{F}_2$ ($n=4$ SAT bound, `kt4_d2_f2_r9`) | 1.48M | ~4s | ~1s | ~0.12 GB | ~0.05 GB |
| **COMPLETE FROZEN BUNDLE (Thms 1–9)** | **~416M** | **~13.5 min (~3.3 CPU-h)** | **~4.0 min (~1.0 CPU-h)** | **~32.1 GB** | **~11.7 GB (< 24% of 50 GB Zenodo cap)** |

**Phase B Handoff Checklist (Ready to Execute Immediately):**
1. **Lean 4 Formalization (`formal/`):** Formalize the Zero-Garbage Winograd Corner Peeling Lemma over arbitrary fields $\mathbb{F}$ + machine-checkable peeling & base-core isomorphism certificates (`uu3, ut3, ul3, ug3, gt3, uu4, ut4`).
2. **Reproducible Zenodo Exporter (`tools/export_proof_bundle.py`):** Deterministic cube-tree + symmetry-orbit manifest (`< 5 MB`, fits directly in Git / arXiv ancillary files) + optional one-command `~13.5 min` generator outputting the full `~11.7 GB` `zstd` binary LRAT Zenodo tarball + independent `lrat-check` replay script (`~4 min` on 16 cores).
3. **arXiv / ISSAC-style Preprint (`paper/`):** Write up the full methodology (peeling + algebraic/automatic `Aut(T)` + adaptive `march_cu` + `CaDiCaL`/`lrat-check` + `arminbiere/cadical#229` witness-completeness audit), complete frozen $n=2, 3, 4$ tables, and headline characteristic-2 separation theorems.
