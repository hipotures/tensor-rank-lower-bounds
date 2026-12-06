# Run 006: Discrete SAT / LRAT Tensor-Rank Lower-Bound Engine & ISSAC '26 (n = 2, 3, 4) Benchmark

**Date:** 2026-12-06  
**Repository:** `tensor-rank-lower-bounds`  
**Hardware:** 16 dedicated CPU cores, 125 GB RAM (non-root user-space toolchain)  
**Status:** COMPLETED — Toolchain verified, Calibration Gate PASSED, all 19 $n=2$ families 100% closed & LRAT-verified over $\mathbb{F}_2$ and $\mathbb{F}_3$, 4 new beyond-Koszul $n=3$ lower bounds certified via `lrat-check`, and $n=3,4$ scaling frontier mapped at **15.29 / 16** effective core parallelism.

---

## 1. Toolchain Versions & Calibration Gate (Zero-Trust)

Built reproducibly in user space via [tools/install_sat_tools.sh](../../tools/install_sat_tools.sh) into `work/bin/` (git-ignored):
- **CaDiCaL:** `3.1.0` (`--lrat --binary=false` ASCII LRAT proof emission)
- **lrat-check & drat-trim:** `marijnheule/drat-trim` (compiled with `gcc -std=gnu99 -DLONGTYPE -O2` on GCC 15.2.0)
- **Kissat:** `4.0.4`

### Calibration Gate Results ([calibration_gate.json](results/calibration_gate.json))
All SAT witnesses were decoded, lifted to the original uncompressed tensor, and verified identically mod $q$. Every UNSAT proof was independently validated by `work/bin/lrat-check` (`exit 0`, `c VERIFIED`).

| Benchmark | Field | Rank $r$ | Result | Mode | Vars / Clauses | Conflicts | Wall Time | Proof (.lrat.gz) | `lrat-check` |
|---|---|---:|---|---|---:|---:|---:|---:|---|
| `<2,2,2>` (`gg2`) | $\mathbb{F}_2$ | 7 | **SAT** | single | 814 / 3,119 | 6,612 | 0.090s | — (verified witness) | N/A |
| `<2,2,2>` (`gg2`) | $\mathbb{F}_2$ | 6 | **UNSAT** | single | 715 / 2,725 | 32,402 | 0.919s | 2.33 MB | **VERIFIED** |
| `<2,2,2>` (`gg2`) | $\mathbb{F}_2$ | 6 | **UNSAT** | `orbit_cc` (2 orbits, 12 gens) | 708 / 2,751 | 9,763 | **0.151s** | 2.72 MB raw | **VERIFIED** |
| `C_mult` (2x2x2) | $\mathbb{F}_3$ | 3 | **SAT** | single | 122 / 465 | 14 | 0.003s | — (verified witness) | N/A |
| `C_mult` (2x2x2) | $\mathbb{F}_3$ | 2 | **UNSAT** | single | 79 / 273 | 26 | 0.019s | 1.16 KB | **VERIFIED** |
| `kt3` (3x3x6) | $\mathbb{F}_3$ | 6 | **SAT** | single | 1,291 / 5,920 | 154 | 0.008s | — (verified witness) | N/A |
| `kt3` (3x3x6) | $\mathbb{F}_3$ | 5 | **UNSAT** | single | 1,020 / 4,710 | 205,263 | 7.861s | 19.48 MB | **VERIFIED** |
| `ss2` (3x3x4) | $\mathbb{F}_3$ | 5 | **SAT** | single | 748 / 3,333 | 21,956 | 0.320s | — (verified witness) | N/A |
| `ss2` (3x3x4) | $\mathbb{F}_3$ | 4 | **UNSAT** | single | 625 / 2,637 | 7,010 | 0.231s | 628.7 KB | **VERIFIED** |

Additional zero-trust checks passed:
- **60/60** structured tensors (`19` ISSAC '26 families + `gg` across $n \in \{2,3,4\}$) matched exact dense integer matrix multiplication on 20 random trials each.
- **Exact $\mathbb{Z}$-isomorphisms** verified identically: `uu == perm(2,1,0)(ut)` and `ug == perm(2,1,0)(gt)` for $n=2,3,4$.
- **Mod-2 equivalence deduplication:** 19 families collapse to 12 distinct equivalence classes over $\mathbb{F}_2$ (`uu=ut`, `st=wt`, `us=uw`, `ug=gt`, `sg=wg`, `ss=sw=ww`).
- **2-level stabilizer orbit splitting** (`(A[:,0], B[:,0])` under verified $\mathrm{Stab}_G(\mathrm{rep}_A)$) passed zero-trust SAT+UNSAT verification on `<2,2,2>` ($\mathbb{F}_2$: 5 branches, `r=6` 5/5 UNSAT+LRAT, `r=7` SAT) and `ss2` ($\mathbb{F}_3$: 27 branches, `r=4` 27/27 UNSAT+LRAT, `r=5` SAT).
- **Zero-trust `Aut(T)` verification catch:** `verify_tensor_automorphism` automatically rejected $S_n$ conjugations on `st`/`kt`/`wt` because $(A B)^T = B A \ne A B$ for distinct symmetric/skew matrices, preventing an unsound symmetry break on `Up(A B^T)`.

---

## 2. 16-Core Saturation & Scheduling Accountability

During the initial `phase3b_wave1_n3.py` test, host telemetry showed low parallelism (`load ~1.9 / 16`) due to serial family-by-family execution, 20s single-core pre-runs, and 1–2 straggler orbits (`uu3_f2_r9` had 2 stragglers, `uk3_f2_r9` had 1 straggler, `sk3_f2_r9` had only 3 A-orbits).

We codified permanent **16-Core Saturation & Scheduling Rules** in [AGENT_RULES.md](../../AGENT_RULES.md) (Section 4), preserved all already-finished results (`n=2`, `kt3_f2_r5`, `kk3_f2_r8`, `uu3_f2_r8`), added 2-level stabilizer splitting in [code/sat_tensor_rank.py](../../code/sat_tensor_rank.py), and refactored Phase 3 into a single flat 16-worker LPT queue:

| Execution Batch | Wall Time | $\sum \text{Job CPU Time}$ | Completed Jobs | Effective Parallelism (CPU) | Effective Parallelism (Worker) |
|---|---:|---:|---:|---:|---:|
| Round 1 ([phase3b_saturated_campaign.py](phase3b_saturated_campaign.py)) | 700.94s | 10,805.55s | 375 | **15.42 / 16** (96.4%) | 15.48 / 16 |
| Round 2 ([phase3c_round2_closers.py](phase3c_round2_closers.py)) | 301.28s | 4,413.69s | 213 | **14.65 / 16** (91.6%) | 14.71 / 16 |
| Round 3 ([phase3d_sprint_uk3_ul3.py](phase3d_sprint_uk3_ul3.py)) | 180.70s | 2,867.78s | 48 | **15.87 / 16** (99.2%) | 15.94 / 16 |
| **Combined Saturated Campaign** | **1,182.92s** | **18,087.02s** | **636** | **15.29 / 16 (95.6%)** | **15.35 / 16** |

All three runs exceeded the `>= 12 / 16` accountability threshold (`15.29 / 16` combined = 5.02 CPU-hours in 19.7 min wall clock).

---

## 3. Complete ISSAC '26 Gap Table ($n = 2, 3, 4$)

Published `UB_Z` and `UB_Q` extracted from `khoruzhii/flip-cpd/data/schemes_paper/` (with exact naive multiplication rank when no non-trivial improvement is published; cross-checked `ug4 = 34 Z_T`, `sw4 = 33 Z_T / 31 Q`). Algebraic LBs combine concise mode flattening and exact Koszul flattenings ($K_1, K_2$ full and 3D/5D projected over $\mathbb{F}_2$ and $\mathbb{F}_3$).

### 3.1 $n = 2$: **19 / 19 Families 100% CLOSED & LRAT-VERIFIED** ([n2_complete_classification.json](results/n2_complete_classification.json))

| Family | Raw Dims | Naive | `UB_Z` | `UB_Q` | Alg LB ($\mathbb{F}_2/\mathbb{F}_3$) | Exact $R_{\mathbb{F}_2}$ | Exact $R_{\mathbb{F}_3}$ | Status & Highlights |
|---|---|---:|---:|---:|---:|---:|---:|---|
| `kt`, `kk` | 1x1x3, 1x1x4 | 1 | 1 | 1 | 1 / 1 | **1** | **1** | **CLOSED** (trivial concise 1x1x1) |
| `uk`, `sk` | 3x1x4 | 3 | 3 | 3 | 3 / 3 | **3** | **3** | **CLOSED** (`r=2` LRAT-verified) |
| `uu`, `ut` | 3x3x3 | 4 | 4 | 4 | 4 / 4 | **4** | **4** | **CLOSED** (`r=3` LRAT-verified) |
| `st`, `wt` | 3x3x3 | 5 | 4 | 4 | 4 / 4 | **4** | **4** | **CLOSED** (`r=3` LRAT-verified) |
| `kg` | 1x4x4 | 4 | 4 | 4 | 4 / 4 | **4** | **4** | **CLOSED** (`r=3` LRAT-verified) |
| `us`, `uw` | 3x3x4 | 6 | 5 | 5 | 5 / 5 | **5** | **5** | **CLOSED** (`r=4` LRAT-verified) |
| **`ul`** | 3x3x4 | 5 | 5 | 5 | 4 / 4 | **5** | **5** | **CLOSED BY SAT/LRAT (+1 over Koszul)** |
| **`ug`, `gt`** | 3x4x4, 4x4x3 | 6 | 6 | 6 | 5 / 5 | **6** | **6** | **CLOSED BY SAT/LRAT (+1 over Koszul)** |
| `sg`, `wg` | 3x4x4 | 8 | 6 | 6 | 6 / 6 | **6** | **6** | **CLOSED** (`r=5` LRAT-verified) |
| **`ss`, `sw`, `ww`** | 3x3x4 | 7 | 6 | 5 | 5 / 5 | **6** | **5** | **CLOSED ($R_{\mathbb{Q}}=5$, $R_{\mathbb{Z}}=6$ PROVED via $R_{\mathbb{F}_2}=6$!)** |

**Key Theorem for $n=2$:** Because every integer scheme reduces mod 2, the LRAT-verified proof `ss2_f2_r5.lrat.gz` ($R_{\mathbb{F}_2}(\mathrm{ss}_2) = R_{\mathbb{F}_2}(\mathrm{sw}_2) = R_{\mathbb{F}_2}(\mathrm{ww}_2) = 6$) **proves $R_{\mathbb{Z}} = 6$ for `ss2`, `sw2`, `ww2`**, rigorously certifying that $\tfrac{1}{2}$ denominators are strictly necessary to achieve rank 5 over $\mathbb{Q}$.

### 3.2 $n = 3$: **3 Families Closed Algebraically, 4 New Beyond-Koszul SAT/LRAT LBs + 1 Char-2 Drop**

| Family | Raw Dims | Naive | `UB_Z` | `UB_Q` | Alg LB ($\mathbb{F}_2/\mathbb{F}_3$) | SAT/LRAT LB ($\mathbb{F}_2$) | SAT/LRAT LB ($\mathbb{F}_3$) | Best LB | Gap to `UB_Q` | Status |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`kt`** | 3x3x6 | 6 | 6 | 6 | 5 / **6** | **6** (LRAT `r=5`, 0.15s) | **6** (Alg + LRAT `r=5`) | **6** | **0** | **CLOSED** ($R_{\mathbb{F}_2}=R_{\mathbb{F}_3}=R_{\mathbb{Q}}=6$) |
| **`kk`** | 3x3x9 | 9 | 9 | 9 | 8 / **9** | **8** (**SAT `r=8`, 0.04s!**) | **9** (Alg flat `3x3x9`) | **9** | **0** | **CLOSED over $\mathbb{F}_3/\mathbb{Q}$**; Char-2 drop $R_{\mathbb{F}_2}=8 < 9$ |
| **`kg`** | 3x9x9 | 18 | 15 | 14 | 12 / **14** | 12 (2/3 UNSAT `r=12`) | **14** (Alg $K_1$, 27/2) | **14** | **0** | **CLOSED over $\mathbb{F}_3/\mathbb{Q}$** ($R_{\mathbb{Q}}=14$) |
| **`uk`** | 6x3x9 | 12 | 11 | 10 | 9 / 9 | **10** (**LRAT `r=9` 79/79!**) | 9 (3/75 UNSAT `r=9`) | **10** | **0** (for $\mathbb{F}_2/\mathbb{Z}$) | **OPEN over $\mathbb{Q}$**, **NEW $\mathbb{F}_2$ LB=10 (+1)** (`uk3_f2_r10`: 5/7 1-lvl UNSAT) |
| **`sk`** | 6x3x9 | 15 | 11 | 11 | 9 / 9 | **10** (**LRAT `r=9` 97/97!**) | 9 (probe `r=9`) | **10** | 1 | **OPEN** — **NEW $\mathbb{F}_2$ LB=10 (+1 over Koszul)** |
| **`uu`, `ut`** | 6x6x6 | 10 | 10 | 10 | 8 / 8 | **9** (**LRAT `r=8` 14/14!**) | 8 (12/50 UNSAT `r=8`) | **9** | 1 | **OPEN** — **NEW $\mathbb{F}_2$ LB=9 (+1 over Koszul)** (`r=9`: 12/14 1-lvl UNSAT) |
| `st` | 6x6x6 | 15 | 11 | 10 | 9 / 9 | 9 (7/63 UNSAT `r=9`) | 9 (probe `r=9`) | 9 | 1 | OPEN |
| `wt` | 6x6x6 | 15 | 11 | 11 | 9 / 9 | 9 (same as `st` mod 2) | 9 (probe `r=9`) | 9 | 2 | OPEN |
| `sg`, `wg` | 6x9x9 | 27 | 18 | 18 | 15 / 15 | 15 (0/3 UNSAT `r=15`) | 15 | 15 | 3 | OPEN |
| `ul` | 6x6x9 | 14 | 13 | 13 | 9 / 9 | 9 (**20/25 UNSAT `r=9`**) | 9 | 9 | 4 | OPEN (5/25 branches remain at `r=9`) |
| `us`, `uw` | 6x6x9 | 18 | 14 | 14 | 10 / 10 | 10 (0/6 UNSAT `r=10`) | 10 | 10 | 4 | OPEN |
| `ss`, `sw` | 6x6x9 | 24 | 15 | 14 | 10 / 10 | 10 (0/6 UNSAT `r=10`) | 10 | 10 | 4 | OPEN |
| `ww` | 6x6x9 | 24 | 15 | 15 | 10 / 10 | 10 (same as `ss` mod 2) | 10 | 10 | 5 | OPEN |
| `ug`, `gt` | 6x9x9 | 18 | 17 | 17 | 12 / 12 | 12 (1/3 UNSAT `r=12`) | 12 | 12 | 5 | OPEN |

*(Note: For `uk3`, $R_{\mathbb{F}_2}(\mathrm{uk}_3) \ge 10$ proves $R_{\mathbb{Z}}(\mathrm{uk}_3) \ge 10$, while `UB_Q = 10` uses $\tfrac{1}{2}$ so $R_{\mathbb{Q}}(\mathrm{uk}_3) \in \{9, 10\}$ remains open over $\mathbb{F}_3$/$\mathbb{Q}$.)*

### 3.3 $n = 4$: Algebraic Gap Table & Scaling Probes ([issac_gap_table.json](results/issac_gap_table.json))

| Family | Raw Dims | Naive | `UB_Z` | `UB_Q` | Alg LB ($\mathbb{F}_2/\mathbb{F}_3$) | Gap (`UB_Q - LB`) | Run 006 SAT Probe Summary |
|---|---|---:|---:|---:|---:|---:|---|
| **`kt`** | 6x6x10 | 18 | 15 | 15 | 9 / 10 | 5 | **`kt4_f2_r9`: 50/63 orbits LRAT-UNSAT** (`4,478` vars, `19,070` cls, 2,161s CPU); `kt4_f3_r10`: 0/3 (`13,687` vars) |
| `kk` | 6x6x16 | 30 | 22 | 20 | 15 / 16 | 4 | `kk4_f2_r15`: 0/2 (`12,428` vars, `54,506` cls, 25.8k confl/s) |
| `st` | 10x10x10 | 34 | 22 | 20 | 16 / 16 | 4 | OPEN (alg $K_2$ proj5) |
| `uu`, `ut` | 10x10x10 | 20 | 19 | 19 | 13 / 13 | 6 | `uu4_f2_r13`: 0/2 (`19,918` vars, `87,647` cls, 21.6k confl/s) |
| `wt` | 10x10x10 | 34 | 22 | 22 | 16 / 16 | 6 | OPEN |
| `sk` | 10x6x16 | 42 | 26 | 24 | 17 / 17 | 7 | OPEN |
| `uk` | 10x6x16 | 30 | 24 | 24 | 17 / 16 | 7 | OPEN |
| `kg` | 6x16x16 | 48 | 36 | 36 | **27** / 24 | 9 | OPEN (char-2 $K_2$ LB=27 vs char-3 LB=24) |
| `ul` | 10x10x16 | 30 | 27 | 27 | 16 / 16 | 11 | OPEN |
| `ug`, `gt` | 10x16x16 | 40 | 34 | 34 | 23 / 23 | 11 | OPEN (cross-checked `34 Z_T`) |
| `us` | 10x10x16 | 40 | 29 | 28 | 17 / 17 | 11 | OPEN |
| `uw` | 10x10x16 | 40 | 29 | 29 | 17 / 17 | 12 | OPEN |
| `ss` | 10x10x16 | 58 | 32 | 30 | 17 / 17 | 13 | OPEN |
| `sg`, `wg` | 10x16x16 | 64 | 40 | 40 | 27 / 27 | 13 | OPEN |
| `sw` | 10x10x16 | 58 | 35 (33 $Z_T$) | 31 | 17 / 17 | 14 | OPEN (cross-checked `33 Z_T / 31 Q`) |
| `ww` | 10x10x16 | 58 | 35 | 33 | 17 / 17 | 16 | OPEN |

---

## 4. Newly Certified Lower Bounds & Characteristic Separations

### Newly Certified Beyond-Koszul SAT/LRAT Lower Bounds (All `lrat-check` VERIFIED)
1. **`ul2` ($\mathbb{F}_2$ & $\mathbb{F}_3$):** `r=4` UNSAT $\implies R_{\mathbb{F}_2}(\mathrm{ul}_2) = R_{\mathbb{F}_3}(\mathrm{ul}_2) = R_{\mathbb{Q}}(\mathrm{ul}_2) = 5$ (Koszul LB was 4; 0.028s $\mathbb{F}_2$, 0.323s $\mathbb{F}_3$).
2. **`ug2` / `gt2` ($\mathbb{F}_2$ & $\mathbb{F}_3$):** `r=5` UNSAT $\implies R_{\mathbb{F}_2}(\mathrm{ug}_2) = R_{\mathbb{F}_3}(\mathrm{ug}_2) = R_{\mathbb{Q}}(\mathrm{ug}_2) = 6$ (Koszul LB was 5; 0.159s $\mathbb{F}_2$, 9.766s $\mathbb{F}_3$).
3. **`ss2` / `sw2` / `ww2` ($\mathbb{F}_2$):** `r=5` UNSAT $\implies R_{\mathbb{F}_2} = R_{\mathbb{Z}} = 6 > 5 = R_{\mathbb{F}_3} = R_{\mathbb{Q}}$ (Koszul LB was 5; 0.122s $\mathbb{F}_2$).
4. **`kt3` ($\mathbb{F}_2$):** `r=5` UNSAT $\implies R_{\mathbb{F}_2}(\mathrm{kt}_3) = 6$ (Koszul/flat LB over $\mathbb{F}_2$ was 5; 0.153s, 5,111 conflicts).
5. **`uu3` / `ut3` ($\mathbb{F}_2$):** `r=8` UNSAT (`14/14` verified orbits, 26.6s wall, 549k conflicts) $\implies R_{\mathbb{F}_2}(\mathrm{uu}_3) = R_{\mathbb{F}_2}(\mathrm{ut}_3) \ge 9$ (Koszul LB was 8).
6. **`uk3` ($\mathbb{F}_2$):** `r=9` UNSAT (`79/79` 2-level stabilizer branches, 1,259.8s CPU, 53.26M conflicts) $\implies R_{\mathbb{F}_2}(\mathrm{uk}_3) \ge 10$ (Koszul LB was 9).
7. **`sk3` ($\mathbb{F}_2$):** `r=9` UNSAT (`97/97` 2-level stabilizer branches, 715.1s CPU, 30.68M conflicts) $\implies R_{\mathbb{F}_2}(\mathrm{sk}_3) \ge 10$ (Koszul LB was 9).

### Surprise Characteristic-2 Drop (Verified SAT Witness)
- **`kk3` over $\mathbb{F}_2$ (`r=8`):** Verified rank-8 decomposition found in **0.041s** ([witness_kk3_f2_r8.json](results/witness_kk3_f2_r8.json)), proving $R_{\mathbb{F}_2}(\mathrm{kk}_3) = 8 < 9 = R_{\mathbb{F}_3}(\mathrm{kk}_3) = R_{\mathbb{Z}}(\mathrm{kk}_3)$. Over $\mathbb{F}_2$, the skew-symmetric product $K_1 K_2$ loses 1 output dimension (`3x3x8` vs `3x3x9`), enabling a strictly lower rank-8 scheme that does not lift to characteristic $\ne 2$.

### Archived Compressed LRAT Proofs (SHA-256 Registry)
30 single-shot `.lrat.gz` proofs totaling `76.86 MB` are archived locally under `results/proofs/` (git-ignored per `> 10 MB` rule; full 30-file manifest in [proofs_manifest.json](results/proofs_manifest.json)). Key hashes:
- `calib_gg2_f2_r6.lrat.gz` (2.33 MB): `6116a97a4f0a1c306d4a7e3c7fb768c61598d2c9517aa3a4610bdc3280982a1f`
- `calib_C_mult_f3_r2.lrat.gz` (1.16 KB): `4587fc4e706dc1d35c97a6ca50a12563d52767d4b7fc1caf8f003dcdb8d608ed`
- `ss2_f2_r5.lrat.gz` (298.7 KB): `48a5d08c9134e5818cb772340891a9d772eca6def565b4905942b2691e8e4460`
- `ul2_f2_r4.lrat.gz` (39.7 KB): `40a0c73f3e8fcb16d22ad622ea368f50db1b2cac95474f04c07fd7d82c07523d`
- `ug2_f2_r5.lrat.gz` (396.2 KB): `4a8ea51cc43e6a13e7aaea7d1ac1bb72e6acd6e6c264739e5fd378becc260715`
- `ug2_f3_r5.lrat.gz` (24.08 MB): `5c11e4e7d40620e1bf8f25a182ac5e3921d97e8ea87927dbb2ce001d49df26e6`
- `kt3_f2_r5.lrat.gz` (370.6 KB): `b6d89b343ae3c1d54c937ca419aabe94665e06513fa68209fd889f08be232aac`

*(Multi-branch `orbit_cc` UNSAT certifications — `uu3_f2_r8` 14/14, `uk3_f2_r9` 79/79, `sk3_f2_r9` 97/97 — passed `lrat-check` independently on every single branch prior to per-branch temp cleanup to prevent inode bloat.)*

---

## 5. Scaling Frontier Analysis & Top 2 Bottlenecks for Run 007

### Empirical Scaling Frontier (CaDiCaL 3.1.0 + `lrat-check`)

| Regime | Concise Dims | Rank $r$ | Vars / Clauses | Avg Rate | Observed Tractability |
|---|---|---:|---:|---:|---|
| $\mathbb{F}_2$ small ($n=2$, `kt3`) | $3\times 3\times 5$ to $4\times 4\times 4$ | 4–6 | 390–715 / 1.4k–2.7k | ~35k confl/s | **< 1s** single-shot |
| $\mathbb{F}_2$ mid ($n=3$) | $6\times 3\times 8$, $6\times 6\times 6$ | 8–9 | 2.1k–3.2k / 8.6k–13.2k | ~42k confl/s | **Closed in 0.5–1.5 min wall on 16 cores** via 2-level orbits (`uu3 r=8`, `uk3 r=9`, `sk3 r=9`) |
| $\mathbb{F}_2$ frontier ($n=3,4$) | $6\times 6\times 9$ (`ul3`, `kt4`), $6\times 3\times 8$ (`uk3`) | 9–10 | 2.3k–4.5k / 9.5k–19.1k | ~30k confl/s | **Sharp cliff:** `kt4 r=9` 50/63 UNSAT, `ul3 r=9` 20/25 UNSAT, `uk3 r=10` 5/7 1-lvl UNSAT (0/48 2-lvl in 60s) |
| $\mathbb{F}_2$ large ($n=3,4$) | $6\times 9\times 9$, $10\times 10\times 10$, $6\times 6\times 15$ | 12–15 | 8.9k–19.9k / 39k–88k | ~22k confl/s | **Beyond raw CDCL:** 0/2–1/3 branches in 60s |
| $\mathbb{F}_3$ small ($n=2$) | $3\times 3\times 4$ to $3\times 4\times 4$ | 4–5 | 625–1,100 / 2.6k–5.0k | ~30k confl/s | **0.2s–9.8s** single-shot (~20–60x harder than $\mathbb{F}_2$ at same dims) |
| $\mathbb{F}_3$ frontier ($n=3$) | $6\times 6\times 6$, $6\times 3\times 8$ | 8–9 | 5.1k–7.7k / 24.5k–37.2k | ~31k confl/s | **Hard:** `uu3 r=8` 12/50 UNSAT, `uk3 r=9` 3/75 UNSAT at 60s/branch (~4–6x larger clauses & $3^d$ search space vs $\mathbb{F}_2$) |

### Top 2 Bottlenecks to Solve in Run 007
1. **No Algebraic Substitution / Slice-Peeling Pre-Reduction:** Raw SAT searches all $r$ terms simultaneously, hitting an exponential cliff at $r \ge 10$ over $\mathbb{F}_2$ ($r \ge 8$ over $\mathbb{F}_3$). Every structured MM tensor has sparse corner/diagonal slices (e.g., `uu3`, `ul3`, `uk3`, `kt4`) where **exact Alder-Strassen / substitution peeling** eliminates $k = 2$–$4$ rank-1 terms and shrinks the remaining tensor to rank $r' = r - k \le 7$, dropping `uu3 (r=9)`, `ul3 (r=9..12)`, `kt4 (r=9..11)`, and `uk3 (r=9, \mathbb{F}_3)` straight back into the `< 10s` SAT/LRAT sweet spot!
2. **CDCL Blindness to $\mathbb{F}_2$/$\mathbb{F}_3$ Linear Algebra & Missing Lookahead Cubing:** Pure CDCL wastes millions of conflicts rediscovering linear dependence (e.g., `kt3_f3_r5` needed 205k conflicts to detect a trivial 6D span vs rank 5!) and our 2-level `(A[:,0], B[:,0])` split still leaves heavy skew between the `n_forbidden=0` branches (which time out) and the `n_forbidden=50+` branches (which finish in `0.05s`). Combining **rank/span-forcing linear-algebraic constraints** (or CryptoMiniSat/Gauss-Jordan XOR preprocessing + `march_cu` lookahead cubing on the `~5–13` hard straggler branches) will eliminate the heavy tail and close `kt4_f2_r9`, `ul3_f2_r9`, `uu3_f2_r9`, and `uk3_f3_r9` cleanly.
