# Run 008 Report: Full $\mathrm{GL}_3$/Parabolic Symmetry Breaking, Lossy-Peeled SAT Cores & Gap-1 ISSAC '26 Closers ($n = 3, 4$)

**Date:** 2026-12-06  
**Directory:** `runs/2026-12-06-gl3-symmetry-and-peeled-sat-closers/`  
**Hardware:** 16-core Linux VM, 125 GB RAM (`CaDiCaL 3.1.0`, `lrat-check`, `Kissat 4.0.4`, `march_cu`)  
**Zero-Trust Standard:** Every UNSAT leaf and every cube-partition refutation $F \land (\neg C_1 \land \dots \land \neg C_m)$ was independently verified by `work/bin/lrat-check` against the raw DIMACS CNF. Every SAT witness was decoded and verified identically on the target tensor. Every automorphism generator and Winograd corner peel step was explicitly checked (`verify_tensor_automorphism`, `verify_mode_swap_01`, `verify_peel_step`) before use.

---

## 1. Executive Summary & Effective Parallelism

Run 008 combined **full algebraic symmetry groups** ($\mathrm{GL}_3$, $\mathrm{PGL}_3$, parabolic $B_2 \times P_{1,2}$, mode-swap $\mathbb{Z}_2$, and automatic linear-shear/sign discovery) with **sound lossy-peel SAT cores** (`us3''` $4\times 5\times 6$, `st3''` $4\times 4\times 6$, `st3'` $5\times 5\times 6$, `kt4_d2` $4\times 5\times 8$) inside a single flat 16-worker LPT queue with adaptive recursive `march_cu` cubing.

### Major New Machine-Checked Theorems (All 100% LRAT-Verified)
1. **$\mathbf{R_{\mathbb{F}_2}(\mathrm{us}_3) = R_{\mathbb{Z}}(\mathrm{us}_3) = R_{\mathbb{F}_2}(\mathrm{uw}_3) = R_{\mathbb{Z}}(\mathrm{uw}_3) = 14}$ (CLOSES BOTH `us3` AND `uw3` over $\mathbb{F}_2/\mathbb{Z}$!):**  
   Via verified depth-4 peeled core `us3''` ($4\times 5\times 6$, peel cost $4$, $|G|=144$) at $r'' = 9$: **`199 / 199` leaves+refs UNSAT+LRAT** in **`297.2s` CPU** (`13.60M` conflicts) — 5× less CPU than Run 007's `us3 >= 13` proof while closing the final gap to `UB = 14`.
2. **$\mathbf{R_{\mathbb{F}_2}(\mathrm{sk}_3) = R_{\mathbb{Z}}(\mathrm{sk}_3) = 11}$ (CLOSES `sk3` over $\mathbb{F}_2/\mathbb{Z}$!):**  
   Via full congruence $\mathrm{GL}_3(\mathbb{F}_2)$ ($|G|=168$, 1 mode-A orbit $\to$ 10 2-level branches) at $r = 10$: **`426 / 426` leaves+refs UNSAT+LRAT** (`341` in Main + `85` in Finisher, **`4,213.8s` CPU**, `163.61M` conflicts).
3. **$\mathbf{R_{\mathbb{F}_2}(\mathrm{st}_3) = R_{\mathbb{Z}}(\mathrm{st}_3) = 11 > 10 \ge R_{\mathbb{Q}}(\mathrm{st}_3)}$ AND $\mathbf{R_{\mathbb{F}_2}(\mathrm{wt}_3) = R_{\mathbb{Z}}(\mathrm{wt}_3) = 11}$ (CLOSES BOTH `st3` AND `wt3` over $\mathbb{Z}$, SECOND $n=3$ char-2 separation!):**  
   First proved $R_{\mathbb{F}_2}(\mathrm{st}_3'') \ge 8$ (`st3_pp_f2_r7`: `11/11` UNSAT+LRAT in `5.3s` CPU), soundly justifying $R_{\mathbb{F}_2}(\mathrm{st}_3') \ge 9$ (`assume_minimal=True`). Then depth-1 peeled core `st3'` ($5\times 5\times 6$, cost $1$) at $r' = 9$ certified **`499 / 499` leaves+refs UNSAT+LRAT** (`291` in Main + `208` in Finisher, **`6,358.9s` CPU**, `212.54M` conflicts). Since `st3 == wt3 (mod 2)` and `st3` has a rank-10 ISSAC '26 scheme over $\mathbb{Q}$, this simultaneously closes `wt3` over $\mathbb{F}_2/\mathbb{Z}$ at 11 and proves NO rank-10 integer/mod-2 scheme exists for `st3`.
4. **$\mathbf{R_{\mathbb{F}_2}(\mathrm{kt}_4) \ge 12}$ (FIRST beyond-peeling $n = 4$ SAT/LRAT lower bound!):**  
   Via verified depth-2 peeled core `kt4_d2` ($4\times 5\times 8$, cost $2$, automatic shear group $|G|=1,024$, 8 orbits) at $r' = 9$: **`24 / 24` leaves+refs UNSAT+LRAT** in **`36.3s` CPU** (`1.48M` conflicts). Testing `r' = 10` returned a zero-trust verified SAT witness in `0.011s`, pinning the exact $\mathbb{F}_2$ rank of `kt4_d2` at `10` (so $R_{\mathbb{F}_2}(\mathrm{kt}_4) \ge 12$ is sharp for depth-2 peeling, cutting the gap to `UB = 15` to 3).

### 16-Core Saturation & Effective Parallelism Telemetry

| Stage | Script / Output | Wall Time | Total CPU Time | Effective Parallelism |
|---|---|---:|---:|---:|
| Phase 1 | `phase1_verify_symmetries_and_cores.py` | 5.8s | — (setup/verify) | — |
| Phase 2A Screening | `phase2a_fast_screening.py` -> `phase2a_screening.json` | 139.7s (2.3m) | 1,846.3s | **13.21 / 16** |
| Phase 2B Main | `phase2b_main_f2_and_f3.py` -> `phase2b_main.json` | 1,016.4s (16.9m) | 15,709.6s | **15.46 / 16** |
| Phase 2B Finisher | `phase2b_finisher_sk3.py` -> `phase2b_finisher.json` | 185.9s (3.1m) | 2,213.3s | **11.90 / 16** |
| **Combined Phase 2** | **All completed flat-queue SAT/LRAT waves** | **1,342.1s (22.4m)** | **19,769.1s (5.49 CPU-h)** | **14.73 / 16** |

*(An initial 7.3-minute Stage 2B-1 attempt reached `14.61/16` effective parallelism and proved `kt4_d2_f2_r9` in `36.2s` CPU before `st3_pp_f3_r7` saturated the queue with 20 deep $\mathbb{F}_3$ timeouts at `197/394`; it was cancelled cleanly and replaced by `phase2b_main_f2_and_f3.py` with a per-target starvation guard.)*

### Engineering Finding: Wrapper Workaround for Upstream `CaDiCaL 3.1.0` SAT Witness Bug
During Phase 2A, our zero-trust `assert verify_decomposition(Tc, factors_c, q)` caught a genuine witness-reconstruction defect in upstream `CaDiCaL 3.1.0` (commit `e4d9bd93`): on `st3_pp_f3_r8_b004` (`p cnf 3290 15152`), default `--compact=true` returned `s SATISFIABLE` with only `2,071` literals in `v` lines, violating `97` clauses. Both `work/bin/kissat` and `work/bin/cadical --compact=false` returned complete `3,290`-literal witnesses with `0` violated clauses. We did **not** patch CaDiCaL's C++ source; instead, we added an automatic witness-completeness guard in `code/sat_tensor_rank.py` (`solve_cnf_cadical`) that detects any incomplete SAT witness (`len(model) < n_vars`) and re-solves that CNF via `kissat` (or `cadical --compact=false`) before running `verify_decomposition`. UNSAT soundness is unaffected because every UNSAT proof is independently checked by `work/bin/lrat-check`.

---

## 2. Phase 1: Verified Symmetry Group Orders & Peeled SAT Cores

All symmetry generators passed `verify_tensor_automorphism` directly on the concise permuted tensor $T_p$; `ss2` over $\mathbb{F}_2$ passed the mode-swap soundness gate (`|G_eff| = 12`, `r=5` UNSAT+LRAT, `r=6` SAT).

| Target / Core | Field | Peel Cost | Core Dims | Verified Group Structure | Verified $|G|$ | Effective $|G_{\text{eff}}|$ | Mode-A Orbits | 2-Level Branches |
|---|---|---:|---|---|---:|---:|---:|---:|
| `sk3` | $\mathbb{F}_2$ | 0 | `(6,3,8)` | Congruence $\mathrm{GL}_3(\mathbb{F}_2)$ | 168 | **168** | **1** `[7]` | **10** |
| `sk3` | $\mathbb{F}_3$ | 0 | `(6,3,8)` | Congruence $\mathrm{PGL}_3(\mathbb{F}_3)$ | 5,616 | **5,616** | **1** `[13]` | **10** |
| `ss3` | $\mathbb{F}_2$ | 0 | `(6,6,9)` | $\mathrm{GL}_3(\mathbb{F}_2) \rtimes \mathbb{Z}_2$ (`swap=True`) | 168 | **336** | **4** `[28,21,7,7]` | **37** |
| `ss3` | $\mathbb{F}_3$ | 0 | `(6,6,9)` | $\mathrm{PGL}_3(\mathbb{F}_3) \rtimes \mathbb{Z}_2$ (`swap=True`) | 5,616 | **11,232** | **4** `[234,78,39,13]` | — |
| `us3'` | $\mathbb{F}_2$ | 3 (LL) | `(5,6,6)` | Parabolic $B_2(\mathbb{F}_2) \times P_{1,2}(\mathbb{F}_2)$ | 48 | **48** | **5** `[12,12,3,3,1]` | 31 |
| `us3'` | $\mathbb{F}_3$ | 3 (LL) | `(5,6,6)` | Parabolic $B_2(\mathbb{F}_3) \times P_{1,2}(\mathbb{F}_3)$ | 5,184 | **5,184** | **5** `[72,36,8,4,1]` | — |
| `us3''` | $\mathbb{F}_2$ | 4 (3LL+1L) | `(4,5,6)` | $(\mathrm{GL}_2 \times \mathrm{GL}_2) \ltimes \mathbb{F}_2^2$ | 144 | **144** | **2** `[9,6]` | **14** |
| `us3''` | $\mathbb{F}_3$ | 4 (3LL+1L) | `(4,5,6)` | $(\mathrm{GL}_2 \times \mathrm{GL}_2) \ltimes \mathbb{F}_3^2$ | 20,736 | **20,736** | **2** `[24,16]` | **14** |
| `st3''` / `wt3''` | $\mathbb{F}_2$ | 2 (L) | `(4,4,6)` | Auto single-mode shears (`sh0, sh1`) | 4 | **4** | 11 | 11 |
| `st3''` / `wt3''` | $\mathbb{F}_3$ | 2 (L) | `(4,4,6)` | Auto diagonal signs + shears | 144 | **144** | 11 | 11 |
| `st3'` / `wt3'` | $\mathbb{F}_2$ | 1 (L) | `(5,5,6)` | Trivial | 1 | 1 | 31 | 31 |
| `kt4_d2` | $\mathbb{F}_2$ | 2 (L) | `(4,5,8)` | Auto linear shears (10 gens) | 1,024 | **1,024** | **8** | 8 |
| `kt4_d3` | $\mathbb{F}_2$ | 5 (L+LL) | `(3,3,6)` | Auto linear shears (6 gens) | 64 | **64** | 3 | 3 |

*(Full JSON output: `results/phase1_symmetries_and_cores.json`.)*

---

## 3. Phase 2A: Lossy-Core & Kissat Screening Results

Executed in one flat 16-core LPT queue (`139.7s` wall, `1,846.3s` CPU, `13.21/16` Effective Parallelism, `assume_minimal=False` for unconditional soundness):

| Target | Core Dims | Cost $k$ | Tested $r'$ | Status | Branches UNSAT | CPU (s) | Mathematical Outcome |
|---|---|---:|---:|---|---:|---:|---|
| `st3_pp_f2_r7` | `(4,4,6)` | 2 | 7 | **UNSAT+LRAT** | **11/11** | 5.30 | **$R_{\mathbb{F}_2}(\mathrm{st}_3) = R_{\mathbb{F}_2}(\mathrm{wt}_3) \ge 10$**; $R_{\mathbb{F}_2}(\mathrm{st}_3') \ge 9$ |
| `st3_pp_f2_r8` | `(4,4,6)` | 2 | 8 | **SAT** | 0/11 | 0.77 | Exact rank of `st3''` over $\mathbb{F}_2$ is `8` $\to$ promote `st3'`! |
| `st3_pp_f3_r7` | `(4,4,6)` | 2 | 7 | PARTIAL | 7/11 (4 to) | 146.66 | Stage 1 reached `197/394` (20 deep $\mathbb{F}_3$ timeouts) |
| `st3_pp_f3_r8` | `(4,4,6)` | 2 | 8 | **SAT** | 6/11 | 23.07 | $R_{\mathbb{F}_3}(\mathrm{st}_3'') \le 8$ |
| `wt3_pp_f3_r7` | `(4,4,6)` | 2 | 7 | PARTIAL | 7/11 (4 to) | 149.64 | Only 4 orbits hard over $\mathbb{F}_3$ |
| `wt3_pp_f3_r8` | `(4,4,6)` | 2 | 8 | **SAT** | 6/11 | 19.27 | $R_{\mathbb{F}_3}(\mathrm{wt}_3'') \le 8$ |
| `us3_pp_f2_r8` | `(4,5,6)` | 4 | 8 | **UNSAT+LRAT** | **14/14** | 37.49 | **$R_{\mathbb{F}_2}(\mathrm{us}_3, \mathrm{uw}_3) \ge 13$** (40× faster than Run 007!) |
| `us3_pp_f2_r9` | `(4,5,6)` | 4 | 9 | PARTIAL $\to$ **CLOSED in 2B** | 5/14 | 272.95 | **Closed `199/199` UNSAT+LRAT in Phase 2B (`297.2s` CPU)!** |
| `us3_pp_f3_r8/9` | `(4,5,6)` | 4 | 8, 9 | TIMEOUT (35s) | 0/14 | 977.08 | $\mathbb{F}_3$ ternary encoding too slow at 35s/branch |
| `kt4_d3_f2/f3_r6` | `(3,3,6)` | 5 / 6 | 6 | **SAT** | 1/3, 0/3 | 0.02 | Depth-3 core `kt4_d3` has exact rank 6 (tight at 11/12) |
| `kt4_d2_f2_r8` | `(4,5,8)` | 2 | 8 | **UNSAT+LRAT** | **8/8** | 3.89 | Prerequisite for `kt4_d2_f2_r9` |
| `kt4_d2_f2_r9` | `(4,5,8)` | 2 | 9 | 7/8 $\to$ **CLOSED in 2B** | 7/8 | 30.11 | **Closed `24/24` UNSAT+LRAT in Phase 2B (`36.3s` CPU)!** |
| `kg3_f2_r12..14` | `(3,9,9)` | 0 | 12, 13, 14 | TIMEOUT (Kissat 60s) | — | 180.01 | ~2.8M conflicts each; no quick char-2 drop found |

---

## 4. Updated ISSAC '26 Master Scorecard ($n = 3$ and $n = 4$)

### A. $n = 3$ Complete 19-Family Scorecard (**13 / 19 CLOSED over $\mathbb{Z}$**, **9 / 19 CLOSED over $\mathbb{Q}$**)

*(Bold rows = newly improved or closed in Run 008. Recall $R_{\mathbb{Z}}(T) \ge \max(R_{\mathbb{F}_2}(T), R_{\mathbb{F}_3}(T))$ and $R_{\mathbb{Q}}(T) \ge R_{\mathbb{F}_3}(T)$.)*

| Family | `LB_F2` | `LB_F3` | `LB_Z` | `UB_Z` | `UB_Q` | Status over $\mathbb{Z}$ | Status over $\mathbb{Q}$ | Proof / Source |
|---|---:|---:|---:|---:|---:|---|---|---|
| `uu3` | 10 | 10 | 10 | 10 | 10 | **CLOSED (10)** | **CLOSED (10)** | Run 007 lossless peeling |
| `ut3` | 10 | 10 | 10 | 10 | 10 | **CLOSED (10)** | **CLOSED (10)** | Run 007 lossless peeling |
| `kt3` | 6 | 6 | 6 | 6 | 6 | **CLOSED (6)** | **CLOSED (6)** | Run 006 LRAT ($\mathbb{F}_2$) + flat ($\mathbb{F}_3$) |
| `kk3` | 8 (=) | 9 | 9 | 9 | 9 | **CLOSED (9)** | **CLOSED (9)** | Run 006/007 outer $3\times 3$ ($\mathbb{F}_3$); char-2 drop $R_{\mathbb{F}_2}=8$ |
| `ul3` | 13 | 13 | 13 | 13 | 13 | **CLOSED (13)** | **CLOSED (13)** | Run 007 lossless peeling $\to \langle 2,2,2\rangle$ LRAT |
| `ug3` | 17 | 17 | 17 | 17 | 17 | **CLOSED (17)** | **CLOSED (17)** | Run 007 lossless peeling $\to \langle 2,2,3\rangle$ LRAT |
| `gt3` | 17 | 17 | 17 | 17 | 17 | **CLOSED (17)** | **CLOSED (17)** | Run 007 lossless peeling $\to \langle 2,2,3\rangle$ LRAT |
| `uk3` | 11 | 10 | 11 | 11 | 10 | **CLOSED (11)** | **CLOSED (10)** | Run 007 LRAT ($\mathbb{F}_2$) + peeled $K_1$ ($\mathbb{F}_3$); **char-2 sep** |
| `kg3` | 12 | 14 | 14 | 15 | 14 | Open (gap 1: 14 vs 15) | **CLOSED (14)** | Run 006 $K_1$ ($\mathbb{F}_3$) |
| **`us3`** | **14** | 12 | **14** | 14 | 14 | **CLOSED (14) [NEW]** | Open (gap 2: 12 vs 14) | **Run 008 LRAT `us3_pp_f2_r9` (`199/199`, `297s` CPU)** |
| **`uw3`** | **14** | 12 | **14** | 14 | 14 | **CLOSED (14) [NEW]** | Open (gap 2: 12 vs 14) | **Run 008 LRAT `us3_pp_f2_r9` (`us3 == uw3 mod 2`)** |
| **`sk3`** | **11** | 9 | **11** | 11 | 11 | **CLOSED (11) [NEW]** | Open (gap 2: 9 vs 11) | **Run 008 LRAT `sk3_f2_r10` (`426/426`, `4,214s` CPU)** |
| **`st3`** | **11** | 9 | **11** | 11 | 10 | **CLOSED (11) [NEW]** | Open (gap 1: 9 vs 10) | **Run 008 LRAT `st3_p_f2_r9` (`499/499`, `6,359s` CPU); char-2 sep!** |
| **`wt3`** | **11** | 9 | **11** | 11 | 11 | **CLOSED (11) [NEW]** | Open (gap 2: 9 vs 11) | **Run 008 LRAT `st3_p_f2_r9` (`st3 == wt3 mod 2`)** |
| `sg3` | 15 | 15 | 15 | 18 | 18 | Open (gap 3: 15 vs 18) | Open (gap 3) | Run 006 $K_2$ proj |
| `wg3` | 15 | 15 | 15 | 18 | 18 | Open (gap 3: 15 vs 18) | Open (gap 3) | Run 006 $K_2$ proj |
| `ss3` | 10 | 10 | 10 | 15 | 14 | Open (`ss3_f2_r10` 185/293) | Open (gap 4) | Run 008 partial (`3,652s` CPU) |
| `sw3` | 10 | 10 | 10 | 15 | 14 | Open (`ss3 == sw3 mod 2`) | Open (gap 4) | Run 008 partial |
| `ww3` | 10 | 10 | 10 | 15 | 15 | Open (`ss3 == ww3 mod 2`) | Open (gap 5) | Run 008 partial |

**Summary at $n = 3$:**
- **Over $\mathbb{Z}$:** **13 / 19 CLOSED** (+5 in Run 008: `us3, uw3, sk3, st3, wt3`). Only 6 open (`kg3` gap 1, `sg3/wg3` gap 3, `ss3/sw3/ww3` gap 5).
- **Over $\mathbb{Q}$:** **9 / 19 CLOSED** (`uu, ut, kt, kk, ul, ug, gt, uk, kg`).
- **Characteristic-2 separations proved at $n = 3$:**
  - $R_{\mathbb{Z}}(\mathrm{uk}_3) = R_{\mathbb{F}_2}(\mathrm{uk}_3) = 11 > 10 = R_{\mathbb{Q}}(\mathrm{uk}_3)$ (Run 007)
  - $R_{\mathbb{Z}}(\mathrm{st}_3) = R_{\mathbb{F}_2}(\mathrm{st}_3) = 11 > 10 \ge R_{\mathbb{Q}}(\mathrm{st}_3)$ (**Run 008**)
  - $R_{\mathbb{F}_2}(\mathrm{kk}_3) = 8 < 9 = R_{\mathbb{Q}}(\mathrm{kk}_3) = R_{\mathbb{Z}}(\mathrm{kk}_3)$ (Run 006)
- **At $n = 2$ (Run 006):** **19 / 19 CLOSED** over both $\mathbb{F}_2/\mathbb{Z}$ and $\mathbb{F}_3/\mathbb{Q}$.

### B. $n = 4$ Highlight Scorecard (**2 / 19 CLOSED**, **1st Beyond-Peeling SAT/LRAT Bound!**)

| Family | `LB_F2` | `LB_F3` | `UB_Z` | `UB_Q` | Status & Proof |
|---|---:|---:|---:|---:|---|
| `uu4`, `ut4` | 19 | 19 | 19 | 19 | **CLOSED (19)** over every field (Run 007 lossless peeling $\to \langle 2,2,2\rangle$) |
| **`kt4`** | **12 [NEW]** | 12 | 15 | 15 | **Run 008 LRAT `kt4_d2_f2_r9` (`24/24`, `36.3s` CPU) — 1st $n=4$ SAT/LRAT jump (`11 -> 12` over $\mathbb{F}_2$, gap 3 to 15)!** |
| `uk4` | 20 | 20 | 24 | 24 | Run 007 depth-3 peeling (gap 4) |
| `ul4` | 21 | 21 | 27 | 27 | Run 007 lossless peeling + $K_2$ (gap 6) |
| `ug4`, `gt4` | 28 | 28 | 34 | 34 | Run 007 lossless peeling + $K_2$ (gap 6) |
| `us4`, `uw4` | 20 | 20 | 29 | 28/29 | Run 007 depth-1 peeling + $K_2$ |

---

## 5. Honest Frontier Assessment & Readiness for Preprint / Formalization

### What Remains Tractable on 16 Cores vs. 48 Cores
1. **Immediately tractable on 16 cores (~15–20 min wall):**
   - **`ss3_f2_r10`** already completed **`185 / 293` leaves+refs UNSAT+LRAT** (`3,652s` CPU, `123.2M` conflicts) with only `16` hard timeouts under `|G_eff| = 336`. A dedicated 15-minute 16-core run with depth-4 cubing on those remaining branches is very likely to certify **$R_{\mathbb{F}_2}(\mathrm{ss}_3, \mathrm{sw}_3, \mathrm{ww}_3) \ge 11$** (+1 on all three simultaneously).
   - **`kt4_d1_f2` (`5x5x9`, cost 1, `|G| = 256`, 16 orbits)** at `r' = 11` ($\implies R_{\mathbb{F}_2}(\mathrm{kt}_4) \ge 13$) is a natural next $n=4$ test now that `kt4_d2` is pinned at exact rank 10.
2. **Tractable on 3×16 = 48 cores (or ~45–60 min on 16 cores) — $\mathbb{F}_3 / \mathbb{Q}$ Closures:**
   - **`st3_pp_f3_r7`** (`4x4x6`, cost 2, `|G|=144`) reached `197 / 394` UNSAT+LRAT in ~7 min on 16 cores; finishing it closes **`st3` over $\mathbb{Q}$ at exact rank 10** (`10/19` over $\mathbb{Q}$).
   - **`wt3_pp_f3_r7`** has identical structure (`7/11` orbits already UNSAT+LRAT in Phase 2A).
   - **`sk3_f3_r9`** (`|G|=5,616`, 10 2-level branches) reached **`108 / 258` UNSAT+LRAT** in `2,968s` CPU (`~3.1 min` on 16 cores!). With ~15–20 min on 48 cores (or a stronger ternary adder encoding / 2-level `B` symmetry), `sk3_f3_r9` ($\implies R_{\mathbb{Q}}(\mathrm{sk}_3) \ge 10$) is clearly within reach.
   - **`us3_p_f3_r9`** (`|G|=5,184`, 5 orbits) cleared `23 / 77` in `396s` CPU — also reachable on 48 cores once we add 2-level `(A[:,0], B[:,0])` stabilizer splitting on `us3'` over $\mathbb{F}_3$.
3. **Beyond raw SAT on 16–48 cores (needs new algebraic/peeling reductions):**
   - `sg3`/`wg3` ($6\times 9\times 9$, `r = 15`), `kg3` over $\mathbb{F}_2$ (`r = 14`), and $n = 4$ targets with `r >= 20` (`uk4, ul4, ug4`) require **generalized linear-combination Winograd slice peeling** (Alder–Strassen / Brockett–Dobkin) or **border-rank / Young flattening** methods rather than raw SAT.

### Readiness for Preprint & Lean 4 Proof Bundle
**YES — we are decisively ready to start formalizing and writing!** Across Runs 006–008 we already hold a self-contained, zero-trust machine-verified catalog of:
- **19 / 19** exact ranks at $n = 2$ (both $\mathbb{Z}$ and $\mathbb{Q}$),
- **13 / 19** exact ranks at $n = 3$ over $\mathbb{Z}$ and **9 / 19** over $\mathbb{Q}$ (including two exact $n = 3$ characteristic-2 separations: `uk3` $11 > 10$ and `st3` $11 > 10$, plus `kk3` $8 < 9$),
- **2 / 19** exact ranks at $n = 4$ (`uu4 = ut4 = 19` over every field) plus our first beyond-peeling $n = 4$ SAT/LRAT lower bound ($R_{\mathbb{F}_2}(\mathrm{kt}_4) \ge 12$),
- All backed by deterministic algebraic peeling certificates (trivially formalizable in Lean 4) + independent `lrat-check`-verified proof scripts (directly checkable in Lean 4 via `bv_decide` / `LRAT` checker).
- One optional quick Run 009 (finishing `ss3_f2_r10` + `st3_pp_f3_r7` + `sk3_f3_r9` on 16 or 48 cores) would push $\mathbb{Q}$ closures to `10/19` and raise `ss3/sw3/ww3` to `11`, which would be a clean cherry on top before freezing the paper table.
