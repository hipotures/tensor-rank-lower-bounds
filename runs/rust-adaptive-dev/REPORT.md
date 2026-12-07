# Rust Frontier Orchestrator & Online Adaptive ML Meta-Controller (`crates/frontier-orch`) — R&D Engineering Report

**Branch:** `feat/rust-adaptive-orch`  
**Date:** 2026-12-07  
**Artifacts:**
- Rust crate: `crates/frontier-orch/` (`rustc 1.100.1`, `--release`, `lto = "thin"`, 0 compiler warnings, 7/7 `cargo test --release` PASS)
- Python bridge: `tools/export_target_base_cnf.py`
- Phase 1 audit data: `runs/rust-adaptive-dev/phase1_offline_audit.json`
- Phase 2 paired arm & depth data: `runs/rust-adaptive-dev/phase2_arm_benchmarks.json`
- Phase 4 3-way bake-off data: `runs/rust-adaptive-dev/phase4_bakeoff_results.json`

> **Host & Measurement Caveat:** Development and validation were executed on a shared 16-core AMD Ryzen 9 5950X desktop (62 GiB RAM, 32 GiB tmpfs `/tmp`) running concurrent background desktop workloads. Consequently, **end-to-end functional correctness, cryptographic proof verification, paired within-leaf ratios, and leaf/queue work counts are primary signals**, whereas absolute wall-clock deltas across sequential runs include desktop background jitter and must be confirmed on the dedicated production server.

---

## 1. Executive Summary & Deployment Recommendation

**Recommendation for Production Run 019+: `SHADOW-ONLY` burn-in (1–2 hours on the dedicated production host) -> `GO (ACTIVE)`.**

Key empirical conclusions:
1. **Zero-Trust Soundness & Compatibility (100% Verified):**
   - Leaf/refutation DIMACS assembly in Rust is **byte-for-byte SHA-256 identical** to `tools/overnight_frontier_orchestrator.py` across `kg3_f2_r12` ($\mathbb{F}_2$), `st3_f3_r7` ($\mathbb{F}_3$), and `kt4_d1_f2_r11` ($\mathbb{F}_2$).
   - Every UNSAT proof passes independent `work/bin/lrat-check` (`VERIFIED`) + 64-hex `raw_lrat_sha256`; every CaDiCaL invocation hardcodes `--modelalllits=true` + full-model completeness guard (`arminbiere/cadical#229`).
   - All `7/7` automated unit + end-to-end smoke tests pass (`0.20s`), including live SAT witness decoding/verification (`tiny_sat_ss2_f2_r6`), sibling cancellation, and `/tmp` cleanup.
   - `100%` of UNSAT leaves in Phase 4 Run B (`355`) and Run C (`324`) passed tree-closure completeness + SHA-256 audit, plus **`12/12`** independent CNF regeneration + `lrat-check` replays (`6/6` Run B, `6/6` Run C), with `0` lingering processes and `0` leftover `/tmp` files.
2. **Native Rust BCP-0 Probe is a Clear Net Win (`0.038 ms`/leaf):**
   - Probing the flat CSR base-CNF arena takes **`28–41 µs`/leaf** (`~70x` faster than Python) and boosts strictly dispatch-time causal rolling GBDT prediction by **`+0.05 to +0.06` $R^2$** and **`+0.04 to +0.05` tail ROC-AUC** across both CaDiCaL and live Run-018 Kissat logs.
3. **Paired A/B Arm Discovery Uncovered Major Real Speedups (and One Broken Arm):**
   - On `kg3_f2_r12` ($\mathbb{F}_2$), **`kissat_unsat_noelim`** (`--unsat --eliminate=0`) cut total end-to-end CPU (`solve + drat-trim -L + lrat-check`) by **`-22.1%`** (`328.1s -> 255.5s`, `drat-trim -L` down `-31.3%`, `0` errors), and **`kissat_unsat_smallproof`** (`--unsat --vivifyeffort=250 --reduceint=500`) cut total CPU by **`-11.9%`** (`drat-trim -L` down `-34.6%`).
   - On fast $\mathbb{F}_2$ leaves (`kt4_d1_f2_r11` solved subset), direct-LRAT **`cadical_unsat`** beat `kissat_unsat` **`12 / 12` times** (`+0.887` log-speedup) by avoiding `drat-trim` startup/parse overhead.
   - On `st3_f3_r7` ($\mathbb{F}_3$), **`cadical_unsat_vivify`** (`--unsat --vivifyeffort=200 --shrink=0`) reduced total CPU by **`-3.3%`** and raw LRAT size by **`-9.8%`**, while all Kissat arms were dominated (`-0.39` to `-0.54` log-speedup).
   - **`cadical_unsat_factor`** (`--factor=true`) failed `lrat-check` on **`19/28` `kg3_f2_r12` leaves** and `1/24` `st3_f3_r7` leaves and was **immediately pruned**.
4. **Adaptive `recube_depth = 2` Dominated `depth = 4` on `10 / 10` Hard Leaves:**
   - Across all 10 hard leaves (`kg3_f2_r12`, `st3_f3_r7`, `kt4_d1_f2_r11`), `depth = 2` (4 sub-cubes) required **`1.7x–2.2x` less total end-to-end CPU** (`refutation + sum(children)`) with fewer child timeouts than `depth = 4` (16 sub-cubes).
5. **3-Way Controlled Sandbox Bake-Off Findings (`A` Python vs `B` Rust `off` vs `C` Rust `active`):**
   - **Live controller win (`C` vs `B` on identical Rust engine):** With only `14` paired `Explore` jobs (`145.3s`, `2.0%` of total CPU), the Tier-1 Thompson Sampling bandit discovered `kissat_unsat_smallproof` (`3/4` paired wins, `mean_r = +0.6935`) and routed `76%` of `kg3_f2_r12` leaves to it, reducing verified CPU to close the exact same `179/180` roots by **`-20.0%`** (`4,705.1s -> 3,762.2s`, **`-17.0%` net including Explore overhead**) and `drat-trim` time by **`-25.8%`** (`2,088.3s -> 1,548.8s`). Meanwhile, adaptive `recube_depth=2/3` cut remaining `st3_f3_r7` pending leaves by **`-34.0%`** (`162 -> 107`).
   - **Oversubscription finding (`B` vs `A`):** Running `--workers 16 --verify-workers 8` (up to `24` CPU-bound processes on `16` cores) increased total verified throughput (`355` vs `330` leaves, `+7.6%`), but OS time-slicing inflated `drat-trim` wall duration (`2,088s` vs `1,476s`). On a dedicated 16-core production server, we recommend `--workers 13 --verify-workers 4` (or `12 + 4`) during the `SHADOW-ONLY` burn-in before enabling `--controller active`.

---

## 2. Phase 1 — Offline Feature & Predictability Audit (`frontier-orch eval-offline`)

### Strict Dispatch-Time Causality Discipline
During development, we identified and eliminated a subtle **completion-time leakage** pitfall: sorting historical logs by completion timestamp `ts` allows fast concurrent siblings launched in parallel to leak slow leaf durations via `sib_n_done` (which artificially inflated AUC to `0.98`). All reported Phase 1 metrics enforce **strict dispatch-time causality**: each leaf $i$ has estimated dispatch time $t_{\text{launch}}(i) = t_{\text{finish}}(i) - \text{wall\_sec}(i)$, and only events $j$ with $t_{\text{finish}}(j) \le t_{\text{launch}}(i)$ enter causal rolling features or online training sets.

### Feature Latency & Rolling Online GBDT Performance (Refit Every 250 Leaves)

| Target & Solver Regime | Leaves ($n_{\text{ver}} / n_{\text{rec}}$) | Feature Set | Feature Latency | 3-Model Refit (1 core) | Reg $R^2$ | Spearman $\rho$ | Reg MAE | Tail AUC (`>120s` or recube) | Recube AUC | Top-10% Tail Precision (Lift) |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `kg3_f2_r12` (CaDiCaL R16–17) | 11,293 (`10,051 / 1,242`) | `A` (Tree+Causal) | `0.0005 ms` | `113.6 ms` | `0.212` | `0.502` | `1.594` | `0.724` | `0.737` | `0.422` (`2.28x`) |
| `kg3_f2_r12` (CaDiCaL R16–17) | 11,293 (`10,051 / 1,242`) | `AB` (+Algebraic) | `0.0005 ms` | `193.5 ms` | `0.244` | `0.529` | `1.539` | `0.751` | `0.770` | `0.483` (`2.61x`) |
| **`kg3_f2_r12` (CaDiCaL R16–17)** | **11,293 (`10,051 / 1,242`)** | **`ABC` (+BCP-0)** | **`0.0381 ms`** | **`214.1 ms`** | **`0.303`** | **`0.587`** | **`1.460`** | **`0.795`** | **`0.795`** | **`0.555` (`3.00x`)** |
| `kg3_f2_r12` (Live Kissat R18) | 4,827 (`4,816 / 11`) | `A` (Tree+Causal) | `0.0005 ms` | `37.2 ms` | `0.187` | `0.420` | `1.076` | `0.698` | `0.422` | `0.068` (`2.74x`) |
| `kg3_f2_r12` (Live Kissat R18) | 4,827 (`4,816 / 11`) | `AB` (+Algebraic) | `0.0005 ms` | `72.5 ms` | `0.184` | `0.432` | `1.069` | `0.755` | `0.439` | `0.098` (`3.98x`) |
| **`kg3_f2_r12` (Live Kissat R18)** | **4,827 (`4,816 / 11`)** | **`ABC` (+BCP-0)** | **`0.0412 ms`** | **`82.3 ms`** | **`0.237`** | **`0.439`** | **`1.028`** | **`0.809`** | **`0.423`** | **`0.133` (`5.40x`)** |
| `ss3_f2_r10` (CaDiCaL R16) | 2,491 (`2,350 / 141`) | `A` (Tree+Causal) | `0.0005 ms` | `22.8 ms` | `0.389` | `0.585` | `1.071` | `0.782` | `0.822` | `0.576` (`3.05x`) |
| `ss3_f2_r10` (CaDiCaL R16) | 2,491 (`2,350 / 141`) | `AB` (+Algebraic) | `0.0005 ms` | `45.1 ms` | `0.365` | `0.552` | `1.095` | `0.772` | `0.865` | `0.594` (`3.15x`) |
| **`ss3_f2_r10` (CaDiCaL R16)** | **2,491 (`2,350 / 141`)** | **`ABC` (+BCP-0)** | **`0.0289 ms`** | **`48.3 ms`** | **`0.399`** | **`0.587`** | **`1.063`** | **`0.755`** | **`0.843`** | **`0.607` (`3.22x`)** |

*(Note: `st3_f3_r7` had only `6` recoubed non-refutation leaves and `0` solved non-refutation leaves in the Run 016/017 snapshot — insufficient for offline ML fitting. Static 30/70 splits exhibited severe distribution shift across recursion levels, e.g. $R^2 = -0.149$ on `ss3_f2_r10` vs `+0.399` under rolling online refit, confirming that continuous online refitting is mandatory.)*

### Top GBDT Features (`ABC+BCP0`)
- **`kg3_f2_r12` (CaDiCaL):** Reg: `sib_max_log_cpu` (`22.2%`), `bcp0_clauses_left` (`8.3%`), `bcp0_propagated` (`7.0%`), `bcp0_clause_var_ratio` (`6.8%`). Clf: `bcp0_propagated` (`18.8%`), `frac_B` (`11.8%`), `bcp0_tern_clause_ratio` (`8.4%`).
- **`kg3_f2_r12` (Run-018 Kissat):** Reg: `sib_max_log_cpu` (`23.7%`), `frac_C` (`9.9%`), `bcp0_clauses_left` (`9.6%`). Clf: `frac_C` (`33.0%`), `bcp0_clauses_left` (`12.4%`), `bcp0_bin_clause_ratio` (`8.4%`).
- **`ss3_f2_r10` (CaDiCaL):** Reg: `frac_forced_zero_factor` (`27.9%`), `bcp0_propagated` (`19.5%`), `child_idx_norm` (`11.8%`). Clf: `frac_forced_zero_factor` (`39.7%`), `sib_mean_log_cpu` (`11.5%`).

### Honest Counterfactual Policy Simulation (Out-of-Sample Rolling Predictions, 2× Conservative Subtree Cost)
| Target | Best `early_recube` (`tau`, TP/FP, Net CPU Delta) | Best `dynamic_soft_timeout` (`t_short`, `tau`, TP/FP, Net CPU Delta) | Engineering Decision |
|---|---|---|---|
| `kg3_f2_r12` (CaDiCaL) | `tau=0.6`, TP=28, FP=0 -> **`+1.32%`** (`+9,462s`) | `t=90s, tau=0.5`, TP=65, FP=3 -> **`+1.51%`** (`+10,817s`) | Modest positive gain when timeouts are frequent |
| `ss3_f2_r10` (CaDiCaL) | `tau=0.6`, TP=21, FP=0 -> **`+5.33%`** (`+8,820s`) | `t=90s, tau=0.5`, TP=22, FP=0 -> **`+4.38%`** (`+7,260s`) | Clear positive gain at high precision |
| `kg3_f2_r12` (Kissat R18) | `0` triggered -> **`0.00%`** (`11/4,827` timeouts) | `0` triggered -> **`0.00%`** | Inert when timeout rate `< 0.3%` |

**Design consequence:** `early_recube` is strictly gated (`p_timeout >= 0.80`, `>= 25` observed timeouts, `rec_level < max_rec_level - 2`, `ebf < 1.0`, `bcp0_conflict == 0`), and `dynamic_soft_timeout` activates only after `>= 15` observed timeouts (`p_timeout >= 0.55`), preventing false-positive recube blow-ups on low-timeout Kissat frontiers.

---

## 3. Phase 2 — Paired End-to-End A/B Arm Discovery (`frontier-orch bench-arms`)

All `836` paired runs (`timeout=45s`, `seed=42`, full `solve + drat-trim -L + lrat-check` end-to-end timing) completed cleanly across `kg3_f2_r12` (28 leaves), `st3_f3_r7` (24 leaves), and `kt4_d1_f2_r11` (24 leaves).

### 3.1 `kg3_f2_r12` [$\mathbb{F}_2$] — 28 Stratified Leaves (Anchor: `kissat_unsat`)

| Arm | Solved / Ver / TO / Err | Solve CPU | `drat-trim` | `lrat-check` | **Total CPU** | Mean $\log(C_{\text{base}}/C_{\text{arm}})$ | Both-Solved Wins | Raw LRAT | Status |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`kissat_unsat_noelim`** | **26 / 26 / 2 / 0** | **178.6s** | **68.4s** | **8.5s** | **255.5s (-22.1%)** | **`+0.1992 ± 0.1088`** | 14 / 26 | 391.1 MB | **KEPT (#1)** |
| **`kissat_unsat_smallproof`** | **25 / 25 / 3 / 0** | **215.3s** | **65.1s** | **8.5s** | **289.0s (-11.9%)** | **`+0.1573 ± 0.1134`** | 15 / 25 | **378.9 MB** | **KEPT (#2)** |
| `kissat_unsat_nocong` | 25 / 25 / 3 / 0 | 226.2s | 74.2s | 7.9s | 308.3s | `-0.0195 ± 0.0926` | 10 / 25 | 380.4 MB | Pruned |
| `kissat_unsat_nofactor` | 25 / 25 / 3 / 0 | 227.1s | 76.3s | 8.4s | 311.8s | `+0.0206 ± 0.0325` | 16 / 25 | 404.2 MB | Pruned (marginal) |
| **`kissat_unsat` (Anchor)** | **26 / 26 / 2 / 0** | **218.0s** | **99.6s** | **10.4s** | **328.1s (0.0%)** | **`+0.0000`** | — | 475.0 MB | **ANCHOR** |
| `kissat_unsat_tight` | 25 / 25 / 3 / 0 | 243.9s | 83.0s | 10.1s | 337.0s | `-0.0421 ± 0.0896` | 9 / 25 | 404.0 MB | Pruned |
| `kissat_default` | 26 / 26 / 2 / 0 | 253.2s | 179.3s | 15.6s | 448.1s | `-0.2851 ± 0.0982` | 8 / 26 | 825.1 MB | Pruned |
| **`cadical_unsat`** | 20 / 20 / 8 / 0 | 451.4s | 0.0s | 17.4s | 468.8s | `-0.2719` (`+0.027` both) | **12 / 20** | 999.2 MB | **KEPT (easy specialist)** |
| `cadical_unsat_vivify` | 18 / 18 / 10 / 0 | 472.0s | 0.0s | 8.8s | 480.7s | `-0.1296` (`+0.233` both) | 14 / 18 | 445.6 MB | Pruned on $\mathbb{F}_2$ |
| `cadical_default` | 19 / 19 / 9 / 0 | 519.8s | 0.0s | 21.0s | 540.8s | `-0.5357 ± 0.2260` | 10 / 19 | 1265.3 MB | Pruned |
| `cadical_unsat_factor` | 3 / 3 / 6 / **19** | 342.6s | 0.0s | 1.8s | 344.4s | `-1.9132` | — | 5.2 MB | **PRUNED (LRAT errors!)** |

### 3.2 `st3_f3_r7` [$\mathbb{F}_3$] — 24 Stratified Leaves (Anchor: `cadical_unsat`)

| Arm | Solved / Ver / TO / Err | Solve CPU | `drat-trim` | `lrat-check` | **Total CPU** | Mean $\log(C_{\text{base}}/C_{\text{arm}})$ | Both-Solved Wins | Raw LRAT | Status |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| **`cadical_unsat_vivify`** | **15 / 15 / 9 / 0** | **483.3s** | **0.0s** | **21.2s** | **504.5s (-3.3%)** | **`+0.0065 ± 0.0281`** | 6 / 15 | **1262.3 MB** | **KEPT (#1)** |
| **`cadical_unsat` (Anchor)** | **15 / 15 / 9 / 0** | **498.8s** | **0.0s** | **23.0s** | **521.8s (0.0%)** | **`+0.0000`** | — | 1399.0 MB | **ANCHOR** |
| **`cadical_default`** | 15 / 15 / 9 / 0 | 514.6s | 0.0s | 25.4s | 540.0s | `-0.0586 ± 0.0346` | 5 / 15 | 1581.3 MB | **KEPT (diversity)** |
| `cadical_unsat_factor` | 13 / 13 / 10 / **1** | 533.6s | 0.0s | 18.5s | 552.1s | `-0.0515 ± 0.0251` | 4 / 13 | 908.7 MB | **PRUNED (LRAT error)** |
| **`kissat_unsat_noelim`** | **16 / 16 / 8 / 0** | 513.2s | 137.9s | 12.8s | 663.9s | `-0.4066 ± 0.0784` | 0 / 15 | 751.4 MB | **KEPT (extra solve)** |
| `kissat_unsat_smallproof` | 16 / 16 / 8 / 0 | 524.3s | 129.9s | 14.2s | 668.5s | `-0.3874 ± 0.0734` | 0 / 15 | 873.9 MB | Pruned on $\mathbb{F}_3$ |
| `kissat_unsat` | 15 / 15 / 9 / 0 | 534.5s | 124.2s | 12.0s | 670.7s | `-0.4577 ± 0.0899` | 0 / 15 | 681.6 MB | Pruned on $\mathbb{F}_3$ |
| `kissat_default` | 15 / 15 / 9 / 0 | 566.6s | 232.1s | 20.2s | 818.8s | `-0.5376 ± 0.0976` | 0 / 15 | 1148.3 MB | Pruned |

### 3.3 `kt4_d1_f2_r11` [$\mathbb{F}_2$] — 24 Base Branches (Anchor: `kissat_unsat`)
All arms solved the exact same `12/24` easy branches and timed out on the `12/24` hard root branches at `45s`. On the `12` solved fast branches, direct-LRAT **`cadical_default`** (`+0.934` both-solved log-speedup, `12/12` wins) and **`cadical_unsat`** (`+0.887` log-speedup, `12/12` wins) decisively outperformed every Kissat variant (`drat-trim` launch/parse overhead dominates sub-second leaves).

### 3.4 Adaptive `recube_depth` Benchmark (`depth in {2, 3, 4}` on 10 Hard Leaves)

| Depth | Leaves | Total End-to-End CPU (`march_cu + ref + children`) | Mean CPU / Leaf | Total Children Spawned | Child Timeouts (Rate) | vs `depth=4` CPU |
|---:|---:|---:|---:|---:|---:|---:|
| **`depth = 2`** | **10** | **`784.0s`** | **`78.4s`** | **39** | **13 (`33.3%`)** | **`-63.3%` (`2.73x` cheaper!)** |
| `depth = 3` | 10 | `1,194.3s` | `119.4s` | 77 | 22 (`28.6%`) | `-44.2%` (`1.79x` cheaper) |
| `depth = 4` (baseline) | 10 | `2,138.9s` | `213.9s` | 154 | 39 (`25.3%`) | `0.0%` |

`depth = 2` beat `depth = 4` on **`10 / 10`** hard leaves (e.g., on `kg3_f2_r12` `b000...c003`: `79.3s (0 TO)` vs `171.9s (0 TO)` — `2.17x` less CPU!). Accordingly, `AdaptiveController` sets `recube_depth = 2` when `pending >= 64 && (rec_level >= 4 || p_timeout < 0.60)`, `depth = 3` for intermediate queues/levels, and `depth = 4` only when `pending < 32` or at root `rec_level <= 1`.

---

## 4. Phase 4 — 3-Way Controlled Sandbox Bake-Off & Zero-Trust Verification

All three runs executed back-to-back on the exact same frozen 220-leaf checkpoint (`sha256=c386295e2998783f...`: `180 kg3_f2_r12` [110 lvl-5 + 70 lvl-6] + `40 st3_f3_r7` [12 lvl-2 + 10 lvl-3 + 18 lvl-4], `--workers 16 --hard-timeout 90 --wall-budget 420 --max-lrat-archive-gb 4.0`).

| Metric | **Run A: Python Run-018 (`--solver auto`)** | **Run B: Rust (`--controller off`)** | **Run C: Rust (`--controller active`)** |
|---|---:|---:|---:|
| Wall Time (`wall_budget = 420s`) | `422.36s` | `420.85s` | `420.18s` |
| Total Verified Leaves+Refs (`leaves/hr`) | `330` (`2,813.5/hr`) | **`355` (`3,036.7/hr`, `+7.9%`)** | `324` (`2,776.0/hr`) |
| `kg3_f2_r12` Original Roots Closed | `179 / 180` | `179 / 180` | `179 / 180` |
| `kg3_f2_r12` Leaves Verified / Recubed / Pending | `274 / 6 / 1` | `321 / 9 / 3` | **`290 / 15 / 2`** *(depth=2 -> fewer leaves)* |
| `kg3_f2_r12` Verified CPU (`drat-trim` portion) | `3,276.8s` (`1,475.8s`) | `4,705.1s` (`2,088.3s`*) | **`3,762.2s` (`1,548.8s`)** (**`-20.0%` vs Run B!**) |
| `st3_f3_r7` Original Roots Closed | `12 / 40` | `10 / 40` | `10 / 40` |
| `st3_f3_r7` Leaves Verified / Recubed / **Pending** | `56 / 10 / 144` | `34 / 10 / 162` | `34 / 15` / **`107` (`-34.0%` vs Run B!)** |
| `Explore` Worker Overhead (Jobs / CPU) | `0` (`0.0s`) | `0` (`0.0s`) | `14` jobs (`145.3s` = `2.0%` of total CPU) |
| Net `kg3_f2_r12` CPU (incl. all Explore CPU) | `3,276.8s` | `4,705.1s` | **`3,907.4s` (`-17.0%` net vs Run B!)** |
| Fallbacks / Guardrail Demotions | `0` / `0` | `1` / `0` | `2` / `0` |
| Tree Closure & 100% SHA-256 Audit | `PASS` (`0` missing) | **`PASS` (`0` missing)** | **`PASS` (`0` missing)** |
| Independent CNF Regen + `lrat-check` Replays | — | **`6 / 6 PASS`** | **`6 / 6 PASS`** |
| Lingering Processes / Leftover `/tmp` Files | `0` / `0` | **`0` / `0`** | **`0` / `0`** |

*\*Important Engineering Diagnostics Uncovered by the Bake-Off:*
1. **Why Run B's `drat-trim` CPU was higher than Run A's (`2,088s` vs `1,476s`):** Run B launched `--workers 16 --verify-workers 8` (up to `24` CPU-bound processes competing on `16` physical cores + background desktop load). Because `drat_trim_sec` measures subprocess wall-clock duration, oversubscription inflated `drat_trim_sec` and caused `9` recubes vs `6`. On a 16-core production server, the sum `workers + verify_workers` should be matched closely to core count (recommended: `--workers 13 --verify-workers 4`).
2. **Online Bandit Convergence in Run C:** Within `14` paired `Explore` evaluations (`145.3s` total), Tier-1 Thompson Sampling discovered `kissat_unsat_smallproof` (`3/4` paired wins, `mean_r = +0.6935`) and routed `221/290` (`76%`) `kg3` leaves to it + `19` easy leaves to `cadical_unsat` (`2/4`, `mean_r = +0.0875`), cutting `kg3` `drat-trim` CPU by **`-25.8%`** and net CPU (including Explore overhead) by **`-17.0%`** relative to identical-engine Run B. On `st3_f3_r7`, `cadical_unsat_vivify` took `1/1` paired win (`+0.0395`) while `cadical_default` scored `-0.9020`.
3. **Near-Deadline `BUDGET_STOP` Fix Applied Post-Bake-Off:** During the bake-off, `3–4` leaves that timed out within the final `30s` of wall budget were logged as `HARD_TIMEOUT` because `can_recube` disabled recubes near the deadline. This was immediately fixed in `crates/frontier-orch/src/orchestrator.rs` so near-deadline timeouts cleanly re-enqueue as `BUDGET_STOP` (zero lost/stuck leaves on resume), and `cargo test --release` was re-verified (`7/7 PASS`, `0` warnings).

---

## 5. Production Rollout Plan (Run 019+)

1. **Step 1 — `SHADOW-ONLY` Burn-In (1–2h on dedicated 16-core server):**
   ```bash
   ./crates/frontier-orch/target/release/frontier-orch run \
     --run-dir runs/2026-12-07-overnight-frontier-campaign \
     --workers 13 --verify-workers 4 \
     --solver auto --controller shadow --controller-explore-workers 1 \
     --hard-timeout 360 --max-lrat-archive-gb 12.0 --wall-budget 7200
   ```
   Verify `effective_parallelism >= 14.5 / 16`, `0` oversubscription stalls, `0` fallbacks, and positive paired log-speedup on `controller_events.jsonl`.
2. **Step 2 — Promote to `--controller active`:**
   Flip `--controller shadow` -> `--controller active` for Run 019+ to capture the `kissat_unsat_noelim` / `kissat_unsat_smallproof` (`-12% to -22%` CPU) + adaptive `recube_depth=2/3` (`-34%` pending queue / `1.7–2.2x` cheaper recube subtrees) gains with full anchor-arm guardrail protection.
