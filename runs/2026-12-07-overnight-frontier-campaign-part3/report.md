# Run 018 Report: Frontier SAT/LRAT Campaign Part 3 (`kg3_f2_r12` & `st3_f3_r7` Certified Closures + `kt4_d1_f2_r11` 10-Hour Push)

**Date:** 2026-12-07 (`15:04:49Z`) – 2026-12-08 (`08:12:02Z`)  
**Directory:** `runs/2026-12-07-overnight-frontier-campaign-part3/`  
**Shared Checkpoint Directory:** `runs/2026-12-07-overnight-frontier-campaign/`  
**Orchestrator:** `tools/overnight_frontier_orchestrator.py` (upgraded to `--solver auto` with `kissat-4.0.4-unsat` + `drat-trim -L` + `lrat-check` for $\mathbb{F}_2$ and `cadical-3.1.0-unsat` + native LRAT + `lrat-check` for $\mathbb{F}_3$)  
**Verifiers:** `tools/verify_overnight_closure.py` + `tools/verify_run018_closures.py` -> `runs/2026-12-07-overnight-frontier-campaign-part3/run018_verification.json`  
**Hardware:** AMD Ryzen 9 7950X3D 16-Core (`16` vCPUs, Zen 4), 125 GiB RAM, 63 GB `/tmp` tmpfs  
**Guardrails Respected:** `../machina-mundi/` and `work/zenodo_bundle/` untouched; zero recomputation of previously verified leaves (`ss3_f2_r10` 100% protected and untouched).

---

## 1. Executive Summary & Certified Mathematical Milestones

Run 018 combined a rigorous 16-core solver & pipeline engineering upgrade with `16.16` wall hours (`256.97` CPU-hours, **`15.90 / 16` effective parallelism = `99.4%` saturation**) of frontier SAT/LRAT computation, achieving **two major new 100% `UNSAT+LRAT` certified lower-bound closures** and advancing deeply into `kt4_d1_f2_r11`:

1. **`kg3_f2_r12` — CERTIFIED 100% `UNSAT+LRAT` at `2026-12-07T20:16:40Z`:**
   - **New Certified Bound:** **$R_{\mathbb{F}_2}(\mathrm{kg}_3) \ge 13$** (raised from `12` to `13`; core dims `(3, 9, 9)`, `|G_eff| = 28,224`, `5/5` base orbit branches covering `7/7` nonzero vectors of $\mathbb{F}_2^3$).
   - **Proof Tally:** **`22,352` verified leaves+refs** (`13,824` `CaDiCaL 3.1.0` + `8,528` `Kissat 4.0.4 --unsat` -> `drat-trim -L`), `1,401` cube-tree splits (`5` initial `L0` + `1,396` adaptive), `0` pending, `0` hard timeouts, `0` Kissat fallbacks, `26,349,477,981` conflicts (`26.35B`), `975,391.1s` (`270.94` CPU-h) cumulative across Runs 016–018.
2. **`st3_f3_r7` — CERTIFIED 100% `UNSAT+LRAT` at `2026-12-07T22:11:05Z`:**
   - **New Certified Bound:** **$R_{\mathbb{F}_3}(\mathrm{st}_3) \ge 10$** (raised from `9` to `10`, **closing the gap to match $\mathrm{UB}_{\mathbb{Q}} = 10$**; verified depth-2 peeling cost `2` + core `r'' = 7` UNSAT -> $2 + 8 = 10$; core dims `(4, 4, 6)`, `|G_eff| = 144`, `81/81` base orbit branches covering `40/40` projective lines of $\mathbb{P}^3(\mathbb{F}_3)$, prerequisite `r'' = 6` certified in Run 009).
   - **Proof Tally:** **`1,861` verified leaves+refs** (`289` imported from Runs 009–010 + `1,572` new = `29` Run-016 `CaDiCaL` + `1,543` Run-018 `CaDiCaL 3.1.0 --unsat`), `119` adaptive re-cubes, `0` pending, `0` hard timeouts, `2,803,012,939` conflicts (`2.80B`), `114,981.9s` (`31.94` CPU-h).
3. **`kt4_d1_f2_r11` — Deep 10-Hour Checkpoint Push (Target: $R_{\mathbb{F}_2}(\mathrm{kt}_4) \ge 13$):**
   - Depth-1 peeled core (`dims = (5, 5, 9)`, verified peeling cost `1`, `|G_eff| = 256`, `76` base orbit branches via `split_B = [0, 1, 2, 3]` covering `31/31` nonzero vectors of $\mathbb{F}_2^5$).
   - **Progress:** **`2,643` verified `Kissat 4.0.4 --unsat` leaves+refs**, `723` adaptive re-cubes, `3,216` pending + `1` budget-cutoff hard timeout (`08:11:50Z`, 12s before expiry), `13,734,647,785` conflicts (`13.73B`), `578,004.8s` (`160.56` CPU-h), `0` fallbacks. Cleared **100% of recursion levels `0–4`** and **`56.6%` of level `5`**.
4. **Zero SAT Witnesses:** `0` rank-drop witnesses discovered across all targets (`results/witnesses/` empty).
5. **Run-018 Aggregate Compute Totals:** `58,165.0s` (`16.16h`) wall, `925,077.6s` (`256.97` CPU-h), **`15.90 / 16` effective parallelism**, **`15,240` new verified UNSAT+LRAT leaves+refs**, **`22,777,702,028` (`22.78B`) conflicts**, **`0` Kissat-to-CaDiCaL fallbacks** across `11,171` Kissat-verified proofs.

### Campaign Status Table (Cumulative Through Run 018)

| Priority | Target | Field & Rank | Imported | Runs 16–17 | Run 018 New | Total Verified | Recubed | Pending (+TO) | Run-018 CPU | Cumul. CPU | Cumul. Conflicts | Status |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | `ss3_f2_r10` | $\mathbb{F}_2$, $r=10$ (`6x6x9`, cost 0) | 1,938 | 2,491 | 0 | **4,429** | 141 | **0** (0) | 0.00 h | 45.94 h* | 3,834,862,362 | **100% `UNSAT_LRAT`** ($R_{\mathbb{F}_2} \ge 11$, Run 016) |
| 2 | `kg3_f2_r12` | $\mathbb{F}_2$, $r=12$ (`3x9x9`, cost 0) | 0 | 11,298 | **11,054** | **22,352** | 1,396 | **0** (0) | **65.06 h** | **270.94 h** | **26,349,477,981** | **100% `UNSAT_LRAT`** (**$R_{\mathbb{F}_2}(\mathrm{kg}_3) \ge 13$**, Run 018) |
| 3 | `st3_f3_r7` | $\mathbb{F}_3$, $r''=7$ (`4x4x6`, cost 2) | 289 | 29 | **1,543** | **1,861** | 119 | **0** (0) | **31.35 h** | **31.94 h** | **2,803,012,939** | **100% `UNSAT_LRAT`** (**$R_{\mathbb{F}_3}(\mathrm{st}_3) \ge 10 = \mathrm{UB}_{\mathbb{Q}}$**, Run 018) |
| 4 | `kt4_d1_f2_r11` | $\mathbb{F}_2$, $r'=11$ (`5x5x9`, cost 1) | 0 | 0 | **2,643** | **2,643** | 723 | 3,216 (1) | **160.56 h** | **160.56 h** | **13,734,647,785** | **ACTIVE / CHECKPOINTED** (lvl 0–4 100% done; lvl 5 at 56.6%) |
| 5 | `wt3_f3_r7` | $\mathbb{F}_3$, $r''=7$ (`4x4x6`, cost 2) | — | 0 | 0 | 0 | 0 | — | 0.00 h | 0.00 h | 0 | **QUEUED** |

*\*`ss3_f2_r10` Run-016 CPU (`45.94 h`); cumulative with Runs 009–010 is `57.28 h`.*

---

## 2. Solver Engineering, Benchmarks & Orchestrator v2 Upgrades

Before switching backends, we paused Segment 1 cleanly via `SIGTERM` and ran controlled 16-core A/B benchmarks on live frontier leaves:

| Benchmark Workload (16 leaves) | Winner | Winner Total CPU | Baseline (`cadical` default) | End-to-End Speedup | Notes |
|---|---|---:|---:|---:|---|
| `kg3_f2_r12` ($\mathbb{F}_2$, medium `lvl=5`) | `kissat --unsat` + `drat-trim -L` + `lrat-check` | **`153.8s`** | `572.3s` | **`3.72×`** | `6.33×` faster solve + **`10.4×` smaller LRAT** |
| `kg3_f2_r12` ($\mathbb{F}_2$, 16 CaDiCaL-360s-TIMEOUT leaves) | `kissat --unsat` + `drat-trim -L` + `lrat-check` | **`552.8s`** (`16/16` solved) | `5,760s` (`0/16`, +256 spawns) | **`>10×`** | Eliminated the entire hard tail on `kg3` |
| `st3_f3_r7` ($\mathbb{F}_3$, 16 pending leaves) | `cadical --unsat` (native LRAT) | **`339.2s`** (`14/16`) | `362.9s` (`1.07×`); Kissat `456.2s` (`0.80×`) | **`1.35×` vs Kissat** | Native ASCII LRAT avoids `159.8s` `drat-trim` overhead on $\mathbb{F}_3$ |
| PGO + `-O3 -march=native -flto` (`kissat`/`drat-trim`) | Stock binaries | `152.8s` | PGO `155.2s` (`0.98×`) | — | Memory-latency bound in BCP; reverted to stock |
| External SBVA preprocessing (`work/bin/sbva`) | Direct `kissat --unsat` / `cadical --unsat` | `153.8s` (`kg3`) / `339.2s` (`st3`) | SBVA `223.0s` (`0.69×`) / `454.6s` (`0.80×`) | — | Kissat 4.0.4 already has built-in `--factor`/`--congruence`; not enabled |

### Orchestrator Upgrades Implemented in `tools/overnight_frontier_orchestrator.py`
1. **`--solver auto` field-aware routing:** $\mathbb{F}_2$ (`q == 2`) -> `kissat-4.0.4-unsat` (binary DRAT to `/tmp` -> `drat-trim -L` -> `lrat-check` -> `raw_lrat_sha256` -> `zstd -3`, with automatic `cadical-3.1.0-unsat-fallback` on any unexpected `drat-trim`/`lrat-check` error); $\mathbb{F}_3$ (`q == 3`) -> `cadical-3.1.0-unsat` (native ASCII LRAT -> `lrat-check` -> `zstd -3`).
2. **Resource & Concurrency Hygiene:** `fcntl.flock` concurrency semaphore (`--drat-trim-concurrency 12`), dedicated `--drat-trim-timeout 480`, immediate cleanup of temporary `.drat`/`.lrat` files on both success and failure, and `protected_targets = {"ss3_f2_r10"}` in `enforce_lrat_archive_budget()`.
3. **Orchestrator Throughput Fixes:** Per-branch base DIMACS CNF cache in `{tmp_dir}/base_cnf_cache/` (`0.24 ms` warm assembly, byte-identical verified), in-memory `archive_bytes_est` tracker (periodic 600s disk resync instead of per-leaf `os.walk()`), `proc.wait(timeout=0.25)` instant worker wake-up, compact `state.json`, `zstd -3`, `--recube-depth 3`, `kt4_d1_f2_r11` expanded orbit split (`split_B=[0, 1, 2, 3]`, `76` base branches), and automatic JSONL crash-recovery sync in `ensure_target_ready()`.

---

## 3. Run 018 Execution Timeline (All 5 Compute Segments)

| Segment | UTC Window | Solver Mode | Wall Time | CPU Time | Eff. Par. | Solved | Conflicts | Key Event / Outcome |
|---|---|---|---:|---:|---:|---:|---:|---|
| Seg 1 (`orchestrator.log`) | `15:04:49Z`–`17:13:41Z` | `cadical` default | `7,731.4s` (`2.15h`) | `122,224.0s` (`33.95h`) | `15.81/16` | `2,526` (`kg3`) | `3,303,108,231` | Clean `SIGTERM` pause for benchmarks |
| Seg 2 (`orchestrator_kissat.log`) | `17:40:19Z`–`18:02:45Z` | `kissat-unsat` v1 | `1,346.3s` (`0.37h`) | `20,961.3s` (`5.82h`) | `15.57/16` | `1,055` (`kg3`) | `557,600,438` | Clean `SIGTERM` pause for v2 upgrades |
| Seg 3a (`orchestrator_auto_v2.log`) | `18:25:41Z`–`19:58:42Z` | `auto` v2 | `5,581.0s` (`1.55h`) | `87,412.6s` (`24.28h`) | `15.66/16` | `7,458` (`kg3`) | `2,345,083,222` | `4,812/hr` on `kg3`; hit `st3` spillover `KeyError` (fixed + 23 JSONL records recovered, 0 loss) |
| Seg 3b (`orchestrator_auto_v2.log`) | `20:06:35Z`–`22:11:36Z` | `auto` v2 | `7,501.1s` (`2.08h`) | `119,159.2s` (`33.10h`) | `15.89/16` | `1,558` (`15 kg3` + `1,543 st3`) | `2,929,286,783` | **Closed `kg3_f2_r12` (`20:16:40Z`) & `st3_f3_r7` (`22:11:05Z`)**; clean `SIGTERM` for 10h reset |
| Seg 4 (`orchestrator_auto_v2.log`) | `22:11:57Z`–`08:12:02Z` | `auto` v2 | `36,005.2s` (`10.00h`) | `575,320.5s` (`159.81h`) | **`15.98/16`** | `2,643` (`kt4`) | `13,642,623,354` | Clean `BUDGET_EXPIRED` on `kt4_d1_f2_r11` (`0` fallbacks) |
| **Total Run 018** | **17.1h span** | **mixed -> `auto` v2** | **`58,165.0s` (`16.16h`)** | **`925,077.6s` (`256.97h`)** | **`15.90/16`** | **`15,240`** | **`22,777,702,028`** | **2 certified closures + `kt4` deep checkpoint** |

---

## 4. `kt4_d1_f2_r11` Checkpoint Scaling (`--recube-depth 3`, 8 sub-cubes/split)

Exact recursion-level distribution from `run018_verification.json` (`1,920` verified leaves + `723` verified refutations = `2,643` verified; `3,216` pending + `1` budget-cutoff hard timeout):

| Recube Level | Verified Leaves | Recubed Nodes | Pending Leaves | Hard Timeouts | Timeout Rate (Resolved) | Effective Branch Factor (`8 × rate`) |
|---:|---:|---:|---:|---:|---:|---:|
| `L0` (lvl 0) | 60 | 16 | 0 | 0 | 21.05% | `1.684×` |
| `R1` (lvl 1) | 94 | 34 | 0 | 0 | 26.56% | `2.125×` |
| `R2` (lvl 2) | 215 | 57 | 0 | 0 | 20.96% | `1.676×` |
| `R3` (lvl 3) | 374 | 82 | 0 | 0 | 17.98% | `1.439×` |
| `R4` (lvl 4) | 423 | 233 | 0 | 0 | 35.52% | `2.841×` |
| `R5` (lvl 5) | 754 | 301 | 808 | 1 | 28.53% | `2.282×` |
| `R6` (lvl 6) | 0 | 0 | 2,408 | 0 | — | — |
| **Total** | **1,920** (+723 refs = **2,643**) | **723** | **3,216** | **1** | | |

*Note:* The single `hard_timeout` leaf (`kt4_d1_f2_r11_b009_R1_c007_R2_c001_R3_c007_R4_c003_R5_c006`) hit 360s at `08:11:50Z` (12 seconds before the 10-hour budget expired, when `remaining_sec < 30` intentionally suppresses new re-cubes) and is safely preserved in `state.json["targets"]["kt4_d1_f2_r11"]["hard_timeout_specs"]` for immediate re-queuing on resume.

---

## 5. Independent Zero-Trust Verification Audit

1. **`tools/verify_overnight_closure.py` (`6/6 PASS` in `4.73s`):**
   - Confirmed `ss3_f2_r10` remains 100% untouched (`37/37` branches, `4,429` verified, `679/679` retained `.lrat.zst` files pass `zstd -t` + SHA-256, `10/10` independent `lrat-check` replays `VERIFIED`).
   - Confirmed `kg3_f2_r12` full closure (`5/5` base branches, `22,352` verified, `0` pending+timeout, `0` missing).
2. **`tools/verify_run018_closures.py` -> `runs/2026-12-07-overnight-frontier-campaign-part3/run018_verification.json` (`all_passed: true`, `47.49s`):**
   - **`ss3_f2_r10`:** Untouched (`UNSAT_LRAT`, `4,429` verified, `0` pending, `679/679` retained `.lrat.zst`).
   - **`kg3_f2_r12` 100% `UNSAT_LRAT` Closure:**
     - Rebuilt tensor & orbits from scratch (`dims = [3, 9, 9]`, `|G_eff| = 28,224`, `5/5` branches, `7/7` nonzero vectors, exact match with cached specs).
     - Walked all `5` roots across `1,401` splits (`5 L0 + 1,396 adaptive`) -> **`22,352 / 22,352` verified** (`13,824` `cadical` + `8,528` `kissat-4.0.4-unsat`, `0` fallbacks, `0` missing, `100%` valid 64-hex `raw_lrat_sha256`).
     - **`294 / 294`** retained `.lrat.zst` files (`3.7429 GB`) passed `zstd -t` + SHA-256.
     - **`10 / 10`** retained `.lrat.zst` replays (`5` leaves + `5` refutations) matched `raw_lrat_sha256` and passed `work/bin/lrat-check` against regenerated CNFs.
     - **`6 / 6`** fresh Run-018 `kissat-4.0.4-unsat` leaves (spanning `b000..b004`) independently re-solved from regenerated CNFs via `kissat --unsat` -> `drat-trim -L` -> `lrat-check` (`VERIFIED`).
   - **`st3_f3_r7` 100% `UNSAT_LRAT` Closure:**
     - Rebuilt tensor, verified depth-2 lossy chain (`cost = 2`), and orbits from scratch (`dims = [4, 4, 6]`, `|G_eff| = 144`, `81/81` branches, `40/40` projective $\mathbb{F}_3$ lines, exact match with cached specs; verified Run-009 `r'' = 6` UNSAT+LRAT prerequisite).
     - Walked all `574` Run-010 starting leaves across `119` Run-018 splits -> **`1,572 / 1,572` new verified** (`29` `cadical` + `1,543` `cadical-3.1.0-unsat`, `0` missing, `100%` valid 64-hex `raw_lrat_sha256`), plus verified all `81/81` base branches (`289` imported + `1,572` new = **`1,861`** total).
     - Independently re-solved and `lrat-check` verified **all `7 / 7` Phase-1 A-orbit branches (`b074..b080` = A-orbits `4..10`)** from scratch via `cadical --unsat --lrat` -> `lrat-check`.
     - **`136 / 136`** retained `.lrat.zst` files passed `zstd -t` + SHA-256; **`3 / 3`** retained `.lrat.zst` replays + **`6 / 6`** fresh Run-018 `cadical --unsat --lrat` replays `VERIFIED`.
   - **`kt4_d1_f2_r11` Checkpoint Audit:**
     - Rebuilt tensor, verified depth-1 lossy chain (`cost = 1`, `dims = [5, 5, 9]`), and orbits from scratch (`|G_eff| = 256`, `76/76` branches, `31/31` nonzero vectors, exact match with cached specs).
     - Walked all `76` base roots across `723` splits -> **`2,643` verified** (`100%` `kissat-4.0.4-unsat`, valid 64-hex `raw_lrat_sha256`) + **`3,216` pending** + **`1` hard timeout** (`0` missing nodes/refs, `100%` exact `cube_lits` match).
     - **`723 / 723`** retained `.lrat.zst` files passed `zstd -t` + SHA-256; **`4 / 4`** retained `.lrat.zst` replays + **`4 / 4`** fresh `kissat --unsat` -> `drat-trim -L` -> `lrat-check` replays `VERIFIED`.

---

## 6. Disk Hygiene & Post-Run Healthcheck

- `runs/2026-12-07-overnight-frontier-campaign/`: `18 MB` (shared state, JSONL proof logs, recube trees, verification receipts).
- `runs/2026-12-07-overnight-frontier-campaign-part3/`: `~430 KB` (Run 018 logs, `run018_verification.json`, this report).
- `work/overnight_frontier_lrat/` (git-ignored): `15.29 GB` retained verified `.lrat.zst` archives (`11.53 GB` protected `ss3_f2_r10` + `3.74 GB` `kg3_f2_r12` + `20 MB` `kt4_d1_f2_r11` + `1.1 MB` `st3_f3_r7`), strictly under `--max-lrat-archive-gb 16.0` throughout the entire campaign.
- `/tmp/run016_cadical_scratch/`: `0` bytes (`63 GB` free on `/tmp`).
- Free disk on `/home/user`: **`35.0 GB`** (`65%` used).
- Lingering solver processes: `0`.
- `tools/healthcheck.sh`: **`HEALTH: OK`**.
