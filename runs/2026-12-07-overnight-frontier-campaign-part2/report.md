# Run 017 Report: 8-Hour Resumed Frontier SAT/LRAT Campaign (`kg3_f2_r12` Deep Push)

**Date:** 2026-12-07 (`06:33:07Z` – `14:33:08Z`)  
**Directory:** `runs/2026-12-07-overnight-frontier-campaign-part2/`  
**Shared Checkpoint Directory:** `runs/2026-12-07-overnight-frontier-campaign/`  
**Orchestrator:** `tools/overnight_frontier_orchestrator.py` (`--workers 16 --wall-budget 28800 --max-lrat-archive-gb 12.0 --hard-timeout 360`)  
**Verifiers:** `tools/verify_overnight_closure.py` + `runs/2026-12-07-overnight-frontier-campaign-part2/run017_verification.json`  
**Hardware:** 16-core Linux VM, 125 GB RAM (`CaDiCaL 3.1.0` with `--modelalllits=true --lrat --binary=false`, `work/bin/lrat-check`, `work/bin/march_cu`, `zstd -9`)  
**Frozen Guardrails Respected:** `../machina-mundi/` and `work/zenodo_bundle/` untouched during Run 017 compute; zero recomputation of previously verified leaves.

---

## 1. Executive Summary & 16-Core Saturation Telemetry

Run 017 resumed directly from the verified Run 016 checkpoint (after re-queuing the `1` Run-016 budget-cutoff timeout leaf on `kg3_f2_r12` into `pending_specs`) and ran unattended for a single unbroken **`28,800.8s` (`8.00 wall hours`)** window to exact budget expiry (`state = BUDGET_EXPIRED`, `exit code = 0`):

- **Total Wall Time:** `28,800.8s` (`8.00 hours`)
- **Total CPU Time:** `455,794.3s` (`126.61 CPU-hours`)
- **Effective Parallelism:** **`15.83 / 16` cores (`98.9%` CPU utilization)** (`sum(job_cpu_time) / wall_time = 455,794.3 / 28,800.8`)
- **Run-017 Conflicts Verified:** **`12,281,569,076` (`12.28 billion`)**
- **New UNSAT+LRAT Leaves+Refs Verified in Run 017:** **`7,851`** (`981.3 leaves/hr`, all on `kg3_f2_r12`, 100% independently `lrat-check`-verified inline with 64-hex `raw_lrat_sha256` logged)
- **Adaptive Re-Cubes in Run 017:** **`693`** (`549 -> 1,242`, every cube-exhaustiveness refutation immediately solved and `lrat-check`-verified)
- **Hard Timeouts:** **`0`** across all targets
- **SAT Witnesses Discovered:** **`0`** (`results/witnesses/` empty; no rank-12 char-2 drop found for `kg3`)
- **Newly Closed Targets in Run 017:** `0` (`kg3_f2_r12` completed 100% of recursion level 4 and 41.0% of level 5, reaching criticality at `1.008x` branching factor; `ss3_f2_r10` remains 100% closed `UNSAT_LRAT` from Run 016).

| Priority | Target | Field & Rank | Imported Verified | Run-016 Verified | Run-017 Verified | Total Verified | Total Recubed | Pending (+TO) | Run-017 CPU | Cumul. CPU | Cumul. Conflicts | Status |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | `ss3_f2_r10` | $\mathbb{F}_2$, $r=10$ (`6x6x9`, cost 0) | 1,938 | 2,491 | 0 | **4,429** | 141 | **0** (0) | 0.00 h | 45.94 h* | 3,834,862,362 | **100% UNSAT_LRAT** (closed in Run 016) |
| 2 | `kg3_f2_r12` | $\mathbb{F}_2$, $r=12$ (`3x9x9`, cost 0) | 0 | 3,447 | **7,851** | **11,298** | 1,242 | 8,654 (0) | **126.61 h** | **205.88 h** | **20,068,614,488** | **ACTIVE / CHECKPOINTED** (lvl 0–4 100% done; lvl 5 at 41.0%) |
| 3 | `st3_f3_r7` | $\mathbb{F}_3$, $r''=7$ (`4x4x6`, cost 2) | 289 | 29 | 0 | **318** | 6 | 639 (0) | 0.00 h | 0.59 h | 40,822,189 | **ACTIVE / CHECKPOINTED** (queued behind `kg3_f2_r12`) |
| 4 | `kt4_d1_f2_r11` | $\mathbb{F}_2$, $r'=11$ (`5x5x9`, cost 1) | 0 | 0 | 0 | 0 | 0 | — | 0.00 h | 0.00 h | 0 | **QUEUED** |
| 5 (overflow) | `wt3_f3_r7` | $\mathbb{F}_3$, $r''=7$ (`4x4x6`, cost 2) | — | 0 | 0 | 0 | 0 | — | 0.00 h | 0.00 h | 0 | **QUEUED** |

*\*`ss3_f2_r10` Run-016 CPU (`45.94 h`); cumulative with Runs 009–010 is `57.28 h`.*

---

## 2. `kg3_f2_r12` Frontier Scaling & Closure Outlook

Run 017 cleared **100% of recursion level 4** across all 5 base orbit branches (`b000..b004`) and processed **`3,538 / 8,624` (`41.0%`)** of recursion level 5 (covering all of `b000`, all of `b001`, and part of `b002`). Exact level-by-level statistics from `run017_verification.json`:

| Recube Level | Verified Leaves | Recubed Nodes | Verified Refs | Pending Leaves | Timeout Rate | Effective Branch Factor (`16 × rate`) |
|---:|---:|---:|---:|---:|---:|---:|
| `L0` (lvl 0) | 70 | 10 | 10 | 0 | 12.50% | `2.000×` |
| `R1` (lvl 1) | 127 | 33 | 33 | 0 | 20.62% | `3.300×` |
| `R2` (lvl 2) | 424 | 104 | 104 | 0 | 19.70% | `3.152×` |
| `R3` (lvl 3) | 1,331 | 333 | 333 | 0 | 20.01% | `3.202×` |
| `R4` (lvl 4) | 4,784 | 539 | 539 | 0 | 10.13% | `1.620×` |
| `R5` (lvl 5) | 3,315 | 223 | 223 | 5,086 | **6.30%** | **`1.008×`** |
| `R6` (lvl 6) | 0 | 0 | 0 | 3,568 | — | — |
| **Total** | **10,051** | **1,242** (+5 initial L0) | **1,247** | **8,654** | | (`10,051 + 1,247 = 11,298` verified) |

- **Pending leaves by base branch:** `b000: 1,152`, `b001: 800`, `b002: 1,998`, `b003: 2,160`, `b004: 2,544` (sum `8,654`).
- **Closure outlook:**
  - **`kg3_f2_r12`:** The effective branching factor fell steeply from `3.20×` (`lvl 3`) to `1.62×` (`lvl 4`) and reached criticality (`1.008×`) at `lvl 5` (with `b000/b001` already below `0.8×`). Extrapolating the remaining `5,086` `lvl 5` leaves (`~5,100` spawned `lvl 6` leaves + `3,568` queued = `~8,700` `lvl 6` leaves, which should be decisively subcritical) yields roughly **`~15k–20k` leaves remaining** (`~14–20h` wall clock on 16 cores).
  - **`st3_f3_r7`:** Remains queued with only `639` pending leaves (`318` verified, `6` recubes, `0.59` CPU-h spent so far) — the fastest candidate for an immediate closure raising $R_{\mathbb{F}_3}(\mathrm{st}_3)$ from `9` to `10` if prioritized ahead of `kg3_f2_r12` in a subsequent run.

---

## 3. Independent Verification Audit

1. **`tools/verify_overnight_closure.py` (`6/6 PASS` in `4.42s`):**
   - Confirmed `ss3_f2_r10` remains 100% intact (`37/37` base branches, `4,429` verified leaves+refs, `679/679` retained `.lrat.zst` files pass `zstd -t` + SHA-256, `10/10` independent CNF regen + `lrat-check` replays `VERIFIED`).
   - Confirmed `kg3_f2_r12` partial checkpoint tree completeness across all `5/5` base branches: `11,298` verified + `8,654` pending (`0` hard timeouts, `0` missing nodes/refs).
2. **Run-017 Independent Verification Receipt (`runs/2026-12-07-overnight-frontier-campaign-part2/run017_verification.json`, `all_passed: true`, `9.38s`):**
   - Verified `kg3_f2_r12` orbit coverage (`dims = [3, 9, 9]`, `5` base branches, `sum(a_orbit_sizes) = 7/7`).
   - Audited all **`11,298 / 11,298`** records in `verified_kg3_f2_r12.jsonl` (`3,447` Run 016 + `7,851` Run 017): `0` duplicates, `100%` `lrat_verified = true`, `100%` valid 64-hex `raw_lrat_sha256`, exact set equality with `state.json["verified_tags"]`.
   - Reconstructed the full cube tree across all `1,247` edges (`5` initial `L0` splits + `1,242` adaptive re-cubes) and cross-checked exact `branch_id` and `cube_lits` equality on all **`8,654 / 8,654`** `pending_specs` (`0` mismatches, `0` missing nodes/refs).
   - Independently regenerated DIMACS CNFs from scratch for **`10 / 10` Run-017 samples** (`5` leaves + `5` cube-exhaustiveness refutations across `b000..b004`, `lvl 4–5`), re-solved with `work/bin/cadical --modelalllits=true --lrat --binary=false`, and re-verified `VERIFIED` via `work/bin/lrat-check` (`10/10 PASS`).
   - Verified `st3_f3_r7` checkpoint remains intact (`318` verified, `639` pending, `0` hard timeouts).

---

## 4. Disk Hygiene & Post-Run Healthcheck

- `runs/2026-12-07-overnight-frontier-campaign/`: `16 MB` (state, JSONL logs, verification JSON, Run 016 report).
- `runs/2026-12-07-overnight-frontier-campaign-part2/`: `236 KB` (Run 017 orchestrator log, `run017_verification.json`, this report).
- `work/overnight_frontier_lrat/` (git-ignored): `11.53 GB` retained verified `.lrat.zst` archives (strictly under `--max-lrat-archive-gb 12.0` throughout the entire 8-hour run; `0` raw `.cnf`/`.lrat` files remaining).
- `/tmp/run016_cadical_scratch/`: `0` files (completely clean; `63 GB` free on `/tmp`).
- Free disk on `/home/user`: **`38.8 GB`** (`61%` used, flat for all 8 hours).
- Lingering solver processes: `0`.
- `tools/healthcheck.sh`: **`HEALTH: OK`**.
