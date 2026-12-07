# Run 016 Report: 8-Hour Autonomous Frontier SAT/LRAT Campaign (`ss3`, `kg3`, `st3''`, `kt4` Depth-1)

**Date:** 2026-12-06 – 2026-12-07 UTC  
**Directory:** `runs/2026-12-07-overnight-frontier-campaign/`  
**Orchestrator:** `tools/overnight_frontier_orchestrator.py` (pure Python 3 stdlib over `code/sat_tensor_rank.py`, `code/peeling.py`, `code/structured_tensors.py`)  
**Verifier:** `tools/verify_overnight_closure.py`  
**Hardware:** 16-core Linux VM, 125 GB RAM (`CaDiCaL 3.1.0` with `--modelalllits=true`, `work/bin/lrat-check`, `work/bin/march_cu`, `zstd -9`; `lrat-trim` not installed — fell back cleanly to `lrat-check` + `zstd -9`)  
**Frozen Guardrails Respected:** `../machina-mundi/` and `work/zenodo_bundle/` untouched.

---

## 1. Headline Result: New Certified Lower Bounds (`ss3`, `sw3`, `ww3`)

**`ss3_f2_r10` reached 100% CERTIFIED `UNSAT_LRAT`!**

- Resuming from the Run 010 checkpoint (`1,938` already-verified leaves+refs, `235` remaining leaves across `b001..b036`), Run 016 adaptively re-cubed `141` straggler leaves via `march_cu` (with every cube-exhaustiveness refutation immediately solved and `lrat-check`-verified inline) and certified all **`2,491` new leaves+refs** (`4,429` total verified leaves+refs across all `37/37` base orbit branches, `0` pending, `0` hard timeouts).
- Because $\mathrm{ss}_3 \equiv \mathrm{sw}_3 \equiv \mathrm{ww}_3 \pmod 2$ (independently verified identically entry-by-entry on the $6\times 6\times 9$ tensors, `27` nonzeros mod 2), refuting rank `10` over $\mathbb{F}_2$ simultaneously raises **both $R_{\mathbb{F}_2}$ and $R_{\mathbb{Z}}$ from `10` to `11`** for all three families:
  $$R_{\mathbb{Z}}(\mathrm{ss}_3) \ge R_{\mathbb{F}_2}(\mathrm{ss}_3) \ge 11, \qquad R_{\mathbb{Z}}(\mathrm{sw}_3) \ge R_{\mathbb{F}_2}(\mathrm{sw}_3) \ge 11, \qquad R_{\mathbb{Z}}(\mathrm{ww}_3) \ge R_{\mathbb{F}_2}(\mathrm{ww}_3) \ge 11.$$
- **Total compute to close `ss3_f2_r10`:**
  - Run 016: `165,378.6s` (`45.94 CPU-hours`), `3,834,862,362` conflicts (`~2.90 hours` wall clock on 16 cores).
  - Cumulative (Runs 009–010 + Run 016): `206,206.6s` (`57.28 CPU-hours`), `4,429` verified leaves+refs.

---

## 2. Campaign Summary & 16-Core Saturation Telemetry

Total campaign ran for **`28,797.1s` (`8.00 wall hours`)** across 3 seamless resumed segments (2-min smoke test `120.6s`, initial run `2,470.8s` until disk-floor intervention, and main resumed run `26,205.8s` to exact budget expiry):

- **Total Wall Time:** `28,797.1s` (`8.00 hours`)
- **Total CPU Time:** `452,899.1s` (`125.81 CPU-hours`)
- **Effective Parallelism:** **`15.73 / 16` cores (`98.3%` CPU utilization)** (`15.83 / 16` during the 7.28-hour main segment; target `>= 12 / 16` exceeded)
- **Total Conflicts Verified:** **`11,662,729,963` (`11.66 billion`)**
- **New UNSAT+LRAT Leaves+Refs Verified in Run 016:** **`5,967`** (`2,491` on `ss3_f2_r10`, `3,447` on `kg3_f2_r12`, `29` on `st3_f3_r7`)
- **SAT Witnesses Discovered:** `0` (`results/witnesses/` empty)

| Priority | Target | Field & Rank | Imported Verified | New Run-016 Verified | Recubed | Pending (+TO) | Run-016 CPU | Run-016 Conflicts | Final Status |
|---:|---|---|---:|---:|---:|---:|---:|---:|---|
| 1 | `ss3_f2_r10` | $\mathbb{F}_2$, $r=10$ (`6x6x9`, cost 0) | 1,938 | **2,491** | 141 | **0** (0) | **45.94 h** | **3,834,862,362** | **100% UNSAT_LRAT ($R_{\mathbb{F}_2}, R_{\mathbb{Z}} \ge 11$ for `ss3,sw3,ww3`)** |
| 2 | `kg3_f2_r12` | $\mathbb{F}_2$, $r=12$ (`3x9x9`, cost 0) | 0 | **3,447** | 549 | 5,416 (1) | **79.28 h** | **7,787,045,412** | **ACTIVE / CHECKPOINTED** (5/5 base orbits tree-complete; no rank-12 char-2 drop found) |
| 3 | `st3_f3_r7` | $\mathbb{F}_3$, $r''=7$ (`4x4x6`, cost 2) | 289 | **29** | 6 | 639 (0) | **0.59 h** | **40,822,189** | **ACTIVE / CHECKPOINTED** (backfilled during `ss3 -> kg3` tail transition) |
| 4 | `kt4_d1_f2_r11` | $\mathbb{F}_2$, $r'=11$ (`5x5x9`, cost 1) | 0 | 0 | 0 | — | 0.00 h | 0 | **QUEUED** (not reached within 8h wall budget) |
| 5 (overflow) | `wt3_f3_r7` | $\mathbb{F}_3$, $r''=7$ (`4x4x6`, cost 2) | — | 0 | 0 | — | 0.00 h | 0 | **QUEUED** (overflow) |
| **Total** | | | **2,227** | **5,967** | **696** | — | **125.81 h** | **11,662,729,963** | **Wall = `8.00h` \| Eff. Parallelism = `15.73 / 16`** |

### Observations on Frontier Scaling (`kg3_f2_r12`)
- Under the full verified automorphism group $\mathrm{GL}_3(\mathbb{F}_2) \times \mathrm{GL}_3(\mathbb{F}_2)$ (`|G| = 28,224`, transitive on all 7 nonzero vectors of $\mathbb{F}_2^3$, yielding `5` 2-level B-orbit branches `b000..b004`), `kg3_f2_r12` consumed `79.28 CPU-hours` (`7.79B` conflicts), verifying `3,447` UNSAT+LRAT leaves+refs with `549` adaptive splits down to recursion depth 5.
- Pending leaf count stabilized near `~5,400` in the final hour (`5,204 -> 5,251 -> 5,359 -> 5,416`) as depth-4/5 leaves began closing at `~700–1,300` leaves/hr. All state is preserved tree-completely (`0` missing nodes across all 5 branches) in `state.json` + `recube_trees_kg3_f2_r12.jsonl` for zero-recomputation continuation.

---

## 3. Independent End-to-End Verification (`tools/verify_overnight_closure.py`)

Machine-readable verification receipt: `runs/2026-12-07-overnight-frontier-campaign/ss3_f2_r10_verification.json` (`all_passed: true`, runtime `4.54s`):

1. **Mod-2 Tensor Equality (`PASS`):** Verified `ss3 == sw3 == ww3` identically over $\mathbb{F}_2$ (`dims = [6, 6, 9]`, `27` nonzeros).
2. **100% Orbit Coverage (`PASS`):** Reconstructed verified `Aut(ss3)` over $\mathbb{F}_2$ (`|G_eff| = 336`, `mode_swap_active = true`, 4 A-orbits of sizes `[28, 21, 7, 7]`, sum `63 / 63` nonzero vectors of $\mathbb{F}_2^6$, `37` base branches).
3. **100% Cube-Tree Completeness (`PASS`):**
   - Verified all `37/37` base orbit branches closed across Runs 009, 010, and 016 (`4,429` unique normalized verified leaves+refs).
   - Walked all `235` Run-016 starting leaves through all `141` `march_cu` splits in `recube_trees_ss3_f2_r10.jsonl`: **`2,491 / 2,491` leaves+refs verified**, `0` missing nodes, `0` missing refutations, `100%` have `lrat_verified = true` and 64-hex `raw_lrat_sha256`.
4. **`.lrat.zst` Integrity & Disk Footprint (`PASS`):**
   - All **`679 / 679` retained `.lrat.zst` files** (`11.53 GB` on disk in `work/overnight_frontier_lrat/ss3_f2_r10/`, including all Run-016 cube-exhaustiveness refutations) passed `zstd -t` and exact SHA-256 verification against `verified_ss3_f2_r10.jsonl`.
   - **Disk Hygiene & Rolling Archive Cap:** At `t = 40 min`, `624` compressed `ss3_f2_r10` proofs consumed `31.7 GB`, triggering the `20 GB` `DISK_LOW` guardrail cleanly (no crash, zero data loss). Because 128 CPU-hours of raw compressed ASCII LRAT (`~38 B/conflict`) exceeds the VM's `31 GB` free headroom above the `20 GB` floor by >10×, we added a permanent `--max-lrat-archive-gb 12.0` rolling archive cap to `tools/overnight_frontier_orchestrator.py`: every single UNSAT leaf still undergoes mandatory independent `work/bin/lrat-check` verification and `raw_lrat_sha256` logging, while the `120` largest already-verified non-refutation `.lrat.zst` files (`31.04 GB`) were pruned (logged in `pruned_lrat_archives.jsonl`) and over-cap non-refutation leaves (`1,692`) were verified inline without retaining bulky `.lrat.zst` blobs. All `4,429` leaves+refs remain 100% deterministically replayable from the saved cube trees.
5. **Independent CNF Regeneration + `lrat-check` Spot Replay (`PASS`):** Independently regenerated DIMACS CNFs from scratch for `10 / 10` retained `.lrat.zst` samples (`5` cube-exhaustiveness refutations + `5` leaves), decompressed each `.lrat.zst`, confirmed exact `raw_lrat_sha256` match, and re-verified `VERIFIED` via `work/bin/lrat-check`.
6. **Partial Checkpoint Integrity (`PASS`):** Verified `kg3_f2_r12` checkpoint tree completeness across all `5 / 5` base branches (`3,447` verified + `5,417` pending/timeout, `0` missing nodes).

---

## 4. Disk Footprint & Post-Run Healthcheck

- `runs/2026-12-07-overnight-frontier-campaign/`: `8.0 MB` (lightweight metadata, JSONL logs, checkpoints, verification receipt, and this report).
- `work/overnight_frontier_lrat/` (git-ignored): `11.53 GB` retained verified `.lrat.zst` archives (`0` raw `.cnf` or `.lrat` files remaining).
- `/tmp/run016_cadical_scratch/`: `0` files (clean).
- Free disk on `/home/user`: `38.8 GB` (`61%` used).
- `tools/healthcheck.sh`: **`HEALTH: OK`**.
