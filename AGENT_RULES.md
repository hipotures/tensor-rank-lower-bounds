# Agent Operational Rules & Context Hygiene

All agents and contributors operating in this repository MUST follow these rules strictly.

## 1. Language & Repository Discipline
- **English Only:** All created files, code, documentation, scripts, commit messages, and reports MUST be written strictly in English.
- **Non-Root Environment:** Never hack around missing OS-level packages or system libraries. Collect an exact `apt install ...` list and report it clearly to the human operator.
- **Julia Compute Discipline:** All Julia solvers, sweeps, and certification pipelines MUST obey [JULIA_PERFORMANCE_RULES.md](JULIA_PERFORMANCE_RULES.md).

## 2. Context & Token Optimization
- **No Raw Large-File Dumps:** NEVER `cat`, print, or read large JSON, JSONL, log, or factor files (`> 15 KB`) directly into stdout or agent context.
- **Use Inspection Utilities:** ALWAYS use small reusable CLI utilities in `tools/` (such as `tools/inspect_json.py`) to inspect schemas, query specific keys, slice logs, or patch targeted fields without loading entire files into context.
- **Compact Merged Outputs:** Store bulk numerical outputs in compact merged files (`.json`, `.jsonl`, `.npz`, `.jld2`). NEVER generate thousands of tiny per-seed files.

## 3. System, Disk & Inode Hygiene
- **Silent-When-Healthy Monitoring:** Run `tools/healthcheck.sh` before and after major compute runs. It prints a single line `HEALTH: OK` when healthy, and only emits diagnostics when a threshold is breached:
  - Disk usage on `/` or `$HOME` (`/home/user`) `> 80%`
  - Inode usage on `/` or `$HOME` (`/home/user`) `> 70%`
  - Available RAM `< 16 GB`
  - Zombie or orphaned `user`-owned `julia` / `python3` compute processes
- **No Ad-Hoc Manual Cleanup:** NEVER fix recurring operational issues (inode growth, log bloat, messy scratch directories) with one-off manual `rm` commands. Use or extend reusable scripts in `tools/` (e.g., `tools/cleanup_scratch.sh`) so fixes are permanent and repeatable.
- **Scratch Isolation:** Place all temporary logs, intermediate dumps, and worker scratch files under `work/` (git-ignored). Only curated reports, compact summary results, and reproducible code belong under `runs/`, `code/`, and `tools/`.

## 4. 16-Core Saturation & Scheduling Rules (Single-Threaded Solvers)
- **Single Flat Work Queue:** Never run small synchronous sub-batches (e.g., family-by-family or `F_2` then `F_3`) that leave cores idle at batch barriers. Put ALL independent single-threaded jobs (`cadical`, `kissat`, `lrat-check` across families, fields, and ranks) into ONE global pool of `16` workers.
- **LPT Ordering (Longest-Processing-Time First):** Sort the work queue from largest/hardest instances (highest `r`, largest tensor) to smallest. Launching hard jobs first prevents 1–2 stragglers from running alone at the end while 14 cores sit idle.
- **Mandatory Cube-and-Conquer for Few Hard Targets:** Whenever fewer than `8` independent UNSAT targets remain in the queue (and each takes > 30s), DO NOT run them raw on 1–2 cores — split them into `64–256` independent branches (verified `Aut(T)` orbit splitting or lookahead cubing) so all `16` cores stay saturated.
- **Accountability Metric in Every `report.md`:** Log `Effective Parallelism = sum(job_cpu_time) / wall_time` (target `>= 12 / 16` cores on any run lasting > 2 min). If it drops below `8 / 16`, diagnose and fix the scheduler before the next run.
