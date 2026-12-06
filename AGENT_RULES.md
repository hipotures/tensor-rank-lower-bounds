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
