# Julia Multi-Core Performance & Precision Rules

All computational Julia code in `code/` and `runs/` MUST adhere to these rules on the 16-core / 128 GB Linux host.

## 1. Process-Level Parallelism for Independent Sweeps
- Prefer **multi-process parallelism** over multi-threading for independent Levenberg–Marquardt (LM) or homotopy sweeps.
- Launch **14–16 independent OS worker processes** with disjoint seed ranges inside persistent Julia sessions to eliminate Stop-The-World GC pauses and repeated TTFX compilation overhead.

## 2. Mandatory BLAS & Thread Pinning
- Every multi-process worker MUST set:
  ```bash
  export OPENBLAS_NUM_THREADS=1
  export OMP_NUM_THREADS=1
  export JULIA_NUM_THREADS=1
  ```
  and call `LinearAlgebra.BLAS.set_num_threads(1)` at startup.
- **Exception (`env_sos`):** For single large SDP solves (Clarabel / COSMO), 8–16 BLAS/solver threads are permitted after profiling confirms speedup without contention.

## 3. Hard Zero-Allocation Gate
- Every hot inner-loop step (e.g., `lm_step!`) MUST pass `@allocated == 0` after warmup.
- Pre-allocate all buffers inside a concretely typed `LMWorkspace{T}` struct and use in-place LinearAlgebra operations (`mul!`, `cholesky!`, `ldiv!`, `@views`).

## 4. Hard Type-Stability Gate
- Hot functions MUST pass `JET.@report_opt` with **zero dynamic dispatches** and zero runtime type instability.
- All structs MUST have concrete or explicitly parameterized field types.
- No non-`const` global variables anywhere in hot paths.

## 5. Precision Tiering
- **Tier 1 (`Float64`):** Mass random-start sweeps and homotopy continuation.
- **Tier 2 (`Double64` via `DoubleFloats.jl`):** High-precision polishing of top candidate solutions and swamp-continuation diagnostics.
- **Tier 3 (`Arblib.Arb` at 256–512 bits / `BigFloat`):** Rigorous final certification of exact decompositions or bounds. NEVER allocate `Arb` or `BigFloat` objects inside mass sweeps.

## 6. Worker Output & Merging Discipline
- Each worker writes to at most one per-worker output file (e.g., `<= 16` files total in `work/`).
- Merge per-worker outputs into a single compact summary JSON / archive upon sweep completion, then archive or prune the per-worker scratch files via `tools/cleanup_scratch.sh`.
