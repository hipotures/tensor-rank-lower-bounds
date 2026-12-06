# tensor-rank-lower-bounds

Computational and algebraic lower bounds on real tensor rank, starting with the real octonion multiplication tensor ($18 \le R_{\mathbb{R}}(T_{\mathbb{O}}) \le 24$) via the Clifford slice-peeling ladder:

$$R_{\mathbb{R}}(T_{\mathbb{O}}) \ge (8 - k) + R_{\mathbb{R}}(S_k).$$

## Repository Structure

```text
tensor-rank-lower-bounds/
├── LICENSE
├── README.md
├── AGENT_RULES.md               # Context, disk/inode, and operational hygiene rules
├── JULIA_PERFORMANCE_RULES.md   # Multi-process, zero-allocation, type-stability, and precision rules
├── tools/                       # Healthcheck, JSON/log inspection, and scratch cleanup scripts
├── env_lm/                      # Julia environment for Float64/Double64/Arblib LM sweeps & certification
├── env_sos/                     # Julia environment for JuMP/Clarabel/COSMO/SOS/SymbolicWedderburn
├── env_tssos/                   # Isolated Julia environment for TSSOS (avoids downgrading env_sos)
├── code/                        # Reusable solvers, Clifford tensor generators, and certification modules
└── runs/                        # Archived experimental runs, reports, and compact certified artifacts
    └── 2026-12-06-octonion-clifford-lb-prototype/
```

## Current Status

The initial Python prototype run is archived in [`runs/2026-12-06-octonion-clifford-lb-prototype/`](runs/2026-12-06-octonion-clifford-lb-prototype/report.md). Key findings:

- **100-digit certified upper bounds:** $R_{\mathbb{R}}(S_4) \le 15$ (residual `1.53e-100`) and $R_{\mathbb{R}}(S_5) \le 16$ (residual `3.25e-100`), capping the $k \in \{3,4,5\}$ Clifford peeling ladder at $(8-k) + R_{\mathbb{R}}(S_k) \le 19$.
- **Geometric dichotomy:**
  - $S_3$ at $r=13$ and $S_4$ at $r=14$ are degree-1 border-rank swamps ($\mathrm{res} \cdot \|\mathrm{factors}\|^3 = \mathrm{const}$), implying $\underline{R}_{\mathbb{R}}(S_3) \le 13$ and $\underline{R}_{\mathbb{R}}(S_4) \le 14$.
  - $S_5$ at $r=15$ exhibits a hard positive Euclidean distance floor (`res = 1.3858`, invariant across continuation to factor norm `77.1`), indicating $\underline{R}_{\mathbb{R}}(S_5) = R_{\mathbb{R}}(S_5) = 16$.
- **Clarification (see Erratum in archived report):** $S_4$ ($8\times 8\times 4$) and $S_3$ ($8\times 8\times 3$) are direct sums of Clifford *modules* sharing a single slice mode $W$, not 3-mode tensor direct sums ($8\times 8\times 8$ or $8\times 8\times 6$). Hence $R_{\mathbb{R}}(S_4) \le 15 < 8+8$ and $\underline{R}_{\mathbb{R}}(S_3) \le 13 < 7+7$ are strict compressions of shared-slice module sums, not counterexamples to Strassen's 3-mode tensor direct-sum conjecture.
