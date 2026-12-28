import StructuredMM.LowerBounds.Algebra
import StructuredMM.LowerBounds.Reductions
import StructuredMM.LowerBounds.CNFSoundness
import StructuredMM.LowerBounds.ContractionSoundness
import StructuredMM.LowerBounds.StructuredTensors
import StructuredMM.LowerBounds.Certificates
import StructuredMM.LowerBounds.TriangularCores
import StructuredMM.LowerBounds.F3Rank13

/-!
# Structured Matrix Multiplication Tensor-Rank Lower Bounds (`StructuredMM.LowerBounds`)

Zero-Mathlib Lean 4.36.0 formalization of:
- `Algebra`: rings, fields (`Int`, `F2`, `F3`, `Q`), tensor rank, homomorphism monotonicity (`rank_ge_of_hom`), and scaled rational lifting (`hasRank_Q_of_scaled_int`).
- `Reductions`: bilinear restrictions, mode permutations, 1-level & 2-level automorphism orbit reductions, minimality soundness (`assume_minimal_sound`), Winograd zero-garbage corner peeling (`corner_peeling_lower_bound`), mode flattenings, and Koszul `K₁` (`d = 3`) lower bounds.
- `CNFSoundness`: Cube-and-Conquer soundness (`cube_split_sound`), Tseitin AND / balanced XOR-tree / Sinz-Knuth lex-leader soundness, and full `F2` SAT encoding + sequential orbit-partition soundness (`f2_encoding_sound_base`, `f2_encoding_sound_minimal`, `f2_orbit_partition_sound`).
- `StructuredTensors`: Machina Mundi `Kind`/`pk`/`ent`/`T`/`TP` tensor definitions and fast kernel-checked reflection bridges.
- `Certificates`: concrete kernel-verified lower bounds, peeling chains, and witnesses (including the Category A char-2 drop `kk3_char2_drop` and exact `F3` closure `uk3_f3_exact_rank_10`).
-/
