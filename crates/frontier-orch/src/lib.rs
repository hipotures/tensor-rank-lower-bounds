//! Pure-Rust core library for `frontier-orch` binaries (`soundness-fuzz`, `virt-bench`, etc.).
//!
//! Exposes tensor algebra, base CNF encoders (`F_2`/`F_3`), Sylvester contraction encoders,
//! root-level stabilizer `H` (`stab-h-v2`), and shared types with zero Python dependencies.

pub mod contraction;
pub mod encoder;
pub mod stabilizer;
pub mod tensor;
pub mod types;
