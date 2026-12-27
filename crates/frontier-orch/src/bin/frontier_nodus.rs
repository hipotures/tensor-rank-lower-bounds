//! Companion single-leaf Nodus SAT/LRAT wrapper binary for `frontier-orch`.
//!
//! Runs `nodus` in-process as a subprocess of `frontier-orch` so the orchestrator
//! retains hard-kill process-group timeout and proof-size enforcement while emitting
//! native ASCII LRAT proofs directly (bypassing `drat-trim`).
//!
//! Standard SAT competition exit codes: 10 = SAT, 20 = UNSAT, 0 = INTERRUPTED.

use nodus::dimacs::{parse_dimacs_file, verify_model};
use nodus::{Lit, LratWriter, SolveBudget, SolveStatus, Solver, SolverConfig};
use std::env;
use std::fs::File;
use std::path::PathBuf;
use std::process;
use std::time::Instant;

fn usage() {
    eprintln!(
        "Usage: frontier-nodus <file.cnf> [--lrat <path>] [--xor | --no-xor] \
         [--unsat] [--sym-break] [--seed <u64>] [--time-limit <sec> | -t <sec>] [--print-model]"
    );
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 2 {
        usage();
        process::exit(1);
    }

    let mut cnf_path: Option<PathBuf> = None;
    let mut lrat_path: Option<PathBuf> = None;
    let mut enable_xor = true;
    let mut unsat_mode = false;
    let mut enable_sym_break = false;
    let mut seed: Option<u64> = None;
    let mut timeout_ms: Option<u64> = None;
    let mut print_model = false;

    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--lrat" => {
                i += 1;
                if i < args.len() {
                    lrat_path = Some(PathBuf::from(&args[i]));
                } else {
                    eprintln!("Missing path after --lrat");
                    process::exit(1);
                }
            }
            "--xor" => enable_xor = true,
            "--no-xor" => enable_xor = false,
            "--unsat" => unsat_mode = true,
            "--sym-break" => enable_sym_break = true,
            "--seed" => {
                i += 1;
                if i < args.len() {
                    seed = args[i].parse::<u64>().ok();
                } else {
                    eprintln!("Missing value after --seed");
                    process::exit(1);
                }
            }
            "--time-limit" | "-t" => {
                i += 1;
                if i < args.len() {
                    if let Ok(sec) = args[i].parse::<f64>() {
                        timeout_ms = Some((sec.max(0.0) * 1000.0).round() as u64);
                    }
                } else {
                    eprintln!("Missing value after --time-limit");
                    process::exit(1);
                }
            }
            "--print-model" => print_model = true,
            "-h" | "--help" => {
                usage();
                process::exit(0);
            }
            other if !other.starts_with('-') && cnf_path.is_none() => {
                cnf_path = Some(PathBuf::from(other));
            }
            other => {
                eprintln!("Unknown argument: {other}");
                process::exit(1);
            }
        }
        i += 1;
    }

    let Some(cnf_path) = cnf_path else {
        usage();
        process::exit(1);
    };

    let inst = match parse_dimacs_file(&cnf_path) {
        Ok(inst) => inst,
        Err(e) => {
            eprintln!("Failed to parse DIMACS {}: {e}", cnf_path.display());
            process::exit(1);
        }
    };

    // Symmetry breaking is strictly disabled during certified LRAT proof emission.
    let (sym_n_vars, sym_clauses) = if enable_sym_break && lrat_path.is_none() {
        let sym = nodus::sat_sym::break_symmetries(inst.n_vars, &inst.clauses);
        (sym.n_vars, sym.clauses)
    } else {
        (inst.n_vars, Vec::new())
    };

    let mut cfg = if unsat_mode {
        SolverConfig::unsat()
    } else {
        SolverConfig::default()
    };
    cfg.enable_xor = enable_xor;
    if let Some(s) = seed {
        cfg.seed = s;
    }

    let t0 = Instant::now();
    let mut solver = Solver::new(sym_n_vars, cfg);
    if let Some(ref lp) = lrat_path {
        let f = match File::create(lp) {
            Ok(f) => f,
            Err(e) => {
                eprintln!("Failed to create LRAT file {}: {e}", lp.display());
                process::exit(1);
            }
        };
        solver.attach_lrat(LratWriter::new(Box::new(f)));
    }
    for cl in &inst.clauses {
        solver.add_clause(cl);
    }
    for cl in &sym_clauses {
        solver.add_clause(cl);
    }

    let budget = SolveBudget {
        timeout_ms,
        ..Default::default()
    };
    let status = solver.solve(budget);
    if let Err(e) = solver.flush_lrat() {
        eprintln!("Failed to flush LRAT proof: {e}");
        process::exit(1);
    }

    let elapsed_s = t0.elapsed().as_secs_f64();
    let st = solver.stats();
    let mps = (st.propagations as f64 / 1e6) / elapsed_s.max(1e-9);
    println!(
        "c nodus time: {:.4}s | conflicts: {} | props: {} ({:.1} Mprops/s) | decisions: {} | restarts: {} | xor(eqs={},comps={},props={},confl={})",
        elapsed_s,
        st.conflicts,
        st.propagations,
        mps,
        st.decisions,
        st.restarts,
        st.xor_extracted_eqs,
        st.xor_components,
        st.xor_props,
        st.xor_conflicts
    );

    match status {
        SolveStatus::Sat => {
            let model_vals: Vec<Option<bool>> = (0..inst.n_vars as u32)
                .map(|v| solver.value(Lit::pos(v)))
                .collect();
            let eval_fn = |l: Lit| -> Option<bool> {
                let v = model_vals.get(l.var_idx()).copied().flatten()?;
                Some(if l.is_neg() { !v } else { v })
            };
            if !verify_model(&inst.clauses, eval_fn) {
                eprintln!("c ERROR: nodus model verification failed!");
                process::exit(2);
            }
            println!("s SATISFIABLE");
            if print_model {
                print!("v");
                for v in 0..inst.n_vars as u32 {
                    let lit = match eval_fn(Lit::pos(v)) {
                        Some(true) => (v as i32) + 1,
                        _ => -((v as i32) + 1),
                    };
                    print!(" {lit}");
                }
                println!(" 0");
            }
            process::exit(10);
        }
        SolveStatus::Unsat => {
            println!("s UNSATISFIABLE");
            process::exit(20);
        }
        SolveStatus::Interrupted => {
            println!("s UNKNOWN");
            process::exit(0);
        }
    }
}
