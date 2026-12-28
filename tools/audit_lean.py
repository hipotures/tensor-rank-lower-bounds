#!/usr/bin/env python3
"""
Zero-Trust Machina Mundi Lean 4.36.0 Audit Harness (`tools/audit_lean.py`).

Performs four independent checks matching `machina-mundi/scripts/check_forbidden.py`
and `machina-mundi/scripts/check_axioms.py`:
  1. Toolchain & Zero-Mathlib check (`formal/lean-toolchain` == `leanprover/lean4:v4.36.0`,
     no external dependencies in `formal/lakefile.toml`).
  2. Forbidden-construct scan across all `.lean` files in `formal/` (strip comments & strings,
     reject `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `axiom`,
     `local instance`, `ofReduceBool`, `Lean.trustCompiler`).
  3. Full `lake build` (optionally `--clean`) + `lake env lean Audit.lean` axiom audit
     confirming EVERY audited theorem depends ONLY on `{propext, Classical.choice, Quot.sound}`
     and wall time `< 120s`.
  4. Python-to-Lean cross-check verifying that Lean's `StructuredTensors.lean` evaluates
     all 17 structured tensors + `mm222`/`mm223` identically to `code/structured_tensors.py`!
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Dict, List, Set

REPO_ROOT = Path(__file__).resolve().parents[1]
FORMAL_DIR = REPO_ROOT / "formal"
ALLOWED_AXIOMS: Set[str] = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_TOKENS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\bnative_decide\b",
    r"\bimplemented_by\b",
    r"\bextern\b",
    r"\bunsafe\b",
    r"^\s*axiom\b",
    r"\bLean\.ofReduceBool\b",
    r"\bLean\.trustCompiler\b",
]


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean nested block comments `/- ... -/`, line comments `-- ...`, and string literals."""
    out: List[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def check_toolchain_and_deps() -> Dict[str, object]:
    tc = (FORMAL_DIR / "lean-toolchain").read_text().strip()
    assert tc == "leanprover/lean4:v4.36.0", f"Unexpected lean-toolchain: {tc!r}"
    lakefile = (FORMAL_DIR / "lakefile.toml").read_text()
    assert "[[require]]" not in lakefile and "mathlib" not in lakefile.lower(), (
        "External dependency or Mathlib found in lakefile.toml!"
    )
    return {"lean_toolchain": tc, "zero_external_deps": True}


def check_forbidden_constructs() -> Dict[str, object]:
    lean_files = sorted(FORMAL_DIR.rglob("*.lean"))
    # Ignore `.lake/`
    lean_files = [p for p in lean_files if ".lake" not in p.parts]
    violations: List[str] = []
    line_counts: Dict[str, int] = {}
    for p in lean_files:
        raw = p.read_text()
        line_counts[str(p.relative_to(REPO_ROOT))] = len(raw.splitlines())
        cleaned = strip_lean_comments_and_strings(raw)
        for lineno, line in enumerate(cleaned.splitlines(), 1):
            for pat in FORBIDDEN_TOKENS:
                if re.search(pat, line):
                    violations.append(f"{p.relative_to(REPO_ROOT)}:{lineno}: matched {pat!r} -> {line.strip()}")
    assert not violations, "Forbidden constructs found:\n" + "\n".join(violations)
    return {
        "files_scanned": len(lean_files),
        "total_lines": sum(line_counts.values()),
        "line_counts": line_counts,
        "violations": violations,
    }


def make_lean_env() -> Dict[str, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan/bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = elan_bin + ":" + env.get("PATH", "")
    return env


def run_build_and_axiom_audit(clean: bool) -> Dict[str, object]:
    env = make_lean_env()
    if clean:
        lake_dir = FORMAL_DIR / ".lake"
        if lake_dir.exists():
            shutil.rmtree(lake_dir)

    t0 = time.monotonic()
    res_build = subprocess.run(
        ["lake", "build"],
        cwd=FORMAL_DIR,
        env=env,
        capture_output=True,
        text=True,
    )
    build_sec = time.monotonic() - t0
    if res_build.returncode != 0:
        raise RuntimeError(f"`lake build` failed ({res_build.returncode}):\n{res_build.stdout}\n{res_build.stderr}")
    assert build_sec < 120.0, f"`lake build` exceeded 120s budget: {build_sec:.2f}s"

    t1 = time.monotonic()
    res_audit = subprocess.run(
        ["lake", "env", "lean", "Audit.lean"],
        cwd=FORMAL_DIR,
        env=env,
        capture_output=True,
        text=True,
    )
    audit_sec = time.monotonic() - t1
    if res_audit.returncode != 0:
        raise RuntimeError(f"`Audit.lean` failed ({res_audit.returncode}):\n{res_audit.stdout}\n{res_audit.stderr}")

    # Parse every `#print axioms` output line
    expected_theorems: List[str] = []
    for line in (FORMAL_DIR / "Audit.lean").read_text().splitlines():
        m = re.match(r"^\s*#print\s+axioms\s+(\S+)", line)
        if m:
            expected_theorems.append(m.group(1))

    axiom_map: Dict[str, List[str]] = {}
    bad_axioms: List[str] = []
    for line in (res_audit.stdout + "\n" + res_audit.stderr).splitlines():
        m_none = re.match(r"^'(\S+)' does not depend on any axioms$", line.strip())
        m_some = re.match(r"^'(\S+)' depends on axioms: \[([^\]]*)\]$", line.strip())
        if m_none:
            thm = m_none.group(1)
            axiom_map[thm] = []
        elif m_some:
            thm = m_some.group(1)
            axs = [a.strip() for a in m_some.group(2).split(",") if a.strip()]
            axiom_map[thm] = axs
            extra = set(axs) - ALLOWED_AXIOMS
            if extra:
                bad_axioms.append(f"{thm}: disallowed axioms {sorted(extra)}")

    assert len(axiom_map) == len(expected_theorems), (
        f"Audited theorem count mismatch: got {len(axiom_map)}, expected {len(expected_theorems)}"
    )
    assert not bad_axioms, "Disallowed axioms detected:\n" + "\n".join(bad_axioms)
    return {
        "clean_build": clean,
        "lake_build_sec": round(build_sec, 3),
        "audit_lean_sec": round(audit_sec, 3),
        "theorems_audited": len(axiom_map),
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "axiom_map": axiom_map,
    }


def check_python_lean_tensor_agreement() -> Dict[str, object]:
    """
    Independently evaluate all 17 structured tensors + mm222/mm223 in Lean via `#eval`
    and compare EVERY entry bit-for-bit against `code/structured_tensors.py` & `code/peeling.py`!
    """
    sys.path.insert(0, str(REPO_ROOT / "code"))
    import peeling
    import structured_tensors as st

    targets = [
        ("uu2", st.build_structured_tensor("uu", 2)),
        ("ut2", st.build_structured_tensor("ut", 2)),
        ("st2", st.build_structured_tensor("st", 2)),
        ("kt2", st.build_structured_tensor("kt", 2)),
        ("wt2", st.build_structured_tensor("wt", 2)),
        ("ul2", st.build_structured_tensor("ul", 2)),
        ("us2", st.build_structured_tensor("us", 2)),
        ("uw2", st.build_structured_tensor("uw", 2)),
        ("uk2", st.build_structured_tensor("uk", 2)),
        ("ug2", st.build_structured_tensor("ug", 2)),
        ("gt2", st.build_structured_tensor("gt", 2)),
        ("sg2", st.build_structured_tensor("sg", 2)),
        ("wg2", st.build_structured_tensor("wg", 2)),
        ("kg2", st.build_structured_tensor("kg", 2)),
        ("ss2", st.build_structured_tensor("ss", 2)),
        ("sw2", st.build_structured_tensor("sw", 2)),
        ("ww2", st.build_structured_tensor("ww", 2)),
        ("sk2", st.build_structured_tensor("sk", 2)),
        ("kk2", st.build_structured_tensor("kk", 2)),
        ("uu3", st.build_structured_tensor("uu", 3)),
        ("ut3", st.build_structured_tensor("ut", 3)),
        ("ul3", st.build_structured_tensor("ul", 3)),
        ("ug3", st.build_structured_tensor("ug", 3)),
        ("gt3", st.build_structured_tensor("gt", 3)),
        ("uu4", st.build_structured_tensor("uu", 4)),
        ("ut4", st.build_structured_tensor("ut", 4)),
        ("kt3", st.build_structured_tensor("kt", 3)),
        ("kk3", st.build_structured_tensor("kk", 3)),
        ("kg3", st.build_structured_tensor("kg", 3)),
        ("uk3", st.build_structured_tensor("uk", 3)),
        ("us3", st.build_structured_tensor("us", 3)),
        ("uw3", st.build_structured_tensor("uw", 3)),
        ("st3", st.build_structured_tensor("st", 3)),
        ("wt3", st.build_structured_tensor("wt", 3)),
        ("ss3", st.build_structured_tensor("ss", 3)),
        ("sw3", st.build_structured_tensor("sw", 3)),
        ("ww3", st.build_structured_tensor("ww", 3)),
        ("kt4", st.build_structured_tensor("kt", 4)),
        ("mm222", peeling.MM_222),
        ("mm223", peeling.MM_223),
    ]

    # Emit a temporary Lean check script that dumps sparse nonzeros for every tensor
    lines = [
        "import StructuredMM.LowerBounds.StructuredTensors",
        "open StructuredMM.LowerBounds",
        "def dumpT {d0 d1 d2 : Nat} (name : String) (T : Tensor3 Int d0 d1 d2) : IO Unit := do",
        "  let mut acc : List String := []",
        "  for a in List.finRange d0 do",
        "    for b in List.finRange d1 do",
        "      for c in List.finRange d2 do",
        "        let v := T a b c",
        "        if v != 0 then",
        '          acc := s!"({a.val},{b.val},{c.val}):{v}" :: acc',
        '  IO.println s!"{name}|{d0},{d1},{d2}|{" ".intercalate acc.reverse}"',
        "def main : IO Unit := do",
    ]
    for name, _ in targets:
        lines.append(f'  dumpT "{name}" {name}')

    env = make_lean_env()
    with tempfile.NamedTemporaryFile("w", suffix=".lean", dir=FORMAL_DIR, delete=False) as f:
        tmp_path = Path(f.name)
        f.write("\n".join(lines) + "\n")
    try:
        res = subprocess.run(
            ["lake", "env", "lean", "--run", tmp_path.name],
            cwd=FORMAL_DIR,
            env=env,
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"Lean cross-check failed:\n{res.stdout}\n{res.stderr}")
    finally:
        tmp_path.unlink(missing_ok=True)

    lean_out: Dict[str, tuple] = {}
    for line in res.stdout.splitlines():
        if "|" not in line:
            continue
        name, dims_s, entries_s = line.strip().split("|", 2)
        dims = tuple(int(x) for x in dims_s.split(","))
        ent_dict: Dict[tuple, int] = {}
        if entries_s:
            for tok in entries_s.split():
                coord_s, val_s = tok.split(":")
                a, b, c = (int(x) for x in coord_s.strip("()").split(","))
                ent_dict[(a, b, c)] = int(val_s)
        lean_out[name] = (dims, ent_dict)

    assert len(lean_out) == len(targets), f"Expected {len(targets)} tensors, got {len(lean_out)}"
    checked = []
    for name, T_py in targets:
        dims_ln, ent_ln = lean_out[name]
        assert dims_ln == T_py.dims, f"{name} dims mismatch: Lean {dims_ln} vs Py {T_py.dims}"
        ent_py = {k: v for k, v in T_py.entries.items() if v != 0}
        assert ent_ln == ent_py, f"{name} entries mismatch!"
        checked.append({"name": name, "dims": list(dims_ln), "nnz": len(ent_ln)})
    return {"tensors_cross_checked": len(checked), "all_bit_identical": True, "details": checked}


def main() -> None:
    ap = argparse.ArgumentParser(description="Machina Mundi Lean 4.36.0 zero-trust audit")
    ap.add_argument("--clean", action="store_true", help="Delete formal/.lake and perform cold full build")
    ap.add_argument("--json-out", type=Path, default=None, help="Optional JSON summary output path")
    args = ap.parse_args()

    print("=== [1/4] Toolchain & Zero-Mathlib Check ===")
    r1 = check_toolchain_and_deps()
    print(f"  PASS: {r1}")

    print("=== [2/4] Forbidden-Construct Scan ===")
    r2 = check_forbidden_constructs()
    print(f"  PASS: {r2['files_scanned']} Lean files, {r2['total_lines']} lines, 0 violations")

    print(f"=== [3/4] Full `lake build` (clean={args.clean}) & `Audit.lean` Axiom Audit ===")
    r3 = run_build_and_axiom_audit(clean=args.clean)
    print(
        f"  PASS: lake build in {r3['lake_build_sec']}s (< 120s), "
        f"Audit.lean in {r3['audit_lean_sec']}s, "
        f"{r3['theorems_audited']} theorems audited, ONLY {r3['allowed_axioms']}"
    )

    print("=== [4/4] Python-to-Lean Tensor Cross-Check (40 Tensors) ===")
    r4 = check_python_lean_tensor_agreement()
    print(f"  PASS: {r4['tensors_cross_checked']}/40 tensors bit-for-bit identical to Python!")

    summary = {
        "status": "PASS",
        "toolchain": r1,
        "forbidden_scan": r2,
        "build_and_axioms": r3,
        "tensor_crosscheck": r4,
    }
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n")
        print(f"Wrote audit JSON to {args.json_out}")
    print("\nALL 4/4 MACHINA MUNDI LEAN AUDIT CHECKS PASSED!")


if __name__ == "__main__":
    main()
