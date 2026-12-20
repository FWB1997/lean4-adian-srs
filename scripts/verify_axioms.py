#!/usr/bin/env python3
"""
Standalone anti-cheat and foundational-axiom audit for `lean4-adian-srs`.

Checks:
1. Scans every `.lean` source file (outside `.lake/`) after stripping nested
   `/- ... -/` block comments, `--` line comments, and string literals for all
   14 banned tokens (`sorry`, `admit`, `native_decide`, `axiom`, `implemented_by`,
   `unsafe`, `partial`, `opaque`, `Mathlib`, `Lean.ofReduceBool`,
   `Lean.trustCompiler`, `CSimp`, `extern`, `env_extension`).
2. Runs `lake env lean` on key kernel and benchmark files and verifies that
   every `#print axioms` line depends exclusively on Lean 4's standard
   foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) or none.
"""

from __future__ import annotations

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BANNED_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("axiom", re.compile(r"(?<!#print\s)\baxiom\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("opaque", re.compile(r"\bopaque\b")),
    ("Mathlib", re.compile(r"\bMathlib\b")),
    ("Lean.ofReduceBool", re.compile(r"\bLean\.ofReduceBool\b")),
    ("Lean.trustCompiler", re.compile(r"\bLean\.trustCompiler\b")),
    ("CSimp", re.compile(r"\bCSimp\b")),
    ("extern", re.compile(r"@\[[^\]]*\bextern\b")),
    ("env_extension", re.compile(r"\benv_extension\b")),
]

CHECK_FILES = [
    "AdianSRS/AdianPrefix.lean",
    "AdianSRS/AdianTransducer.lean",
    "AdianSRS/CertAdianBlock.lean",
    "Benchmarks/T4_SRS_WNR_CMS25_ababbbbbba_baba.lean",
    "Benchmarks/T4_SRS_WNR_CMS25_abababbbba_bababa.lean",
    "Benchmarks/T4_R3_Adian_Family_Inst.lean",
    "Benchmarks/T4_R3_CMS25_BlockPump_ababbbbbba_baba.lean",
    "Benchmarks/T4_R3_CMS25_BlockPump_abababbbba_bababa.lean",
]


def strip_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    while i < n:
        if block_depth > 0:
            if i + 1 < n and text[i : i + 2] == "/-":
                block_depth += 1
                i += 2
            elif i + 1 < n and text[i : i + 2] == "-/":
                block_depth -= 1
                i += 2
            else:
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        if i + 1 < n and text[i : i + 2] == "/-":
            block_depth = 1
            i += 2
            continue
        if i + 1 < n and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i] == '"':
            out.append('""')
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if text[i] == '"':
                    i += 1
                    break
                if text[i] == "\n":
                    out.append("\n")
                i += 1
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def scan_banned() -> list[str]:
    lean_files = sorted(
        p for p in ROOT.rglob("*.lean") if ".lake" not in p.parts and p.name != "lakefile.lean"
    )
    violations: list[str] = []
    for path in lean_files:
        cleaned = strip_comments_and_strings(path.read_text(encoding="utf-8"))
        rel = path.relative_to(ROOT).as_posix()
        for name, pat in BANNED_PATTERNS:
            for m in pat.finditer(cleaned):
                line_no = cleaned.count("\n", 0, m.start()) + 1
                violations.append(f"{rel}:{line_no}: forbidden token `{name}`")
    print(f"[1/2] Static banned-syntax scan: {len(lean_files)} Lean files checked, {len(violations)} violations.")
    return violations


def check_axioms() -> list[str]:
    errors: list[str] = []
    total_theorems = 0
    for rel in CHECK_FILES:
        proc = subprocess.run(
            ["lake", "env", "lean", rel],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
        )
        combined = (proc.stdout + "\n" + proc.stderr).strip()
        if proc.returncode != 0:
            errors.append(f"{rel}: lake env lean exited {proc.returncode}:\n{combined}")
            continue
        # Rejoin multi-line wrapped `#print axioms` blocks (`[propext,\n Classical.choice,\n Quot.sound]`).
        merged_lines: list[str] = []
        for raw in combined.splitlines():
            s = raw.strip()
            if not s:
                continue
            if merged_lines and merged_lines[-1].endswith(",") and not s.startswith("'"):
                merged_lines[-1] = merged_lines[-1] + " " + s
            elif merged_lines and ("depends on axioms: [" in merged_lines[-1]) and not merged_lines[-1].endswith("]"):
                merged_lines[-1] = merged_lines[-1] + " " + s
            else:
                merged_lines.append(s)
        for s in merged_lines:
            if "warning:" in s.lower() or "error:" in s.lower():
                errors.append(f"{rel}: unexpected diagnostic: {s}")
                continue
            m_none = re.match(r"^'([^']+)' does not depend on any axioms$", s)
            if m_none:
                total_theorems += 1
                continue
            m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", s)
            if m_dep:
                total_theorems += 1
                thm = m_dep.group(1)
                axs = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
                bad = axs - ALLOWED_AXIOMS
                if bad:
                    errors.append(f"{rel}: theorem `{thm}` uses disallowed axioms: {sorted(bad)}")
                continue
            errors.append(f"{rel}: unrecognized output line: {s}")
    print(f"[2/2] Live `#print axioms` audit: {len(CHECK_FILES)} files, {total_theorems} exported theorems checked, {len(errors)} errors.")
    return errors


def main() -> int:
    violations = scan_banned()
    errors = check_axioms()
    if violations or errors:
        for item in violations + errors:
            print("FAIL:", item, file=sys.stderr)
        return 1
    print("ALL CHECKS PASSED: zero banned syntax, zero warnings, standard Lean 4 axioms only.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
