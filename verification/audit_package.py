#!/usr/bin/env python3
"""Check required roles, package paths and the status gate."""
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent.parent
REQUIRED = """
TARGET.md STATUS.md README.md REVIEW.md CITATION.cff LICENSE .gitignore
paper/main.tex paper/main.pdf
lean/LandscapeShift.lean lean/lean-toolchain lean/lakefile.toml
lean/lake-manifest.json lean/build.log
verification/README.md verification/audit_package.py
verification/check_lean.py verification/exact_checks.py
verification/render_pdf.swift verification/with_lean_lock.py verify.log
""".split()

for rel in REQUIRED:
    data = (ROOT / rel).read_bytes()
    assert data, f"empty: {rel}"
    assert not re.search(rb"/(?:Users|home)/", data), f"machine-local path in {rel}"
    if rel.endswith(".pdf"):
        assert data.startswith(b"%PDF-") and data.rstrip().endswith(b"%%EOF")
    else:
        data.decode("utf-8")

assert (ROOT / "STATUS.md").read_text().startswith("STATUS: SOLVED\n")
build = (ROOT / "lean/build.log").read_text()
assert build.count("exit_status=0") == 2
assert "standard axioms only" in build and "0 placeholders; 0 errors" in build
assert "PASS: exact rational checks" in (ROOT / "verify.log").read_text()
assert not subprocess.check_output(["git", "remote"], cwd=ROOT, text=True).strip()
print(f"PASS: {len(REQUIRED)} package roles reopened; no machine-local paths; no git remote")
