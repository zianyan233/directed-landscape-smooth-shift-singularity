#!/usr/bin/env python3
"""Build the pinned Lean project, and validate each declared axiom report."""
from pathlib import Path
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
PROJECT = ROOT / "lean"
SOURCE = "LandscapeShift.lean"
COMMANDS = [["lake", "build"], ["lake", "env", "lean", "-DwarningAsError=true", SOURCE]]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

if os.environ.get("LANE40_LEAN_LOCKED") != "1":
    env = dict(os.environ, LANE40_LEAN_LOCKED="1")
    helper = ROOT / "verification" / "with_lean_lock.py"
    raise SystemExit(subprocess.run([sys.executable, str(helper), sys.executable, __file__],
                                    env=env, check=False).returncode)

with (PROJECT / "build.log").open("w", encoding="utf-8") as log:
    log.write("Acquired /tmp/math-sprint-lean-build.lock (shared build wrapper)\n")
    for cmd in COMMANDS:
        run = subprocess.run(cmd, cwd=PROJECT, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, check=False)
        output = run.stdout.replace(str(PROJECT) + "/", "")
        output = re.sub(r"/(?:Users|home)/[^\s]+", "<external path>", output)
        row = "$ " + " ".join(cmd) + "\n" + output + f"exit_status={run.returncode}\n"
        print(row, end="", flush=True)
        log.write(row)
        if run.returncode != 0:
            raise SystemExit(run.returncode)
    src = (PROJECT / SOURCE).read_text(encoding="utf-8")
    assert not re.search(r"\b(?:sorry|admit|axiom)\b", src)
    required = set(re.findall(r"^#print axioms (\w+)$", src, re.M))
    reported = dict(re.findall(r"'LandscapeShift\.(\w+)' depends on axioms: \[([^\n]+)\]", output))
    assert required and reported.keys() == required, (required, reported.keys())
    for name, line in reported.items():
        assert set(line.split(", ")) <= ALLOWED, (name, line)
    result = f"PASS: {len(reported)} declarations; 0 placeholders; 0 errors; standard axioms only"
    print(result)
    log.write(result + "\n")
