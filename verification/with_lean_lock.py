#!/usr/bin/env python3
"""Run one build with the shared advisory lock held (macOS or Linux)."""
import fcntl
import subprocess
import sys

if len(sys.argv) < 2:
    raise SystemExit("usage: with_lean_lock.py COMMAND [ARG ...]")
with open("/tmp/math-sprint-lean-build.lock", "a", encoding="utf-8") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    print("Acquired /tmp/math-sprint-lean-build.lock", flush=True)
    raise SystemExit(subprocess.run(sys.argv[1:], check=False).returncode)
