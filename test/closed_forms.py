#!/usr/bin/env python3
"""Compatibility entry point for the native regression runner."""
import os
from pathlib import Path
import subprocess
import sys


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    subprocess.run(["make", "-s", "test/runtests"], cwd=root, check=True)
    runner = str(root / "test" / "runtests")
    os.execv(runner, [runner, *sys.argv[1:]])
