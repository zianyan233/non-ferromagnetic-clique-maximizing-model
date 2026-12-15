#!/usr/bin/env python3
import fcntl
import subprocess
import sys
from pathlib import Path

with open("/tmp/math-sprint-lean-build.lock", "a+") as lock:
    fcntl.flock(lock, fcntl.LOCK_EX)
    for command in ([sys.argv[1:]] if len(sys.argv) > 1 else
                    [["lean", "--version"], ["lake", "build"],
                     ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true",
                      "CliqueCounterexample.lean"]]):
        print("$ " + " ".join(command), flush=True)
        run = subprocess.run(command, cwd=Path(__file__).resolve().parent)
        print("exit=" + str(run.returncode), flush=True)
        if run.returncode:
            sys.exit(run.returncode)
