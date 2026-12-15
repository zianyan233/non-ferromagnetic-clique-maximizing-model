#!/usr/bin/env python3
"""Check the release gate and relative-path artifact references."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
FILES = (
    ".gitignore", "CITATION.cff", "LICENSE", "README.md", "REVIEW.md",
    "STATUS.md", "TARGET.md", "paper/main.tex", "paper/main.pdf",
    "lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json",
    "lean/CliqueCounterexample.lean", "lean/with-lock.py", "lean/build.log",
    "verification/verify.py", "verification/verify.log", "verification/check_package.py",
)
for name in FILES:
    p = ROOT / name
    data = p.read_bytes()
    assert data, f"empty artifact: {name}"
    assert not re.search(rb"/(?:Users|home)/", data), f"local path in {name}"
    print(f"{sha256(data).hexdigest()}  {name}")
assert (ROOT / "STATUS.md").read_text().splitlines()[0] == "STATUS: SOLVED"
assert (ROOT / "paper/main.pdf").read_bytes().startswith(b"%PDF-")
source = (ROOT / "lean/CliqueCounterexample.lean").read_text()
assert not re.search(r"\b(sorry|admit|sorryAx)\b", source)
log = (ROOT / "lean/build.log").read_text()
assert "Build completed successfully" in log
assert not re.search(r"\berror(?:\(|:)", log)
assert log.rstrip().endswith("exit=0")
for line in log.splitlines():
    if line.startswith("warning:"):
        assert line.startswith("warning: CliqueCounterexample.lean: imports `Mathlib.")
        assert "which is designed for use with the module system" in line
audit = re.findall(r"'CliqueCounterexample\.counterexample' depends on axioms: \[([^\]]*)\]", log)
assert audit
for record in audit:
    used = {a.strip() for a in record.split(",")}
    assert used <= {"propext", "Classical.choice", "choice", "Quot.sound"}, used
out = subprocess.check_output([sys.executable, str(ROOT / "verification/verify.py")])
assert out == (ROOT / "verification/verify.log").read_bytes()
print("Release gate passed: exact replay, Lean build, axiom audit, artifact bytes.")
