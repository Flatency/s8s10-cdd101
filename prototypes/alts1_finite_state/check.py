"""Reproduce the finite checks, differential tests and Lean audit."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MAIN = ROOT / "Main"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--no-lean", action="store_true")
parser.add_argument("--external", action="store_true", help="requires the historical Sprint 39A checkout under BK_ROOT")
parser.add_argument("--scale", action="store_true")
args = parser.parse_args()
if not __debug__ or os.getenv("PYTHONOPTIMIZE"):
    parser.error("Run without Python optimization so that assertions are active.")


def run(path, *params):
    subprocess.run([sys.executable, "-B", ROOT / path, *map(str, params)], check=True, cwd=ROOT)


run("AltShape/check.py")
run("AltDecision/premises.py")
run("Main/template.py")
run("AltBatch/modules.py")
run("Main/colors.py", 2, 3, 4, 9, 16)
run("Main/points.py", 2, 3, 4)
if not args.no_lean:
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp)
        lean = ["lean", "+leanprover/lean4:v4.24.0", "-R", ".."]
        for module in ("Eta", "Transfer", "Mass", "Visits", "../AltBatch/Bridge", "../AltBatch/Ladder"):
            out = Path(tmp) / (Path(module).name + ".olean")
            subprocess.run(lean + ["-o", out, module + ".lean"], env=env, check=True, cwd=MAIN)
        subprocess.run(lean + ["Audit.lean"], env=env, check=True, cwd=MAIN)
if args.external:
    run("Main/compare.py", "mix", *range(2, 13), 14, 16, 18, 20)
if args.scale:
    run("Main/colors.py", 32, 64, 128, 256)
print("All selected checks passed.")
