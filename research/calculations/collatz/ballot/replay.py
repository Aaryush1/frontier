"""Rebuild from Lean source in a clean temporary directory and validate proof dependencies."""
from pathlib import Path
import hashlib
import os
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
core = Path(os.environ.get("COLLATZ_CORE", here.parent)).resolve()
repo = Path(os.environ.get("FRONTIER_ROOT", here.parents[3])).resolve()
lean_dir = repo / "lean"
guard = [os.environ["LEAN_JOB"]] if os.environ.get("LEAN_JOB") else []
common = ["Sparse", "Summability", "MergeBarrier", "UnitBarrier"]
intervals = ["RecedingWall", "BridgeBound", "SharpVisits", "TranslatedIntervals"]
reach = ["Backward", "Counting", "Lower", "Approximants", "CrossingBound", "GainDensity", "EscapeTests"]
moments = ["Compression", "Endpoint"]
local = "PeakMass PeakLower PositiveWords ShiftPrice GreenSum Correction LiftBound Transfer EndpointLower Survival Tiling SharpTail Collision Twins TwinCount Loss".split()
chapters = ["CriticalEntropy"] + intervals + reach + moments + local
allowed = {"propext", "Classical.choice", "Quot.sound"}


def verify(output: Path) -> None:
    env = dict(os.environ)
    env["LEAN_PATH"] = str(output)
    cmd = guard + ["lake", "env", "lean", "-j2", "-M", "9200",
                   "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true"]
    subprocess.run(["lake", "env", "lean", "--version"], cwd=lean_dir, env=env, check=True)
    report_count = 0
    for name in common + chapters:
        if name in common:
            base = core
        elif name == "CriticalEntropy":
            base = Path(os.environ.get("COLLATZ_CRITICAL", here.parent / "critical")).resolve()
        elif name in intervals:
            base = Path(os.environ.get("COLLATZ_INTERVALS", here.parent / "intervals")).resolve()
        elif name in reach:
            base = Path(os.environ.get("REACHABILITY_ROOT", here.parent / "reachability")).resolve()
        elif name in moments:
            base = Path(os.environ.get("COLLATZ_MOMENTS", here.parent / "moments")).resolve()
        else:
            base = here
        src = base / (name + ".lean")
        print(f"{name}  {hashlib.sha256(src.read_bytes()).hexdigest()}", flush=True)
        run = subprocess.run(
            cmd + ["--root=" + str(base), "-o", str(output / (name + ".olean")), str(src)],
            cwd=lean_dir, env=env, stderr=subprocess.STDOUT, stdout=subprocess.PIPE, text=True,
        )
        if run.stdout:
            print(run.stdout, end="", flush=True)
        run.check_returncode()
        reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", run.stdout)
        if len(reports) != src.read_text().count("#print axioms"):
            raise RuntimeError(f"Expected all axiom reports in {src.name}")
        for names in reports:
            forbidden = {a.strip() for a in names.split(",") if a.strip()} - allowed
            if forbidden:
                raise RuntimeError(f"Unexpected axioms {forbidden} in {src.name}")
        report_count += len(reports)
    if not report_count:
        raise RuntimeError("Axiom audit missing")
    print(f"OK. Checked {len(common + chapters)} modules and {report_count} axiom reports.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="collatz-ballot-") as tmp:
        verify(Path(tmp))
