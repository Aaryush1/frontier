#!/usr/bin/env python3
"""Rebuild the complete local proof and its pinned dependencies. No prebuilt local objects."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
project = Path(os.environ.get("FRONTIER_ROOT", here.parents[3])).resolve() / "lean"
core = Path(os.environ.get("COLLATZ_CORE", here.parent)).resolve()
driver = [os.environ["LEAN_JOB"]] if os.environ.get("LEAN_JOB") else []
pin = "907302e6dcf796ad64261d668b18b12fecdd7096"
repo = "https://github.com/gotrevor/tao-collatz.git"
allowed = {"propext", "Classical.choice", "Quot.sound"}
common = ["Sparse", "MergeBarrier"]
twins = ["TwinWalk","TwinMoments","TwinLower","TwinHold","TwinDelay","TwinOffset","TwinCharge","TwinAbsorb","TwinBond","TwinCapital","TwinTail","TwinUpper","TwinMove","TwinBlocks","TwinClocks","TwinDensity","TwinIntervals"]
bridge = ["ScaleVariance","ScaleLink","ScaleMismatch","MeanCost","Events","BlockMean","PrefixScale","SmallRatio","Grid","RoundScale","WindowRate","UniformWindow"]


def prepare(src):
    src.mkdir()
    if "TAO_REPO" in os.environ:
        cache = Path(os.environ["TAO_REPO"]).resolve()
    else:
        cache = src.parent / "tao"
        subprocess.run(["git", "init", "--quiet", str(cache)], check=True)
        subprocess.run(["git", "fetch", "--quiet", "--no-tags", "--depth=1", repo, pin],
                       cwd=cache, check=True)
    paths = {}
    for line in (here / "tao-sources.sha256").read_text().splitlines():
        digest, name = line.split()
        path = Path(name)
        if path.is_absolute() or ".." in path.parts or path.parts[0] != "TaoCollatz":
            raise RuntimeError(f"Unexpected path {path}")
        data = subprocess.check_output(["git", "show", f"{pin}:{name}"], cwd=cache)
        (src / path).parent.mkdir(exist_ok=True, parents=True)
        (src / path).write_bytes(data)
        paths[path] = digest
    subprocess.run(["git", "apply", "--unidiff-zero", "--whitespace=error",
                    str(here / "tao-lean-4.33.1.patch")], cwd=src, check=True)
    for path, digest in paths.items():
        if hashlib.sha256((src / path).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Unexpected source digest for {path}")
    print(f"Pinned and verified {len(paths)} TaoCollatz sources at {pin}", flush=True)
    return paths


def run():
    if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
        raise RuntimeError("Expected Lean 4.33.1")
    with tempfile.TemporaryDirectory(prefix="collatz-limit-") as tmp:
        src = Path(tmp) / "source"
        out = Path(tmp) / "build"
        env = dict(os.environ, LEAN_PATH=str(out))
        subprocess.run(["lake", "env", "lean", "--version"], cwd=project, env=env, check=True)
        reports = 0
        modules = 0

        def compile_one(root, path):
            nonlocal reports, modules
            inp = root / path
            olean = (out / path).with_suffix(".olean")
            olean.parent.mkdir(exist_ok=True, parents=True)
            cmd = driver + ["lake", "env", "lean", "-j2", "-M", "11200",
                            "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                            "-DwarningAsError=true", "--root=" + str(root),
                            "-o", str(olean), str(inp)]
            digest = hashlib.sha256(inp.read_bytes()).hexdigest()
            print(path, digest, flush=True)
            result = subprocess.run(cmd, env=env, cwd=project, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            if result.stdout:
                print(result.stdout, end="", flush=True)
            result.check_returncode()
            found = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout)
            if len(found) != inp.read_text().count("#print axioms"):
                raise RuntimeError(f"Missing axiom report for {path}")
            for names in found:
                unexpected = {a.strip() for a in names.split(",") if a.strip()} - allowed
                if unexpected:
                    raise RuntimeError(f"Unexpected axioms {unexpected} in {path}")
            reports += len(found)
            modules += 1

        for path in prepare(src):
            compile_one(src, path)
        for root, names in [(core, common), (core / "twins", twins), (core / "bridge", bridge)]:
            for name in names:
                compile_one(root, Path(name + ".lean"))
        for name in (here / "chapters.txt").read_text().split():
            compile_one(here, Path(name + ".lean"))
        if not reports:
            raise RuntimeError("Axiom audit missing")
        print(f"OK. Checked {modules} modules and {reports} axiom reports.")


if __name__ == "__main__":
    run()
