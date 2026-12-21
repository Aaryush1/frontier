#!/usr/bin/env python3
"""Check the pinned dependencies, build a fresh set of oleans and audit the endpoint theorems."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
project = Path(os.environ.get("FRONTIER_ROOT", here.parents[3])).resolve() / "lean"
driver = [os.environ["LEAN_JOB"]] if os.environ.get("LEAN_JOB") else []
pin = "09835cb23557ae5ae0cf55a9c4ab9055f5d60338"
url = "https://github.com/rwst/Subspace-Theorems.git"
common = ["Sparse", "Summability", "LogLaw", "MergeBarrier"]
local = [
    "Collatz.ThirdParty.EvanOman.TwoLogBound",
    "Pieces", "Window", "Grouping", "Threshold", "CycleSize", "Parity", "Rotate",
    "TilingBounds", "Valleys", "Landing", "Adic23", "Powers", "Sharp", "Clock",
    "RawTiles", "OrdinaryBounds", "RawComplexity", "Climb", "Peaks", "Factors",
    "Places23", "Evertse", "Conclusions",
]
allowed = {"propext", "Classical.choice", "Quot.sound"}


def prepare(src):
    def git(*args):
        subprocess.run(["git", *args], cwd=src, check=True)

    # Use a dedicated repository. Neither an existing checkout nor its
    # local changes are modified or trusted in place of the commit.
    git("init", "-q")
    git("fetch", "-q", "--no-tags", "--depth=1",
        os.environ.get("SUBSPACE_REPO", url), pin)
    git("checkout", "-q", "--detach", pin)
    git("apply", "--whitespace=error", str(here / "lean-4.33.1.patch"))
    order = []
    for line in (here / "subspace-sources.sha256").read_text().splitlines():
        digest, name = line.split()
        path = Path(name)
        if sha256((src / path).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Mismatched source {name}")
        order.append(path)
    print("Pinned and verified", len(order), "Subspace-Theorems modules at", pin, flush=True)
    return order


def source(name):
    return Path(*name.split(".")).with_suffix(".lean")


def run():
    if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
        raise RuntimeError("Expected Frontier's Lean 4.33.1 toolchain")
    with tempfile.TemporaryDirectory(prefix="collatz-proof-") as tmp:
        src = Path(tmp) / "source"
        src.mkdir()
        third_party = prepare(src)
        out = Path(tmp) / "build"
        env = dict(os.environ)
        env["LEAN_PATH"] = str(out)
        files = ([(src, path, False) for path in third_party]
                 + [(here.parent, source(m), True) for m in common]
                 + [(here, source(m), not m.startswith("Collatz.ThirdParty.")) for m in local])
        audits = 0
        for index, (root, path, strict) in enumerate(files, 1):
            inp = root / path
            olean = (out / path).with_suffix(".olean")
            olean.parent.mkdir(exist_ok=True, parents=True)
            cmd = driver + ["lake", "env", "lean", "-j2", "-M", "9700",
                            "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
            if strict:
                cmd.append("-DwarningAsError=true")
            cmd.extend(["--root=" + str(root), "-o", str(olean), str(inp)])
            print(f"[{index}/{len(files)}] {path}", flush=True)
            p = subprocess.run(cmd, env=env, cwd=project, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, text=True)
            if p.returncode or strict or "#print axioms" in inp.read_text():
                print(p.stdout, end="", flush=True)
            elif p.stdout.strip():
                print("  Third-party diagnostics:", p.stdout.count("warning:"), "warnings", flush=True)
            p.check_returncode()
            if not strict:
                continue
            reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", p.stdout)
            if len(reports) != inp.read_text().count("#print axioms"):
                raise RuntimeError(f"Missing axiom report for {path}")
            for names in reports:
                unexpected = {a.strip() for a in names.split(",") if a.strip()} - allowed
                if unexpected:
                    raise RuntimeError(f"Unexpected axioms {unexpected}")
                audits += 1
        print(f"OK. {len(files)} modules, {audits} axiom reports.")


if __name__ == "__main__":
    run()
