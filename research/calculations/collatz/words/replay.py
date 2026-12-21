#!/usr/bin/env python3
"""Check the full import chain for the factor-growth and automaticity results."""
from pathlib import Path
import os
import re
import runpy
import subprocess
import tempfile

here = Path(__file__).resolve().parent
previous = Path(os.environ.get("COLLATZ_PROOFS", here.parent / "complexity")).resolve()
# Reuse the pin, patch, library source hashes, common support and toolchain
# checks of the earlier independent proof. Never trust pre-existing oleans.
lib = runpy.run_path(str(previous / "replay.py"))
project = lib["project"]
source = lib["source"]
driver = lib["driver"]
plan = (here / "modules.txt").read_text().splitlines()
assert len(plan) == len(set(plan))
assert set(plan) == {p.stem for p in here.glob("*.lean")}
if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
    raise RuntimeError("Expected Lean 4.33.1")

with tempfile.TemporaryDirectory(prefix="collatz-factors-") as tmp:
    src = Path(tmp) / "source"
    src.mkdir()
    third = lib["prepare"](src)
    build = Path(tmp) / "build"
    env = dict(os.environ)
    env["LEAN_PATH"] = str(build)
    files = ([(src, p, False) for p in third]
             + [(previous.parent, source(m), True) for m in lib["common"]]
             + [(previous, source(m), not m.startswith("Collatz.ThirdParty."))
                for m in lib["local"] if m not in {"Evertse", "Conclusions"}]
             + [(here, source(m), True) for m in plan])
    audits = 0
    for index, (root, path, strict) in enumerate(files, 1):
        inp = root / path
        out = (build / path).with_suffix(".olean")
        out.parent.mkdir(exist_ok=True, parents=True)
        cmd = driver + ["lake", "env", "lean", "-j2", "-M", "9700",
                        "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
        if strict:
            cmd.append("-DwarningAsError=true")
        cmd.extend(["--root=" + str(root), "-o", str(out), str(inp)])
        print(f"[{index}/{len(files)}] {path}", flush=True)
        p = subprocess.run(cmd, cwd=project, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode or strict:
            print(p.stdout, end="", flush=True)
        elif p.stdout.strip():
            print("  Third-party diagnostics:", p.stdout.count("warning:"), "warnings", flush=True)
        p.check_returncode()
        if not strict:
            continue
        reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", p.stdout)
        if len(reports) != inp.read_text().count("#print axioms"):
            raise RuntimeError(f"Missing axiom report in {path}")
        for names in reports:
            unexpected = {a.strip() for a in names.split(",") if a.strip()} - lib["allowed"]
            if unexpected:
                raise RuntimeError(f"Unexpected axioms {unexpected}")
            audits += 1
    print(f"OK. {len(files)} modules including {len(plan)} in this chapter. {audits} axiom reports.")
