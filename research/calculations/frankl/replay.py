"""Rebuild the Frankl results in a fresh temporary directory and check all printed axiom reports."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
repo = Path(os.environ.get("FRONTIER_ROOT", here.parents[2])).resolve()
driver = [os.environ["LEAN_JOB"]] if os.environ.get("LEAN_JOB") else []
modules = [
    "FranklDensity", "MonotoneLift", "Equivalent", "Double", "Unique", "WeightedSplit", "Packing", "EntropyCost",
    "Blocks", "Cube", "Consequence", "Profile", "Transversal", "FranklCompression",
    "FranklQuotient", "Boundary", "FranklGraph", "Graph7", "GraphProfiles", "Graph8",
    "GraphCore", "GraphLinear", "GraphResidual", "GraphWeights", "GraphTransversal", "GraphTriples", "GraphQuartic",
    "GraphQuintic", "GraphSix", "GraphSeven",
    "GraphSource", "GraphProjection", "GraphUniform", "GraphVariable", "GraphEstimates",
    "GraphOrder", "GraphPredict", "GraphBias", "GraphCover",
    "FranklEquality", "FranklDivisibility", "FranklSpectrum",
]
allowed = {"propext", "Classical.choice", "Quot.sound"}

with tempfile.TemporaryDirectory(prefix="frankl-") as tmp:
    env = dict(os.environ)
    env["LEAN_PATH"] = tmp + os.pathsep + env.get("LEAN_PATH", "")
    for module in modules:
        src = here / f"{module}.lean"
        cmd = driver + ["lake", "env", "lean", "-j2", "-DautoImplicit=false",
                        "-DrelaxedAutoImplicit=false", "-DwarningAsError=true",
                        "--root=" + str(here), "-o", str(Path(tmp) / (module + ".olean")), str(src)]
        print(module, flush=True)
        p = subprocess.run(cmd, cwd=repo / "lean", env=env, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        print(p.stdout, end="", flush=True)
        p.check_returncode()
        audits = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", p.stdout)
        if len(audits) != src.read_text().count("#print axioms"):
            raise RuntimeError("Missing axiom report")
        for names in audits:
            unexpected = {a.strip() for a in names.split(",") if a.strip()} - allowed
            if unexpected:
                raise RuntimeError(f"Unexpected axioms {unexpected}")
    joint = Path(tmp) / "Joint.lean"
    joint.write_text("".join(f"import {m}\n" for m in modules)
                     + "\n/-! Joint import check for the Frankl modules. -/\n")
    subprocess.run(driver + ["lake", "env", "lean", "-j2", "-DwarningAsError=true", str(joint)],
                   cwd=repo / "lean", env=env, check=True)
print("OK")
