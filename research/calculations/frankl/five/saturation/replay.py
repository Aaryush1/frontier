"""Clean reconstruction of the multiplicity-five, size-five theorem."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

here = Path(__file__).resolve().parent
support = Path(os.environ.get("FRANKL_SUPPORT_ROOT", here.parents[1])).resolve()
repo = Path(os.environ.get("FRONTIER_ROOT", here.parents[4])).resolve()
if not (repo / "lean" / "lean-toolchain").exists() and (repo / "frontier" / "lean").is_dir():
    repo = repo / "frontier"
project = repo / "lean"
if (project / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
    raise RuntimeError("Use the pinned Frontier toolchain")
driver = [os.environ["LEAN_JOB"]] if os.environ.get("LEAN_JOB") else []
allowed = {"propext", "Classical.choice", "Quot.sound"}
modules = (here / "modules.txt").read_text().splitlines()
if len(set(modules)) != len(modules) or set(modules) != {p.stem for p in (here / "lean").glob("Square*.lean")}:
    raise RuntimeError("The module list differs from the source tree")
prior = (here / "support-modules.txt").read_text().splitlines()
graph = ["FranklGraph", "GraphLinear", "GraphTransversal", "GraphQuartic"]
four = ["QuarticDef", "class.Projection", "class.Maximum", "minor.MinorCodes",
        "aggregate.WeightedFlow", "cells.Trace", "fiber.ScoreDef",
        "cells.Actual", "cells.Toggle", "cells.BlockCells"]
sources = [(root, Path(*m.split(".")).with_suffix(".lean"))
           for root, names in [(support, graph), (support / "four", four),
                              (here.parent / "lean", prior), (here / "lean", modules)]
           for m in names]
with tempfile.TemporaryDirectory(prefix="frankl-square-") as tmp:
    env = dict(os.environ, LEAN_PATH=tmp)
    count = 0
    for i, (root, path) in enumerate(sources, 1):
        print(f"[{i}/{len(sources)}] {path}", flush=True)
        obj = (Path(tmp) / path).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        cmd = driver + ["lake", "env", "lean", "-j2", "-M", "11000",
                        "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                        "-DwarningAsError=true", "--root=" + str(root),
                        "-o", str(obj), str(root / path)]
        run = subprocess.run(cmd, env=env, cwd=project, stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True)
        print(run.stdout, end="", flush=True)
        run.check_returncode()
        reports = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", run.stdout)
        if len(reports) != (root / path).read_text().count("#print axioms"):
            raise RuntimeError(f"Missing axiom report in {path}")
        for names in reports:
            unexpected = {s.strip() for s in names.split(",") if s.strip()} - allowed
            if unexpected:
                raise RuntimeError(f"Unexpected axioms in {path}: {unexpected}")
        count += len(reports)
print(f"OK. {len(sources)} modules including shared support. {count} axiom reports.")
