"""Check the finite certificates and rebuild the Lean sources from scratch."""
from pathlib import Path
import os
import re
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = Path(os.environ.get("FRONTIER_ROOT",here.parents[3])).resolve()
project = repo / "lean"
if (project/"lean-toolchain").read_text().strip() != "leanprover/lean4:v4.33.1":
    raise RuntimeError("Use the pinned Frontier toolchain")
for script in ["price_check.py","cell_check.py"]:
    subprocess.run([sys.executable, str(here/"proofs"/script)], check=True)
subprocess.run([sys.executable,str(here/'study/audit_prices.py')],check=True)
driver = [os.environ["LEAN_JOB"]] if os.environ.get("LEAN_JOB") else []
allowed = {"propext","Classical.choice","Quot.sound"}
modules = (here/"modules.txt").read_text().splitlines()
paths = [Path(*name.split(".")).with_suffix(".lean") for name in modules]
if len(set(paths)) != len(paths) or set(paths) != {p.relative_to(here) for p in here.rglob("*.lean")}:
    raise RuntimeError("The module list differs from the source tree")
support = ["FranklGraph","GraphLinear","GraphTransversal","GraphQuartic"]
sources = [(here.parent,Path(m+".lean")) for m in support] + [(here,p) for p in paths]
with tempfile.TemporaryDirectory(prefix="frankl-four-") as tmp:
    env = dict(os.environ)
    env["LEAN_PATH"] = tmp
    count=0
    for i,(root,path) in enumerate(sources,1):
        print(f"[{i}/{len(sources)}] {path}", flush=True)
        obj=(Path(tmp)/path).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True,parents=True)
        cmd = driver + ["lake","env","lean","-j2","-M","11000","-DautoImplicit=false",
                        "-DrelaxedAutoImplicit=false","-DwarningAsError=true",
                        "--root="+str(root),"-o",str(obj),str(root/path)]
        run=subprocess.run(cmd, env=env, cwd=project, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        print(run.stdout, end="",flush=True)
        run.check_returncode()
        reports=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",run.stdout)
        if len(reports)!=(root/path).read_text().count("#print axioms"):
            raise RuntimeError(f"Missing axiom report in {path}")
        for names in reports:
            unexpected={s.strip() for s in names.split(",") if s.strip()}-allowed
            if unexpected:
                raise RuntimeError(f"Unexpected axioms in {path}: {unexpected}")
        count+=len(reports)
print(f"OK. {len(sources)} modules including shared support. {count} axiom reports.")
