"""Validate that Lean reported the expected dependencies for every named target."""
from pathlib import Path
import re
import sys

here=Path(__file__).resolve().parent
log=Path(sys.argv[1] if len(sys.argv)>1 else here/'FranklStar.log').read_text()
src=Path(sys.argv[2] if len(sys.argv)>2 else here/'FranklStar.lean').read_text()
names=re.findall(r'^#print axioms (\S+)$',src,re.M)
if len(names) != len(set(names)) or not ({'FranklDescent.reduce_failure', 'FranklDescent.DominantFailure.joint_six'} & set(names)):
    raise ValueError('Missing main report or duplicate target')
dep={name: {x.strip() for x in deps.split(',')} for name,deps in
     re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)}
if set(dep)!=set(names):
    raise ValueError(f'Unexpected targets or missing reports: {set(names)^set(dep)}')
for name,axes in dep.items():
    if not axes <= {'propext','Classical.choice','Quot.sound'}:
        raise ValueError(f'Unexpected dependency for {name}: {axes}')
if 'error:' in log or 'warning:' in log or 'sorryAx' in log:
    raise ValueError('Unexpected diagnostic')
print(f'Accepted {len(names)} axiom reports.')
