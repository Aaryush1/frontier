"""Validate the expected Lean reports and declarations."""
from pathlib import Path
import re
import sys

required = {
    'FranklDimension': 'FranklDimension.maximal_half',
    'PriceEntropy': 'FranklPrice.pricedGrowth',
    'FranklSeven': 'FranklSeven.maximal_seven',
    'FranklEight': 'FranklEight.maximal_eight',
}


def audit(output, source):
    log = output.read_text()
    targets = re.findall(r'^#print axioms (\S+)$', source.read_text(), re.M)
    if len(targets) != len(set(targets)) or required[source.stem] not in targets:
        raise ValueError('Missing main report or duplicate target')
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log)
    free = re.findall(r"'([^']+)' does not depend on any axioms", log)
    if source.stem == "FranklEight" and sorted(free) != [
        "FranklEight.Long.good", "FranklEight.Medium.good", "FranklEight.Short.good"
    ]:
        raise ValueError("Expected three assumption-free integer checks")
    reports.extend((name, '') for name in free)
    if sorted(targets) != sorted(name for name, _ in reports):
        raise ValueError(f'Unexpected targets or missing reports in {output}')
    for name, deps in reports:
        axes = {x.strip() for x in deps.split(',') if x.strip()}
        if not axes <= {'propext', 'Classical.choice', 'Quot.sound'}:
            raise ValueError(f'Unexpected dependency for {name}: {axes}')
    if 'error:' in log or 'warning:' in log or 'sorryAx' in log:
        raise ValueError('Unexpected diagnostic')
    print(f'Accepted {len(targets)} axiom reports for {source.name}.')


if __name__ == '__main__':
    if len(sys.argv) == 1:
        here = Path(__file__).resolve().parent
        for module in ('FranklEight',):
            audit(here / (module + '.log'), here / (module + '.lean'))
    elif len(sys.argv) == 3:
        audit(Path(sys.argv[1]), Path(sys.argv[2]))
    else:
        raise SystemExit('Usage: python3 audit.py [FILE.log FILE.lean]')
