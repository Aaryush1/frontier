"""Check complete-log status, exact 68-bit cross-check and search bounds."""
from pathlib import Path
import re
from math import prod

def verify(name, bits):
    text=Path(name+'.log').read_text()
    assert text.startswith(f'bits={bits} r=1..39 a=0..{bits} ')
    assert text.endswith('Remaining support impossible from odd primorial.\n')
    assert not Path(name+'.cuts').read_text() and 'HIT' not in text
    rows=[]
    for line in text.splitlines():
        if ' done ' not in line: continue
        d={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',line)}
        assert d['hits']==d['cuts']==0
        assert d['r']==len(rows)+1
        rows.append(tuple(d[k] for k in ('r','cum_patterns','nodes','last')))
    ps=[p for p in range(3,300,2) if all(p%q for q in range(2,p))]
    assert prod(ps[:len(rows)]) <= (1<<bits) < prod(ps[:len(rows)+1])
    print(name, 'last complete summary', rows[-1])
    return rows

assert verify('b68',68)==verify('f68',68)
verify('f80',80)
