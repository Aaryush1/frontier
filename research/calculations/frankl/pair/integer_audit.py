"""Independent integer audit of the local certificate tables.

No solver or Lean installation is required. The input consists of the
literal certificates in the standalone Lean source.
"""
from ast import literal_eval
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import re

source=(Path(__file__).resolve().parent/'FranklPair.lean').read_text()
perms=list(permutations(range(3)))
maps=list(product(range(3),repeat=3))
def orbit(f,g):
    def label(a,b,p,q):
        return ''.join(str(p.index(a[q[i]])) for i in range(3))+''.join(
            str(q.index(b[p[i]])) for i in range(3))
    return min(label(a,b,p,q) for a,b in ((f,g),(g,f)) for p,q in product(perms,repeat=2))
reps={orbit(f,g) for f,g in product(maps,repeat=2)}
listed=set(re.findall(r'^lemma leaf6(\d{6})\b',source,re.M))
assert listed==reps and len(reps)==16
print(f'Owner assignments: {len(maps)**2}, representatives: {len(reps)}.')

leaf_re=re.compile(r'^lemma leaf(\d+) .*?Counts (\d+) (\d+) (\d+) c\)(.*?)(?=^#print|^lemma|^end )',re.M|re.S)
certificate_re=re.compile(r'exact contradiction h (\[.*?\]) ⟨[^⟩]+⟩\s*(\[.*?\]) \(by decide \+kernel\)',re.S)
entry_re=re.compile(r'\((\d+),\.([dau]) (\d+)(?: (\d+))?\)')
counts=Counter()
rows=Counter()
moves=Counter()
for name,N,P,Q,body in leaf_re.findall(source):
    n,p,q=map(int,(N,P,Q))
    assert p|q==(1<<n)-1
    certs=certificate_re.findall(body)
    assert certs
    if n==6:
        f,g=[tuple(map(int,x)) for x in [name[1:4],name[4:]]]
        required={(7|(8<<i),v)for i,v in enumerate(f)}|{(56|(1<<i),v+3)for i,v in enumerate(g)}
    for literal,expr in certs:
        blocked=set(literal_eval(literal))
        if n==6:assert required<=blocked
        assert all(s.bit_count()==4 and s>>i&1 and all(x&s!=1<<i for x in (p,q))for s,i in blocked)
        signature=[0]*(1<<n)
        deficit=0
        entries=entry_re.findall(expr)
        assert len(entries)==expr.count('(')
        for weight,kind,index,arg in entries:
            w,x=int(weight),int(index)
            assert w>0
            moves[n,kind]+=1
            if kind=='d':
                assert x<n
                deficit+=w
                for m in range(1<<n):
                    signature[m]+=w*(1-2*(m>>x&1))
            else:
                y=int(arg)
                signature[x]-=w
                signature[x|y]+=w
                if kind=='a':
                    assert y in (p,q,p|q)
                else:
                    signature[y]-=w
                    signature[p|q]+=w
        assert deficit>0
        valid=[m for m in range(1<<n) if all(m&s!=1<<i for s,i in blocked)]
        assert max(signature[m]for m in valid)<=0
        counts[n]+=1
        rows[n]+=len(valid)
assert source.count('exact contradiction h')==sum(counts.values())
for n in sorted(counts):
    print(f'Window size {n}: {counts[n]} certificates, {rows[n]} legal trace checks, '
          f'{moves[n,"d"]} deficit terms, {moves[n,"a"]} injections, {moves[n,"u"]} joins.')
print(f'Accepted {sum(counts.values())} integer certificates.')
