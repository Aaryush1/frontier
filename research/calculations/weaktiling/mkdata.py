"""Finite weak tiling and obstruction data, for independent checking in Lean.

The mask and fractional row weights are from Pietro Bogani and Codex
(GPT-6.2 Astra), Weak Tiling Problem 4.2. The finite incompatibility and
forced period argument, including all row certificates, are separate.
"""
from math import gcd
from collections import Counter
from pathlib import Path

# Explicit masks and fractional covering, given here in CRT coordinates.
# https://github.com/pietrobogani/solved-conjectures/tree/f96d7c6719f856284ad7bd7c1bd72df1f64bcf31/results/weak-tiling-4-2
A=[2*j for j in range(900) if j%4<2 and j%9<3 and j%5==0]
B=[2*j+1 for j in range(900) if j%2==0 and j%3==0 and j%25<5]
W=sorted(A+B)
assert len(W)==60 and len(set(W))==60
C=dict(zip([1,2,3,4,9,15,30,60,75,90,900], [10,10,8,10,8,12,45,45,12,60,240]))
weights=[C.get(gcd(i//2,900),0) if not i%2 else 0 for i in range(1800)]
assert weights[0]==240
for n in range(1800): assert sum(weights[(n-w)%1800] for w in W)==240

# An occupied pair at positive distance d is impossible if the interval
# between two sites has length d. This starts the incompatibility closure.
level={}
payload={}
needs={}
for i,b in enumerate(W):
    for j,a in enumerate(W[:i]):
        d=b-a
        level[d]=1
        payload[d]=60*i+j
        needs[d]=set()
N=3600
offset=4096
# If d separates two occupied points at 0 and d, covering the row x forces
# an occupied point at x-w for some w. Rule out each such position by a
# previously blocked separation with one of 0 and d.
for k in range(2,5):
    bits=sum((1<<(offset-d))+(1<<(offset+d)) for d in level)
    next_rows={}
    for d in range(1,N):
        if d in level:continue
        mask=bits | (bits<<d)
        poss=mask
        for w in W:
            poss &= mask<<w
            if not poss:break
        if not poss:continue
        x=(poss & -poss).bit_length()-1-offset
        def chosen(w):
            return min([abs(x-w),abs(x-w-d)],key=lambda u:level.get(u,100))
        deps=set(chosen(w) for w in W)
        assert all(level.get(u,100)<k for u in deps)
        next_rows[d]=x,deps
    for d,(x,deps) in next_rows.items():
        level[d]=k
        payload[d]=x+offset
        needs[d]=deps
forced=set()
for x,delta in [(1801,1800),(-47,-1800)]:
    assert x-delta in W
    for w in W:
        if x-w!=delta:
            d=abs(x-w)
            assert d in level
            forced.add(d)
while True:
    nxt=forced.union(*(needs[d] for d in forced))
    if nxt==forced:break
    forced=nxt
print('levels', Counter(level[d] for d in forced))
print('max distance',max(forced),'max payload',max(payload[d] for d in forced))
table=[(8*payload[d]+level[d]) if d in forced else 0 for d in range(N)]
q=[17,5,26,26,23,26,8,14,26]
assert all(sum(q[(j+w)%9] for w in W)%27==0 for j in range(9))
assert sum(q[j%9] for j in range(1800))%27==18

def pack(items,width):
    assert all(0<=x<1<<width for x in items)
    return hex(sum(x<<(width*i) for i,x in enumerate(items)))

with open('Data.part','w') as f:
    print('namespace Fractional\n',file=f)
    for name,items,width in [('siteData',W,16),('weightData',weights,8),('dualData',q,8),('certData',table,16)]:
        print(f'def {name} : ℕ := {pack(items,width)}\n',file=f)
    print('end Fractional',file=f)
