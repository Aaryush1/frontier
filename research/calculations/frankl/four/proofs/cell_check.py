"""Exact independent verification for the four-coordinate fibre inequalities.
Represent each family by a membership truth table with its top bit set.
All scores are integer multiples of 1/3600. No LP or external imports.
"""
from itertools import combinations
from collections import Counter

if not __debug__:raise RuntimeError("Run without -O to enable every check.")
S = 3600
assert S%1800==S%720==S%144==0
TABLE = {
    (0,1):(150,450,0,0),
    (0,2):(0,675,0,0),
    (0,3):(675,0,0,0),
    (0,4):(450,0,0,0),
    (1,1):(0,0,0,0),
    (1,2):(0,0,0,0),
    (1,3):(0,0,0,0),
    (2,1):(0,675,0,675),
    (2,2):(0,0,0,1350),
}

def score(rows, kind, k, detail=False, table=TABLE):
    pts = [1,2,4,8]
    lights = (1<<k)-1
    sub = 8 if kind else 0
    guard = 4 if kind==2 else 0
    if kind==1 and any(r!=15 and r&8 for r in rows):return
    if kind==2 and any(r&8 and not r&4 for r in rows):return
    root = sum(p for p in pts if not any(r!=15 and r&p for r in rows))
    lost = sum(p for p in pts if any(not r&p for r in rows))
    if any(any((r|p) not in rows for r in rows) for p in pts if p&lights and not p&root): return
    b=lost.bit_count()
    a=root.bit_count()
    enabled = bool(a and lights&lost and b>=2)
    n=3 if (b,a)==(4,2) else 2**max(0,b-a)
    d=int(bool(lost&sub))
    u=int(bool(root&sub))
    total=0
    entries=[]
    for p in pts:
        r=int(bool(root&p))
        t=int((15^p) in rows)
        deficit=sum(not (p&i) and (i|p) not in rows for i in rows)
        locks=sum(bool(p&i) and (i^p) not in rows for i in rows)
        toggles=sum(not (p&i) and (i|p) in rows for i in rows)
        assert deficit-locks==len(rows)-2*sum(bool(p&i) for i in rows)
        charge=weight=adj=0
        if p&lights:
            weight=2400
            charge=1200*deficit
            adj+=2700*((1+r)*t-toggles)
            c=0
        elif p&sub:
            if kind==2:
                weight=2160
                charge=2160*min(deficit, [0,5,3,2,1][a]) if a else 0
            c=2
        else:
            weight=3600
            if r and enabled:
                if a==1:cap=(b-1)*S-1440*d
                else:
                    m=S*b-1440*d-2160*u*n
                    assert m%(a-u)==0
                    cap=m//(a-u)
                charge=min(S*deficit,cap)
            c=3 if p&guard else 1
        adj += table[kind,k][c]*(deficit-locks)
        balance=(r*charge-(1-t)*weight*int(bool(p&lost))) if enabled else 0
        total+=balance+adj
        entries.append((p,r,t,deficit,locks,toggles,balance,adj))
    return (total,entries) if detail else total

def all_families():
    for mask in range(1<<15):
        F={j for j in range(15) if mask>>j&1}|{15}
        closed=all((a|b) in F for a,b in combinations(F,2))
        yield F,closed

def main():
    raw=Counter()
    valid=Counter()
    hits=Counter()
    bad=Counter()
    loose=Counter()
    loose_ex={}
    total=0
    for F,closed in all_families():
        total+=closed
        for case in TABLE:
            s=score(F,*case)
            if s is None:continue
            raw[case]+=1
            if closed:
                valid[case]+=1
                if s==0:hits[case]+=1
                if s>0:bad[case]+=1;print("VIOLATION",case,sorted(F),s)
            elif s>0:
                loose[case]+=1
                loose_ex.setdefault(case,(sorted(F),s))
    print('all closed',total,'valid',sum(valid.values()),'ties',sum(hits.values()),'bad',sum(bad.values()))
    print('kind lights all valid ties failures omitting closure example')
    for i,k in TABLE:
        case=(i,k)
        print(i,k,raw[case],valid[case],hits[case],loose[case],loose_ex.get(case))
    assert not bad
if __name__=='__main__':main()
