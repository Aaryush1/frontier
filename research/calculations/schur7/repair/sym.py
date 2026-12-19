from inspectbase import *
from itertools import combinations
from pathlib import Path
from pysat.solvers import Solver
import time
def bits(mask):
 while mask:
    t=mask&-mask
    yield t.bit_length()-1
    mask^=t
def flip(i,P):return min(i,P-i)
def fixed_domain(P,fixed,allowed=None,verbose=False):
 M=P//2
 aff=(1<<(M+1))-2
 am=(1<<P)-2
 on=[0]*7
 todo=[0]*7
 off=[0]*7
 if allowed:
    for i in range(1,M+1):
        for c in range(7):
            if c not in allowed[i]:off[c]|=1<<i
 for i,c in fixed.items(): todo[c]|=(1<<i)|(1<<(P-i))
 while True:
    for c in range(7):
        todo[c] &= ~on[c]
        if todo[c]:
            on[c] |= todo[c]
            cur=on[c]
            for i in bits(todo[c] & aff):
                off[c] |= (cur << i)|(cur >> i)|(cur << (P-i))|(cur >> (P-i))
                if i%2==0:off[c]|=1<<(i//2)
                if (P-i)%2==0:off[c]|=1<<((P-i)//2)
            off[c]&=aff
            if on[c]&off[c]:return None
    banned=aff
    for m in off:banned&=m
    if banned: return None
    change=False
    for c in range(7):
        unique=aff&~(off[c]|on[c])
        for b in range(7):
            if c!=b:unique&=off[b]
        todo[c]=0
        if unique:
            for j in bits(unique):todo[c]|=(1<<j)|(1<<(P-j))
            change=True
    if not change:break
 occupied=0
 for t in on:occupied|=t
 ans=[[]for i in range(M+1)]
 for c in range(7):
    for i in bits((on[c]|(~occupied&~off[c]))&aff):
        ans[i].append(c)
 return ans
def solve(P,dom,name='cadical195',limit=50000,verbose=False,seed=C):
 M=P//2
 with Solver(name=name) as s:
    sz={}
    neg={}
    goals=[]
    phase=[]
    var=0
    for i in range(1,M+1):
        labels=[]
        for c in dom[i]:
            var+=1;sz[i,c]=var;neg[var]=(i,c);labels.append(var);phase.append(var if seed[i]==c else -var)
        s.add_clause(labels)
        for a,b in combinations(labels,2):s.add_clause([-a,-b])
    for c in range(7):
        xs=[i for i in range(1,M+1) if (i,c)in sz]
        for m,i in enumerate(xs):
            if len(dom[i])==1: pass
            for j in xs[m:]:
                k=flip(i+j,P)
                if k<j:break
                if (k,c)in sz:s.add_clause([-sz[i,c],-sz[j,c],-sz[k,c]])
    s.set_phases(phase)
    s.conf_budget(limit)
    if verbose: print('vars/clauses',s.nof_vars(),s.nof_clauses(),flush=True)
    t=time.monotonic()
    z=s.solve_limited()
    if verbose:print('sat',z,s.accum_stats(),'time',round(time.monotonic()-t,2),flush=True)
    if z:
        r=[-1]*P
        for lit in s.get_model():
            if lit>0:
                i,c=neg[lit];r[i]=r[P-i]=c
        assert len(conflicts(r))==0
        return r
    return z
def emit(P,r):
 fn=f'cand{P}.json'
 assert all(0<=x<=6 for x in r[1:]) and len(r)==P
 Path(fn).write_text(json.dumps({'colors':r[1:]}))
 print('FOUND',P-1,fn,flush=True)
if __name__=='__main__':
 for P in range(1780,1804):
    if P%3==0:continue
    summary=[]
    for k in [1,10,20,40,60,80,90,100,110,120,140,155,170,180,190,200,240,270,300,400,500,540]:
        d=fixed_domain(P,{i:C[i] for i in range(1,k+1)})
        if d is None: break
        summary.append((k,sum(len(t)>1 for t in d)))
    print(P,summary[-5:],flush=True)
    if summary:
      for k,count in summary[::-1]:
        d=fixed_domain(P,{i:C[i] for i in range(1,k+1)})
        print('trying',k,count,end=' ',flush=True)
        r=solve(P,d,limit=3000,verbose=True)
        if r: emit(P,r);raise SystemExit
        if r==None:break
