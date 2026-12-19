"""Propagate individualized cyclic phase domains for stretching the Amaru base.

Each input i in 1..n may choose one among c[k*i+d] for d in a selected
set of offsets, modulo m=1779. Blank at residue 0 is excluded. All old
labels stay available at their original residues. No fixed prefix and no
reflection symmetry are required.
"""
from verify import load,check
from math import gcd
from pathlib import Path
import json,sys,os
from collections import Counter
A,digest=load('../base.json'); m=len(A)
def inds(mask):
 while mask:
    low=mask&-mask
    yield low.bit_length()-1
    mask^=low

def bit_init(a,n):
    flags=[0]*7
    for i,c in enumerate(a[1:],1):
        if c>=0: flags[c]|=1<<i
    return flags

def propagate(n,D):
    # D[c] holds positions still capable of taking color c.
    active=(1<<(n+1))-2
    assigned=0
    old=[0]*7  # centered bits +/-i
    touched=[]
    for it in range(n+1):
        anyd,many=0,0
        for x in D:
            many|=anyd&x
            anyd|=x
        if anyd!=active:return None
        forced=active&~many&~assigned
        if not forced: return D
        touched.append(forced.bit_count())
        assigned|=forced
        for c,d in enumerate(D):
            new=forced&d
            if not new: continue
            b=old[c]|(new<<n)
            for i in inds(new): b|=1<<(n-i)
            blk=0
            for i in inds(new):
                blk|=(b<<i)|(b>>i)
                if i&1==0: blk|=1<<(n+i//2)
            old[c]=b
            D[c]&=~(blk>>n)
    raise AssertionError('propagation loop')

def expand(D,n):
    dom=[[]for _ in range(n+1)]
    for c,d in enumerate(D):
        for i in inds(d):dom[i].append(c)
    return dom

def phase(n,k,offsets,fallback=0):
    # Precompute mask for each delta* multiplier. Up to 35 offsets.
    d=[0]*7
    for i in range(1,n+1):
        r=i*k%m
        for s in offsets:
            v=A[(r+s)%m]
            if v>=0:d[v]|=1<<i
    return d

def sat(n,D,name,budget):
    sys.path.insert(0,'../repair/lib')
    from pysat.solvers import Solver
    dom=expand(D,n)
    vid=lambda x,c: 7*(x-1)+c+1
    # Only non-singletons can occur in an added clause after propagation.
    varmask=(1<<(n+1))-2
    pinned=Counter()
    for i in range(1,n+1):
        if len(dom[i])==1:varmask^=1<<i; pinned[dom[i][0]]+=1
    with Solver(name=name) as s:
        for i in inds(varmask):
            s.add_clause([vid(i,c) for c in dom[i]])
        for c in range(7):
            # Distinct x,y,z except x=y. At least one must differ.
            for x in inds(D[c]):
                if x*2>n: break
                bx=bool((varmask>>x)&1)
                possible=D[c]&(D[c]>>x)&(-1<<x)
                for y in inds(possible):
                    z=x+y
                    if x==y and not bx: continue
                    lits=[]
                    if bx:lits.append(-vid(x,c))
                    if y!=x and varmask>>y&1:lits.append(-vid(y,c))
                    if varmask>>z&1:lits.append(-vid(z,c))
                    s.add_clause(lits)
        s.conf_budget(budget)
        ok=s.solve_limited()
        if ok:
            chosen={lit for lit in s.get_model()if lit>0}
            out=[-1]+[next(c for c in dom[i]if len(dom[i])==1 or vid(i,c)in chosen)for i in range(1,n+1)]
            assert check(out)['valid']
            Path('transfer-witness.json').write_text(json.dumps({'colors':out[1:]})+'\n')
        return ok,s.accum_stats()

if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else m
    for width in [2,3,4]:
        stats=Counter(); survivors=[]
        for k in range(1,m):
            if gcd(k,m)!=1:continue
            offsets=[i*k for i in range(-1,width-1)]
            D=propagate(n,phase(n,k,offsets))
            if D is None:stats['conflict']+=1;continue
            excess=sum(v.bit_count()for v in D)-n
            stats['survive']+=1;survivors.append((excess,k))
        print(n,width,stats,sorted(survivors)[:16],flush=True)
