"""Construct an illustrative relaxed sequence. This is NOT the actual greedy continuation."""
from heapq import heappush, heappop
from itertools import count
from math import gcd, prod
from trans import run
from functools import lru_cache

@lru_cache(maxsize=None)
def fac(n):
    p, f = 2, set()
    while p*p <= n:
        while n%p==0:
            n //= p
            f.add(p)
        p+=1
    if n>1:
        f.add(n)
    return frozenset(f)

def prime_iter():
    for n in count(2):
        if fac(n)=={n}:
            yield n

def requests():
    items=[]
    for n in count(2):
        U=fac(n)
        if 3 in U or prod(U)!=n: continue
        p, r = spare(U)
        items += [(U,r,frozenset({p})),(frozenset({p}),r,U)]
        yield from items

def spare(U):
    g = (x for x in prime_iter() if x!=3 and x not in U)
    return next(g),next(g)

def construct(blocks):
    a = [1,2]+[z[5] for z in run(27)]
    assert a[-2:]==[30,45]
    used=set(a)
    heaps={}
    def least(S):
        if S not in heaps: heaps[S]=[prod(S)],{prod(S)}
        h,seen=heaps[S]
        while h[0] in used:
            x=heappop(h)
            for p in S:
                if x*p not in seen:
                    seen.add(x*p)
                    heappush(h,x*p)
        return h[0]
    def labels(A,r,T):
        return [A,A|{r},T|{3,r},T|{3}]
    def add(A,r,T):
        for S in labels(A,r,T):
            x=least(S)
            a.append(x)
            used.add(x)
    def pick(q,M):
        for d in range((q-1)//3,max(1,q//1000),-1):
            if gcd(d,M)==1 and prod(fac(d))==d and 3*d not in used and 6*d not in used:
                return fac(d)
    fresh=(x for x in prime_iter() if x>17)
    pending=requests()
    task=next(pending)
    q=next(fresh); count_req=fallback=0; old=17
    for i in range(blocks):
        A,r,T=task
        D=pick(q,6*prod(A)) or pick(q,6)
        if D is None:
            fallback+=1
            D=frozenset({old})
        add(frozenset({q}),2,D)
        assert a[-4:-2]==[q,2*q]
        old,q=q,next(fresh)
        if max(A|T|{r})<q and not (D&A) and all(least(S)<q for S in labels(*task)):
            add(*task)
            count_req+=1
            task=next(pending)
    assert len(a)==len(used)
    assert 27 not in used
    prev=frozenset(); R=frozenset(); F=frozenset()
    known=set()
    g=prime_iter(); frontier=next(g)
    last_fail=-1
    for i,x in enumerate(a):
        S=fac(x)
        assert R<=S and not F&S
        if i>=27:
            assert not (R<={3} and 3 not in F)
            if x//prod(R)>=frontier and x!=frontier:
                last_fail=i
        known.update(S)
        while frontier in known: frontier=next(g)
        F,R=R,S-prev
        prev=S
    print('terms',len(a),'buffers',blocks,'tasks',count_req,'fallback',fallback,
          'last multiplier violation',last_fail,'first 43',a[:43])

if __name__=='__main__':
    construct(1500)
