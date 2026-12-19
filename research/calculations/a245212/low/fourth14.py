"""Exact branch-and-bound for the odd case with 14 distinct fourth powers."""
from math import isqrt
from check import local

def prime(i): return all(i%j for j in range(2,isqrt(i)+1))
primes=[i for i in range(5,202,2) if prime(i)]
terms=[(*local(p,4),5*p**4) for p in primes]
K=14
def test(indices):
    f=s=u=1
    for i in indices:
        a,b,c=terms[i]
        f*=a
        s*=b
        u*=c
    return f+s-2*u
# If p14 >= 200 then the first 13 smallest possible primes, even
# appending the nonprime 200, yield a combined ratio below 2.
a,b=local(200,4)
terms.append((a,b,5*200**4))
assert test([*range(13), -1])<0
terms.pop()
nodes=checks=0
def walk(prefix,lo):
    global nodes,checks
    nodes+=1
    if nodes>100000:
        raise RuntimeError("work limit")
    rem=K-len(prefix)
    for i in range(lo,len(terms)-rem+1):
        checks+=1
        h=test([*prefix,*range(i,i+rem)])
        if h<0: break
        if h==0:
            raise AssertionError([primes[j] for j in [*prefix,*range(i,i+rem)]])
        if rem>1:
            walk(prefix+[i],i+1)
walk([],0)
print("No solutions for k=14. Visited",nodes,"prefixes and tested",checks,"bounds.")
