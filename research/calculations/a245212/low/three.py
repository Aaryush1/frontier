"""Finite cross-checks of the local 3-adic identities and fourth-power threshold."""
from math import isqrt
from fractions import Fraction
from check import local

def v3(x):
    out=0
    while x%3==0:
        x//=3
        out+=1
    return out

primes=[i for i in range(3,201,2) if all(i%j for j in range(2,isqrt(i)+1))]
for p in primes:
    for e in range(1,81):
        f,s=local(p,e)
        if p==3:
            assert v3(s)==v3(f)==0
        elif p%3==1:
            assert v3(s)==v3(e+1)
            assert v3(f)>=v3(e+1)+v3(e+2)
        elif e%2:
            assert v3(s)==v3(e+1)+v3(p+1)
            assert v3(f)==v3(e+1)
        else:
            assert v3(s)==0 and v3(f)==v3(e+2)
print("Passed",len(primes)*80,"3-adic comparisons")
X=Y=Fraction(1)
for k,p in enumerate(primes[1:15],1):
    f,s=local(p,4)
    X*=Fraction(f,5*p**4)
    Y*=Fraction(s,5*p**4)
    if k%2==0:
        assert (X+Y<2) == (k<14)
        print(k,p,float(X+Y))
