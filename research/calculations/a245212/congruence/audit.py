"""Integer cross-checks of A245212 reduction and DFS interval algebra."""
from math import prod

# Compute unscaled a(n)-sigma(n) directly, using independent divisor sieves.
N=100000
tau=[0]*(N+1)
sig=[0]*(N+1)
F=[0]*(N+1)
for d in range(1,N+1):
    for j in range(d,N+1,d):
        tau[j]+=1
        sig[j]+=d
for d in range(1,N+1):
    for j in range(d,N+1,d):
        F[j]+=d*tau[d]
for n in range(1,N+1):
    a=(n&-n).bit_length()-1
    m=n>>a
    c,d=(a<<(a+1))+1,(2<<(a))-1
    assert 2*n*tau[n]-F[n]-sig[n] == (c+d)*m*tau[m]-c*F[m]-d*sig[m]
    assert (2*n*tau[n]==F[n]+sig[n])==(m==1)
print('Direct divisor-sieve cross-check through',N,'passed.')

# Test DFS bounds for arbitrary synthetic tails by choosing A to give equality.
from random import Random
R=Random(245212)
for _ in range(12000):
    k=R.randint(1,8)
    ps=sorted(R.sample([3,5,7,11,13,17,19,23,29,31,37,41],k))
    es=[R.randint(1,11) for _ in ps]
    l=prod(e+1 for e in es)
    Q=sum((l//(e+1))*e for e in es)
    M=prod((e+1)*p**e for p,e in zip(ps,es))
    F0=prod(sum((j+1)*p**j for j in range(e+1)) for p,e in zip(ps,es))
    S0=prod(sum(p**j for j in range(e+1)) for p,e in zip(ps,es))
    u,v=R.randint(1,9),R.randint(1,9)
    A,C,D=u*F0+v*S0,u*M,v*M
    K=(A-C)*l-D
    H=C*(l-l//(es[0]+1))+D
    p=ps[0]
    assert K>0
    assert p<=k+(C*Q+D*k)//K
    if k>1:
        assert p>H//K
    else:
        assert p==(H+K-1)//K
        assert ((p-1)*D-C)%p**es[0]==0
print('12000 synthetic integer DFS tails passed.')
# 25 smallest odd primes exceed the budget, and the exponent sum is at most 75.
assert prod([3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101])>2**120
assert 3**76>2**120
assert (120*24)*100**24 < 24**24 * 2**61
print('Unsigned-long bounds passed for 64-bit builds up to 120 bits.')
