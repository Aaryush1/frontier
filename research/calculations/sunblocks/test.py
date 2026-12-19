from math import comb
from sympy import isprime,legendre_symbol
for w,x,a,b in [(1,-4,20,17),(-1,-16,42,37)]:
 s=z=0
 arr=[]
 for n in range(1,602):
  j=n-1
  u=w**j*sum(comb(j,2*k)**2 *comb(2*k,k)**2*x**k for k in range(j//2+1))
  s+=u
  z+=(a*j+b)*u
  if n<=12: arr.append((s,z//n))
  assert z%n==0,(n,z%n)
  if isprime(n):
   if w==1 and n>2:
    assert (z//n - 10*legendre_symbol(-1,n) - 7)%n==0
   elif w==-1 and n!=7:
    assert (z//n - 21*legendre_symbol(n,7) - 16)%n==0
   if (w==1 and n%20 in (11,13,17,19)) or (w==-1 and n%7 in (3,5,6)):
    assert s%n**2==0
 print(w,arr)
