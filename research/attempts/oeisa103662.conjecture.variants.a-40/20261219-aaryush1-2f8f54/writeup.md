# What decimal suffixes can tell us

The question is whether some integer $b>1$ has no zero anywhere in $b^{40}$. I obtain necessary conditions, a counting bound and a finite exclusion. The unrestricted question remains open.

## A necessary condition

The attached Lean file proves that a valid base must be even, prime to 5, and satisfy
$$b^{40}\equiv 2^{40}\pmod{25\cdot 2^{40}}.$$
The theorem uses the upstream predicate directly. It compiled locally with Lean and only the standard axioms. The rest of this writeup is informal.

Indeed, units modulo 100 give the ending 01. Multiples of 10 end in zero. An odd multiple of 5 gives residue 1 modulo 16 and 0 modulo 625, hence ending 0625. These zero digits lie inside the number since $b^{40}\ge 2^{40}$. The remaining bases have $b^{40}$ divisible by $2^{40}$ and congruent to 1 modulo 25, just like $2^{40}$.

## Exact distribution of suffixes

Take $k\ge 45$ and choose a base uniformly modulo $10^k$. Condition on $5\nmid b$ and $v_2(b)=r$ with $1\le r<k$. Put $m=\min(k,40r+5)$. Then $b^{40}$ is uniform among residues satisfying
$$N\equiv 2^{40r}\pmod{2^m},\qquad N\equiv1\pmod{25}.$$

To see this, use the Chinese remainder theorem. The two local inputs are independent. On the 5 side the 40th powers of units are exactly the residues 1 modulo 25. To lift an odd-prime root $x$ from precision $5^j$ to $5^{j+1}$ starting at $j=2$, add $d5^{j-1}$. This changes the power by $8dx^{39}5^j$ modulo $5^{j+1}$, allowing all five choices. The quadratic coefficient 780 is divisible by 5 and terms of degree at least three vanish at this precision.

On the 2 side write $b=2^r u$. If $40r\ge k$ the output is zero locally. Otherwise $u$ is uniform among odd units modulo $2^{k-40r}$. Odd 40th powers are 1 modulo 32 by repeated squaring starting from $u^2\equiv1\pmod8$. Every such residue occurs. At precision $2^j$ for $j\ge5$, adding $d2^{j-3}$ changes the power by $5du^{39}2^j$ modulo $2^{j+1}$. The quadratic term has valuation at least $2j-4$ and higher terms at least $3(j-3)$. This lifts both choices. Both power maps on unit groups have constant fiber size on their images since they are homomorphisms.

In particular the final 45 digits of $674^{40}$ are
`318375192737747534689232168121396371837157376`.
Any string prepended to those digits preserves both congruences for $r=1$. Thus every such string occurs as a suffix of a fortieth power, allowing arbitrarily many consecutive nonzero final digits. The base may change with the string and earlier digits may contain zeros.

## Counting all valuation classes

For a fixed residue modulo $2^m$, there are at most $C M^{m/8}$ zeroless words of length $m$ in this residue, with $M=191918$ and absolute $C$. Read from the right in groups of eight. After fixing $s$ digits, the next eight must be in a specified class modulo 256, by subtracting the low digits and dividing by $2^s$ since $5^s$ is odd. Bound any leftover group by $9^7$. The following counts all eight-digit possibilities by appending one digit to the right. At each step multiplication by ten doubles the available power-of-two modulus.

```python
f = [1]
for _ in range(8):
    g = [0] * (2 * len(f))
    for a, count in enumerate(f):
        for d in range(1, 10):
            g[(10*a+d) % len(g)] += count
    f = g
M = max(f)
assert M == 191918
assert M**5 * 2**40 < 2 * 9**40
```

There are $10^k/(25\cdot2^m)$ possible outputs in the conditional distribution. At most $C M^{m/8}9^{k-m}$ are zeroless. Hence the conditional probability is bounded by
$$25 C(9/10)^k A^m,\qquad A=2M^{1/8}/9.$$
Here $A>1$ and $A^{40}<2$ by the integer check above. Since $m\le40r+5$ and the probability of the input class is at most $2^{-r}$, summing gives a convergent geometric factor independent of $k$. Multiples of $2^k$ account for at most $5^k$ additional classes modulo $10^k$. Odd bases and multiples of 5 always fail by the low-digit test. Thus only $O(9^k)$ residue classes of bases can pass this test.

For $X$ large choose $k=\lceil\log_{10}(X+1)\rceil$. Bases up to $X$ are distinct modulo $10^k$. The bases with fewer than $k$ digits in the power contribute at most $10^{k/40}$ more. Consequently at most $O(X^{\log_{10}9})$ bases up to $X$ can have a zeroless fortieth power. This estimate still allows infinitely many.

## Finite check

Among 40,000,000 eligible even bases coprime to 5 from 2 through 100,000,000 inclusive, I found no counterexample. The following exact C++17 search uses a 16-digit filter with 128-bit intermediates. Base 2 bypasses the filter because its power has fewer than 16 digits. Every other candidate has enough digits. The filter passes 9,930,064 bases including 2 for the full GMP calculation.

Compile on 64-bit Linux with `g++ -std=c++17 -O3 search.cpp -lgmp -o search` and run `./search 100000000`.

```cpp
#include <gmp.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
using U = uint64_t;
U sq(U x) { return (__uint128_t)x*x%10000000000000000ULL; }
bool valid[10000];
int main(int argc,char** argv) {
 U n = argc>1?strtoull(argv[1],nullptr,10):100000000;
 if(n>10000000000ULL)return 2;
 for(int i=0;i<10000;i++) valid[i]=i%10&&i/10%10&&i/100%10&&i/1000;
 mpz_t z;mpz_init(z);
 U count=0,pass=0;
 char buf[512];
 for(U b=2;b<=n;b+=2){
  if(b%5==0)continue;
  count++;
  if(b>2){
   U a=sq(sq(b));
   U x=sq(sq(sq((__uint128_t)a*b%10000000000000000ULL)));
   if(!valid[x%10000]||!valid[x/10000%10000]||!valid[x/100000000%10000]||!valid[x/1000000000000ULL])continue;
  }
  pass++;
  mpz_ui_pow_ui(z,b,40);mpz_get_str(buf,10,z);
  if(!strchr(buf,'0'))printf("FOUND %lu %s\n",b,buf);
 }
 printf("n=%lu checked=%lu full=%lu\n",n,count,pass);
 mpz_clear(z);
}
```
