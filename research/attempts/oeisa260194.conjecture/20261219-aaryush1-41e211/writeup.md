# A reset at a nonzero residue

Write $D_i=a(i+1)-a(i)$, with the indexing in the problem. I show that **if the jumps are bounded, the word $(73,1,2)$ occurs infinitely often**. This strengthens a translation argument that forced a jump of at least 73. It leaves the unbounded case and the general conjecture open.

For $i\ge2$ the jumps are positive and divide both endpoint terms. For $i\ge4$ the state $(x,y,c)=(D_{i-2},D_{i-1},a(i))$ advances to $(y,d,c+d)$ with $d=\gcd(c,x+y)$. Consecutive positive jumps are coprime by induction from $D_2=D_3=1$.

Suppose all jumps are at most $B$, enlarging $B$ to at least 128. Call multiples of 73 exceptional and all other positive integers ordinary. Choose arbitrarily large $N$ divisible by every ordinary integer up to $2B$ and congruent to 35 modulo 73. This is possible by the Chinese remainder theorem. All jumps discussed near $N$ can be taken far enough into the sequence to have the required positive predecessors.

## No exceptional jump can end at certain offsets

Suppose an exceptional jump $m$ ends at $N-t$ with $3\le t\le 2m/3$. Write $u,v,m$ for the consecutive jumps ending there. Then $v$ is ordinary by coprimality. As $m$ divides $N-t$, the number $N-t-m-v$ is nonzero modulo 73. It is an endpoint of $u$, so $u$ too is ordinary.

Put $S=m+t$. Endpoint divisibility gives $v\mid S$ and $u\mid S+v$, since both divide $N$. Thus $u\mid S/v+1$ by coprimality. Also $m\mid u+v$.

* If $v=S$, then $u\le2$, so $m<u+v<2m$.
* If $v=1$, then $u+1\le S+2<2m$, forcing $u=m-1$. But $m-1<S+1<2(m-1)$.
* Otherwise $2\le v\le S/2$. Expanding $(v-2)(S-2v)\ge0$ gives $u+v\le1+S/v+v\le3+S/2\le3+5m/6<m$.

All three cases are impossible, since $m\ge73$.

## The sequence reaches N

A strict crossing by a jump $m$ starting at $N-r$ would require $0<r<m$. Then $m$ is exceptional, since otherwise it divides $N$ and hence $r$. Let $x,y$ immediately precede $m$. Both are ordinary, since $y$ is coprime to $m$ and $x$ divides $N-r-y$, nonzero modulo 73. Thus $y\mid r$ and $x\mid r+y$, so $x\mid r/y+1$. Consequently
$$m\le x+y\le r/y+1+y\le r+2,$$
using $(y-1)(r/y-1)\ge0$. But $r\equiv35\pmod{73}$ and $73\mid m$. This rules out strict crossings. The sequence grows without bound and therefore reaches $N$.

## The incoming state is small

Let $w,x,y$ be the last three jumps to $N$. Then $y$ is ordinary and $y\mid x+w$.

If $x$ is exceptional, then $y\equiv35\pmod{73}$ and $w$ is ordinary. Thus $w\mid x+y$. Also $\gcd(w,y)=1$ because $y\mid x+w$ and $\gcd(w,x)=1$. Hence $wy\mid x+y+w$, so
$$w\le1+(x+1)/(y-1)\le1+(x+1)/34\le x/3.$$
Equality $y=x+w$ would give $w\mid 2x$, forcing $w\le2$, inconsistent with the residue of $y$. Thus $y\le(x+w)/2\le2x/3$, contradicting the offset result with $m=x,t=y$.

So $x$ is ordinary and divides $y$, forcing $x=1$. If $w$ is exceptional, $y+1\equiv35\pmod{73}$. Then $y\mid w+1$ and $y=w+1$ is impossible modulo 73. Thus $35\le y+1\le(w+3)/2\le2w/3$, again contradicting the offset result with $m=w,t=y+1$.

Now $w\mid1+y$ and $y\mid1+w$. For $y\ge4$ we have $y-1\le w\le y+1$ and $w>(y+1)/2$, forcing $w=y+1$ and $y\mid2$. Therefore $y\in\{1,2,3\}$.

## Replay

The computation below shows that each state $(1,y,N)$ reaches $(2,1,N+57)$ because the pair sums through this reset are at most 14 and divide $N$. From index 28 through the transition before index 104712801 the actual pair sums are ordinary and at most 128. Thus translation by $N$ preserves each of these gcd computations. This yields the state $(41,32,N+241160064)$. The last coordinate is divisible by 73, giving a jump of exactly 73. The following pair sum is 105, and $\gcd(241160064+73,105)=1$. Next the pair sum is 74 and $\gcd(241160064+74,74)=2$. Both sums divide $N$. This proves the claim since $N$ is arbitrarily large.

Compile with C++20 and assertions enabled. Each update adds at most 128 to a checked coordinate below 300 million, so signed 32-bit integers suffice.

```cpp
#include <cassert>
#include <numeric>
#include <cstdio>
int main() {
  for (int seed=1;seed<=3;++seed) {
    int x=1,y=seed,c=0;
    while(c<57) {
      assert(x+y<=14);
      int d=std::gcd(c,x+y);
      x=y; y=d; c+=d;
    }
    assert(c==57 && x==2 && y==1);
  }
  int x=1,y=1,c=3;
  for (int i=4;i<104712801;++i) {
    if(i==28) assert(x==2 && y==1 && c==57);
    assert(c<300000000 && x+y<=128 && (x+y)%73!=0);
    int d=std::gcd(c,x+y);
    x=y; y=d; c+=d;
  }
  assert(x==41 && y==32 && c==241160064);
  assert(c%73==38);
  puts("OK");
}
```
