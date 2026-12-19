# A negative answer to the lower-density version of Erdős 741

**Frontier ID** `erdos741.erdos-741.variants.lower`

Frontier verified the Lean disproof in attempt `20261219-aaryush1-5d9489` against Formal Conjectures at commit `7efc6d1`. The checker reported only `Classical.choice`, `Quot.sound` and `propext`.

For a set of nonnegative integers $X$ write $X(N)=|X\cap[0,N)|$ at positive integers $N$. We construct a set $A$ with
$$
(A+A)(N)\ge N/512 \qquad (N\ge4)
$$
such that for every partition $A=R\sqcup S$, at least one of $R+R,S+S$ has lower density zero. The construction encodes every possible coloring of a finite set into different digit positions and gives each coloring its own interval.

## One stage

Fix integers $B\ge1$, $t\ge2$. We will construct $E\ge4B$ and $U\subseteq[B,E)$ with the following two properties.

1. For every $4B\le x\le E$, we have $x\le128(U+U)(x)$.
2. For every 2-coloring of $U$, there are $B\le x\le E$ and a color class $C$ such that with $X=[0,B)\cup C$, we have $t(X+X)(x)\le3x$.

Set $q=2t$, and throughout this stage let
$$
 D_i(x)=\left\lfloor x/(Bq^i)\right\rfloor\bmod q.
$$
In a sum $x+y$, the value of $D_i$ is the sum of the two digits, plus either zero or one from the lower places, modulo $q$.

Let
$$
 H=\{0,\ldots,t-1\}\times\{0,\ldots,t-1\}.
$$
Enumerate all 2-colorings of $H$ by the indices $1,\ldots,m$. For coloring $i$ choose a largest color class $T_i$, so that $|T_i|\ge t^2/2=q^2/8$. Set $P=Bq^{m+3}$. Choose one number for each pair in $H$ by setting
$$
 h_{r,v}=Bq+Br+\sum_{i:\,(r,v)\in T_i}2vBq^{i+1}.
$$
Thus each $h_{r,v}$ is a multiple of $B$ in $[B,P)$ with $D_0=r$ and $D_1=1$. The digit $D_{i+1}$ is $2v$ for membership in $T_i$, zero otherwise. These numbers are distinct since the full set $H$ occurs among the $T_i$ for a constant coloring.

Set $K_0=8P$ and $K_i=qK_{i-1}$ for $1\le i\le m$.
Take $E=K_m$. Include the following numbers in $U$.

* All $h_{r,v}$, and all integers in $[B,qB]$.
* Every $x\in[B,K_0)$ with $D_0(x)=1$.
* For each $1\le i\le m$, every $x\in[K_{i-1},K_i)$ with $D_0(x)=1$ and $D_{i+1}(x)=0$.

This defines $U$. All three groups of numbers lie in $[B,E)$.

## Lower bound at all intermediate scales

Every integer $x\in[2B,K_0)$ is in $U+U$. Take $j\in\{1,\ldots,q\}$ congruent to $\lfloor x/B\rfloor-1$ modulo $q$, so that $j\le\lfloor x/B\rfloor-1$, $x-jB\ge B$ and $D_0(x-jB)=1$. This proves $(U+U)(N)\ge N/2$ throughout $[4B,K_0]$.

Fix $i\ge1$ and put $L=K_{i-1}$. First take $2L\le N\le K_i$. The conditions $D_0(u)=1$ and $D_{i+1}(u)=0$ have period $p=Bq^{i+2}$, with exactly $p/q^2$ admissible values per period. Since $p\le P\le L/8\le N/16$, we can use $k=\lfloor N/(4p)\rfloor$ whole periods starting at $L$. Their length is at least $N/8$ and at most $N/4$.

All sums $u+h_{r,v}$ with these $u$ and $(r,v)\in T_i$ are below $N$, since $L+kp+P\le N$. They are pairwise distinct. Their zeroth digit is $1+r$, with no carry into this digit since $B\mid h_{r,v}$. Their $(i+1)$-st digit is either $2v$ or $2v+1$, both less than $q$. Hence the sum determines $r,v$, then also $u$. We obtain
$$
 (U+U)(N)\ge |T_i|\,N/(8q^2)\ge N/64.
$$
This includes $N=K_i$. For $L\le N<2L$, monotonicity and the preceding endpoint bound give $(U+U)(N)\ge L/64\ge N/128$. This proves property 1.

## One sparse endpoint for every coloring

Fix any 2-coloring of $U$. The map sending $(r,v)$ to the color of $h_{r,v}$ is coloring $i$ of $H$ for some $i$. Choose $C$ to be the class of $U$ of the color opposite to $T_i$. Again set $L=K_{i-1}$, and take $N=K_i=qL$.

Consider any sum from $X+X$ below $N$, with $X=[0,B)\cup C$. Both summands are below $N$. If both are below $L$, their sum is below $2L$. Otherwise one summand $u\in[L,N)$ has $D_0(u)=1,D_{i+1}(u)=0$. For the other summand $w$, the following two cases cover all possibilities.

* If $w\le qB$, then $D_{i+1}(w)=0$ since $w<Bq^{i+1}$. The same holds when $w=h_{r,v}$, since any such number in $C$ has $(r,v)\notin T_i$. In all these cases $D_{i+1}(u+w)\in\{0,1\}$.
* Otherwise $D_0(w)=1$. Thus $D_0(u+w)\in\{2,3\}$.

As $N$ is a multiple of $P$, each digit value at any of the positions in question occurs exactly $N/q$ times below $N$. Consequently
$$
 \frac{(X+X)(N)}{N}\le\frac{2L}{N}+\frac2q+\frac2q=\frac6q=\frac3t.
$$
This proves property 2 at $x=N$.

## Passing to an infinite set

Start with $B_0=1$. At step $n\ge0$, apply the stage construction with $B=B_n$, $t=n+2$ and write $U_n$ for the resulting set, $B_{n+1}$ for its endpoint. Take $A=\bigcup_n U_n$. Since $B_{n+1}\ge4B_n$, the stages are disjoint and their endpoints tend to infinity.

Given $x\ge4$, take $n$ with $4B_n\le x<4B_{n+1}$ and put $y=\min(x,B_{n+1})$. Then $4B_n\le y\le B_{n+1}$ and $x\le4y$, so by property 1
$$
 x\le4y\le512(U_n+U_n)(y)\le512(A+A)(x).
$$

For an arbitrary partition $A=R\sqcup S$, apply property 2 to its restriction to each $U_n$. At the resulting endpoint $x_n\in[B_n,B_{n+1}]$, the elements below $x_n$ of the selected global color class are all in $[0,B_n)\cup C$. Consequently this class has sumset density at most $3/(n+2)$ below $x_n$. Some one of $R,S$ is selected infinitely often, so its sumset has lower density zero. This proves the negative answer. The use of $[0,x)$ matches the initial segments in the formal definition of lower density.

## Attribution and scope

The problem and formulation are from [Erdős Problem 741](https://www.erdosproblems.com/741) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc/FormalConjectures/ErdosProblems/741.lean#L57). Their upper-density and exact-density variants have separate results. This construction concerns lower density only.
