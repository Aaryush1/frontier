# Good prime sequences under arbitrary superpolynomial bounds

## What is proved

In Erdős 1101(ii), a sequence u is good when it is strictly increasing
and pairwise coprime, its reciprocal sum converges, and the following
holds. Write A for the increasing sequence of positive integers avoiding
all multiples of the u(i). Put

$$
 D=\prod_i(1-1/u(i)),\qquad
 t(x)=\max\{k:\prod_{i<k}u(i)\le x\}.
$$

For every ε > 0 and all sufficiently large x, each pair of consecutive
members y, z of A with y < x must satisfy

$$
 z-y < (1+\varepsilon)t(x)/D.
$$

The pinned target asks for a good sequence with log u(n) = o(n). We
prove a stronger rate statement, `arbitraryCeiling1101`.

> Suppose T is any function from the nonnegative integers to themselves
> such that, for every fixed d, T(n) ≥ (n+2)^d eventually. There exists
> a good sequence consisting entirely of primes, with log u(n) = o(n),
> u(n) ≤ T(n) eventually, and u(n) > (n+2)^d eventually for each d.

In particular the logarithmic growth can be kept below an arbitrarily
slowly growing multiple of log n. This does not decide part (i), which
asks whether any good sequence can be polynomially bounded.

The pinned Formal Conjectures commit 7efc6d1bc4e8a3ade51d63269ac108058fd6f3cc
marks both parts open. A newer catalogue records
[an earlier Lean proof of part (ii)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000020&version=1).
The argument uses the random ordered prime pools method discussed on
[the Erdős 1101 forum](https://www.erdosproblems.com/forum/thread/1101).
After independently considering random primes, we consulted the
[description of PR 13437](https://github.com/lefttosolve2/open-math-agents/pull/13437),
which credits the forum and reports a Codex gpt-6.2-sol proof.
The Lean code here was written from scratch. We make no priority claim
for either conclusion.

## Choosing the rate and the primes

Choose a nondecreasing, unbounded integer function f with
f(n) ≤ ⌊√n⌋ so slow that for every fixed C,

$$
 (n+2)^{f(n)+2+C}\le T(n)\quad\text{eventually}.
$$

Indeed, let g(n) be the smallest k with T(m) < (m+2)^k for some m ≥ n.
It is nondecreasing and tends to infinity. Use
f(n) = min(⌊√n⌋, ⌊g(n)/2⌋). Put

$$
 M_i=(i+2)^{f(i)+2},\qquad U_i=M_i(i+2)^{10}.
$$

Pool i consists of the primes of zero-based ranks
(i+1)Mᵢ through (i+2)Mᵢ−1. The pools are ordered and disjoint.
Their elements are at least Mᵢ and at most Uᵢ. For the upper bound use
the elementary inequalities

$$
 U\log 2 - \log(U+1) \le \psi(U) \le \pi(U)\log U
$$

at U = Uᵢ, together with log Uᵢ ≤ 6(i+2)². These imply
π(Uᵢ) ≥ (i+2)Mᵢ. Thus every selection u(i) from its pool meets the
upper and lower growth bounds. Its logarithm is O(√n log n) and its
reciprocal sum converges by comparison with 1/(n+2)².

## Bounding simultaneous divisors

Choose one prime per pool independently and uniformly. At scale n put

$$
 X_n=\prod_{i\le n}U_i,\quad q_n=\lfloor\sqrt{f(n)}\rfloor,\quad
 j_n=\lfloor n/q_n\rfloor,\quad k_n=n+1+j_n.
$$

Only sufficiently large n matter, so qₙ > 0 and kₙ = n + o(n).
For y < Xₙ, the union H(n,y) of prime divisors of y+1 through y+n²
has at most (n+2)^6 elements eventually. Indeed, each integer in this
range is at most Xₙ+n² ≤ 2^((n+2)^4), and a positive integer with L
distinct prime divisors is at least 2^L.

For a fixed ordered list of kₙ primes from H(n,y), the probability
that they occur at some strictly increasing list of selected indices
is at most 1/∏_{i<kₙ} Mᵢ. There is at most one possible list of indices
by disjointness of pools. At the i-th such index the pool size is at
least Mᵢ. A union bound over y and these lists gives probability at most

$$
 X_n(n+2)^{6 k_n}\Big/\prod_{i<k_n}M_i
$$

that any such interval has at least kₙ distinct selected divisors.
Cancel the first n+1 pool factors. The denominator left over is at
least (n+2)^(jₙ f(n)). This exceeds the remaining numerator by a factor
of at least 2^n eventually. Indeed n ≤ 2qₙjₙ and f(n) ≥ qₙ², so
jₙ f(n)/n tends to infinity, while kₙ/n tends to one.

By the first Borel–Cantelli lemma there is a single choice of the whole
sequence for which every such interval has fewer than kₙ distinct
selected prime divisors for all sufficiently large n.

## Turning the count into a gap bound

The infinite product D is positive by summability of the reciprocals.
Fix δ > 0 and choose a finite set P of indices such that the reciprocal
sum outside P is at most δ. For a whole interval of length m, sieving
only by the primes with indices in P leaves at least

$$
 Dm-K,\qquad K=2\cdot3^{|P|},
$$

integers. In detail, if N(P,x) counts survivors from 1 to x, then for
i outside P one has

$$
 N(P\cup\{i\},x)=N(P,x)-N(P,\lfloor x/u(i)\rfloor).
$$

This uses coprimality. Induction gives error at most 3^|P| in the
approximation by x times the finite product, hence twice that error
for an interval with general endpoints.

If S contains every index whose prime divides a member of the interval,
the extra loss from outside P is at most |S|+δm. Each additional prime
removes at most 1+m/u(i) points. Thus the interval contains an element
of A whenever

$$
 |S|+K<(D-\delta)m.
$$

Given ε > 0 choose δ = Dε/(2(1+ε)). For all sufficiently large n take

$$
 m=\left\lceil\frac{k_n+K+1}{D-\delta}\right\rceil.
$$

Then m ≤ n² and m < (1+ε)n/D. Let n = t(x), which tends to infinity.
Since x < ∏_{i≤n} u(i) ≤ Xₙ, any y < x qualifies for the preceding
simultaneous-divisor bound. The interval from y+1 through y+m therefore
contains an element of A. Taking y itself in A gives exactly the strict
gap estimate in the question.
