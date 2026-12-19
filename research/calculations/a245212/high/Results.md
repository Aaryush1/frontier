# A245212 exact finite search

The conjecture is that n τ(n) − Σ_{d∣n, d<n} d τ(d) = σ(n) holds precisely
at powers of two. This is computational evidence, with no claim of a Lean
proof or of a proof for unbounded n.

## Reduction

Write n=2^a m with m odd, m>1, and define
M(b)=bτ(b), F(b)=Σ_{d∣b} dτ(d), S(b)=σ(b). These three functions are
multiplicative. The equation is 2M(n)=F(n)+S(n). Since
F(2^a)=c=a·2^(a+1)+1 and S(2^a)=d=2^(a+1)−1, it becomes
(c+d)M(m)=cF(m)+dS(m).

At a node b is the product of the already chosen prime powers of m.
Set A=(c+d)M(b), C=cF(b), D=dS(b). Suppose the remaining r primes
p₁<...<pᵣ have fixed exponents e₁,...,eᵣ. Put L=∏(eᵢ+1),
αᵢ=eᵢ/(eᵢ+1), Q=LΣαᵢ and
K=(A−C)L−D, H=C L α₁ + D. Then

    K = CL(∏ fᵢ − 1) + D(∏ sᵢ − 1),
    fᵢ = Σ_{j=0}^{eᵢ} (1−j/(eᵢ+1)) pᵢ^(−j),
    sᵢ = Σ_{j=0}^{eᵢ} pᵢ^(−j).

In particular K>0. For r>1, keeping the linear terms of the first
factor implies p₁>H/K. For an upper bound, Bernoulli gives
1−j/(eᵢ+1) ≤ αᵢ^j. Thus fᵢ≤1/(1−αᵢ/p₁), sᵢ≤1/(1−1/p₁).
If p₁>r, using ∏(1−xᵢ)≥1−Σxᵢ gives
K≤(C Q+D r)/(p₁−r). Therefore every p₁ is in the interval

    H/K < p₁ ≤ r+(C Q+D r)/K.

The upper bound is automatic when p₁≤r. All integer divisions are exact
floors. B/D for B=M−S and D=F−M need not decrease as b is extended.
The code does not use that assertion.

When r=1 write p=p₁ and e=e₁. Then

    K p^e = Σ_{j=0}^{e−1} [C(j+1)+D]p^j.

Consequently K p ≥ H. Bounding the right side by the infinite geometric
series with leading coefficient H gives K p < H p/(p−1).
Thus p−1 < H/K ≤ p, i.e. p=ceil(H/K), with equality p=H/K if e=1.
Also p∣C+D. The code checks the exact equation even if this last candidate
is composite. Hence there is no dependence on a probabilistic primality test.

## Finite bounds and pruning

The bounded searches test every n≤2^bits, using all a and ascending odd
prime supports up to the largest admissible odd primorial. First enumerate
ordered vectors of positive exponents. The local lower bounds imply

    1 > (c/d)(F(m)/M(m)−1) ≥ a Σ_{j≤i} αⱼ/pⱼ,

so pᵢ>a Σ_{j≤i} αⱼ. Recursively taking the smallest odd prime above
both this bound and the previous lower bound gives a lower bound on each
prime. It increases weakly with eᵢ. Thus a branch stops once the smallest
possible product exceeds 2^(bits−a), even using exponent one in all
remaining positions. In the prime search we divide the budget by each
selected prime power. If p₁^(Σeᵢ) exceeds the remaining budget, every
larger p₁ is impossible. A cap on the sieve for the first r−1 primes
is recorded as a cut whenever it could prevent coverage. Only zero cuts
give a complete search.

The 2-adic test is detailed in ../low/Results.md. With
E=Σ(v₂(eᵢ+2)−1), W=Σ_{eᵢ odd}(v₂(pᵢ+1)−1), h=a+1+v₂(a+1),
the minimum of E,W,h must occur at least twice. We use E≥0,
W=min(E,h) when E≠h, W≥h otherwise. For exponent-vector generation
v₂(e+2)−1≤2(e−1)−1 also gives a lower bound on the total exponent
needed in remaining positions. If all exponents are even they must all
be multiples of four, and ∏(1+eᵢ/2)≡1 modulo 2^(1+min v₂(eᵢ)).

## Reproduction

Compile in this directory on a Linux host with g++, GMP and 64-bit
unsigned long. The C++ files are standalone. The helper scripts
make_bound.py and make_fast.py merely reproduce the incremental edits
from search.cpp to bounded.cpp to fast.cpp.

    g++ -O3 -std=c++17 bounded.cpp -lgmpxx -lgmp -o bounded
    ./bounded 68 1 >b68.log 2>b68.cuts
    g++ -O3 -std=c++17 fast.cpp -o fast
    ./fast 68 1 >f68.log 2>f68.cuts
    ./fast 80 1 >f80.log 2>f80.cuts

The GMP implementation and checked unsigned 128-bit implementation both
visited exactly 631,101 (a, exponent vector) combinations and 48,677,306
DFS nodes at 68 bits, with 32,068,850 positive-gap last-prime nodes.
Neither found a solution or omitted a prime interval. The faster code also
checks the last prime against the budget before evaluating the equality,
so its final candidate count is lower. It aborts on arithmetic overflow
and uses overflow in a budget power test only to prove the bound exceeded.

For a separate search without a bound on n but with support/exponent
bounds, use

    g++ -O3 -std=c++17 search.cpp -lgmpxx -lgmp -o search
    ./search 4 12 0 10 2000000 >r4.log 2>r4.cuts

No solutions, no cuts, 434,373 DFS nodes for exactly four odd primes,
sum of exponents at most twelve and 0≤a≤10. The exploratory r4a and
r5a logs have cuts and r5a was interrupted. They cannot be used to claim
exhaustiveness.

## Main outcome

The checked run through 2^80 = 1,208,925,819,614,629,174,706,176
completed in 98.6 CPU seconds with zero hits and zero cuts. It visited
3,346,327 (a, ordered exponent vector) patterns, 1,968,779,766 DFS nodes,
1,715,486,691 positive-gap last-prime nodes, and 1,511,783 final equality
tests. All odd supports were included. More than 17 odd primes already
exceed the bound by the odd primorial. Run python3 verify.py to verify
the log completion and support bound and compare the two 68-bit runs.
These are finite computational exclusions, not a solution to the open
conjecture.
