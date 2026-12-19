# A245212 independent audit

No mathematical error found in low/Results.md, low/Finiteness.md, or the interval logic of high/search.cpp. None gives a uniform bound on τ(m). The search and the proof for each fixed τ(m) leave an infinite union of cases, so they do not settle the conjecture.

## Reduction and arithmetic conditions

For n=2^a m with m odd, F(n)=∑dτ(d) over divisors, M(n)=nτ(n), S(n)=σ(n), the discrepancy is 2M(n)−F(n)−S(n). All three functions are multiplicative. Direct telescoping gives F(2^a)=c=a·2^(a+1)+1, S(2^a)=d=2^(a+1)−1 and 2M(2^a)=c+d. Thus the discrepancy is (c+d)M(m)−cF(m)−dS(m). For m>1, F(m)>M(m)>S(m), so no zero or sign ambiguity occurs in the ratio.

The 2-adic formulas check out. Expanding powers around 1 gives the coefficient of (p−1)^r in F(p^e) as (r+1) binom(e+2,r+2). After division by (e+1)(e+2)/2 all nonconstant terms are even. The normalized F and S differ by the series with denominator (r+1)(r+2) in Results.md. For r≥3 its valuation after removing e is at least 1. The first two terms combine to x(1+(e−1)x)/3 for x=(p−1)/2, which is even for e even. This supports the fourth-power filter. In the same odd residue class mod 4, the second-term difference gains two factors of 2 from p+q−2, and the remaining differences gain k+r−1 from the numerators, as required. The odd-exponent and even-exponent residue restrictions are conditional on fixed cofactor and a.

For m=b p^e put A=(c+d)M(b), C=cF(b), D=dS(b). The identity (p−1)F(p^e)=pM(p^e)−S(p^e) gives
[(p−1)A−pC] M(p^e)=[(p−1)D−C] S(p^e).
Hence p^e divides (p−1)D−C. If this vanishes, then A=pD=C+D and b already solves the equation. For b=1, p=(c+d)/d cannot be odd. Thus every factor in a minimal exception satisfies p^e ≤ |(p−1)D−C|. This depends on the cofactor.

## Size bounds and search

The positive gaps in Finiteness.md have the stated denominators since τ(M_j) divides t. The geometric upper bound follows by Bernoulli for P≥2r. For a≥1, the final gap at b=a is positive and at most (a+1)/c ≤ 2^(−a). Before Q_j exceeds 2^(a−1), the difference between the prefix gap and final gap is at least 1/(2Q_j). Iterating C Q_{j+1}≤(C Q_j)^(e_{j+1}+1) gives the stated bound on a, including the case j₀=0. The second iteration with C'=2k(c+d) gives m≤(C't)^(t−1)≤(2t)^(4(t²−1)). No τ-independent cut-off follows.

For the remaining k primes with minimum P, put L=∏(e+1), Q=L∑e/(e+1). At a solution K=(A−C)L−D is strictly positive. For P>k, the product of normalized F factors is at most 1/(1−Q/(LP)) by 1−j/(e+1)≤(e/(e+1))^j and the product form of Bernoulli. The normalized S product is at most 1/(1−k/P). Thus K≤(CQ+Dk)/(P−k), as used in high/search.cpp. Retaining just the first correction of the smallest prime gives P>H/K for k>1. At k=1 the equation K P^e=H P^(e−1)+...+(C+D) has positive coefficients bounded by H, so H/K≤P<H/K+1. The ceiling and final divisibility filters are necessary.

The bounded.cpp budget lower bound P_i>a∑_{j≤i}e_j/(e_j+1) follows by retaining linear terms of X and using a(X−1)<1. The minimum extra exponent cost is valid since v₂(e+2)−1≤2(e−1)−1. For bits≤120 there are at most 24 primes and total exponent ≤75. Including the first rejected trial exponent gives L≤(100/24)^24 by AM-GM with padding by factors 1. Thus aQ≤120·24·L<2^61 on the 64-bit platform. The final q need not be budget-filtered for a no-hit result. Any positive hit would require rechecking budget and actual primality. A log with nonzero cuts cannot establish complete coverage.

Run python3 audit.py for the independent divisor-sieve check through 100000, 12000 exact synthetic search tails, and word-size bounds. No Frontier check applies to these partial results.
