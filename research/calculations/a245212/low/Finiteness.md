# A245212. An effective size bound depending only on the divisor count

Suppose an exceptional n=2^a m exists with m>1 odd. Set t=τ(m), k=ω(m) and write m=∏p_i^{e_i} in increasing order of p_i. Then
```
a < 4t log₂(2t),         m ≤ (2t)^{4(t²−1)}.
```
In particular bounded τ of the odd part admits only finitely many exceptions, with effective bounds for a and every prime. No restriction on the number of primes or exponents is used.

## Positive gaps

Set c=a·2^{a+1}+1, d=2^{a+1}−1, R=c/d, M_j=∏_{i≤j}p_i^{e_i} (M₀=1), Q_j=t M_j. Put
```
X_j=F(M_j)/(M_j τ(M_j)),        Y_j=σ(M_j)/Q_j.
```
The equation is R(X_k−1)+Y_k=1. Both X_j and Y_j increase strictly with j. For j<k write r=k−j, P=p_{j+1}. Both X_k/X_j and Y_k/Y_j are bounded by (1−1/P)^(−r), by summing the geometric series at each missing prime. Thus if P≥2r, Bernoulli gives both ratios ≤1+2r/P. In particular for b=a or R,
```
0 < [b(X_k−X_j)+(Y_k−Y_j)] ≤ 2r(b+1)/P
```
because bX_j+Y_j≤b+1.

## Bound on a

Suppose a≥1. For every j (including k) the number
```
G_j=1−a(X_j−1)−Y_j
```
is positive with denominator dividing Q_j. Moreover 1/Q_k≤G_k=(R−a)(X_k−1)≤(R−a)/R=(a+1)/c≤2^(−a). Thus Q_k≥2^a. Let j₀ be the first index with Q_j>2^{a−1}. Whenever j<j₀,
```
1/(2 Q_j) ≤ G_j−G_k ≤ 2r(a+1)/P
```
if P≥2r. In either case P≤C Q_j for C=4(a+1)k. Consequently C Q_{j+1}≤(C Q_j)^{e_{j+1}+1}. Iteration and ∏(e_i+1)=t give
```
2^a < 2 Q_{j₀} ≤ (Ct)^t,
a < t log₂(4(a+1)kt).
```
To make this explicit let U=4t log₂(2t). Since log₂(2t)≤t and k≤t/2,
```
4(U+1)kt ≤ 2(4t²+1)t² < (2t)^4 = 2^(U/t).
```
The ratio 2^(x/t)/(x+1) is increasing for x≥U by differentiation. Therefore a<U. This holds trivially for a=0 as well.

## Bound on m and a finite search

For j<k the number 1−R(X_j−1)−Y_j is positive with denominator dividing d Q_j. The same bound using b=R now gives
```
p_{j+1} ≤ 2r(c+d) Q_j ≤ C'Q_j,       C'=2k(c+d).
```
Iterating C'Q_{j+1}≤(C'Q_j)^{e_{j+1}+1} yields m≤(C't)^{t−1}. Since C't=4(a+1)kt·2^a≤(2t)^{4(t+1)}, the claimed m bound follows.

For an actual search keep the much stronger exact positive gap H_j=1−R(X_j−1)−Y_j. Bound P by 2r(R+1)/H_j, and reject every extension with H_{j+1}≤0 unless it is the final prime. For fixed exponents and previous primes H_{j+1} increases strictly with P because each local factor decreases strictly as a polynomial in 1/P with positive coefficients.
