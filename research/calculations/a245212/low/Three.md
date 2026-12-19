# A245212. Complementary 3-adic obstruction

Use c,d,M,F,S as in Results.md. Set e_p=v_p(m), and
```
A = e₃ + v₃(e₃+1) + Σ_{p≡2 mod 3, e_p even} v₃(e_p+1)
B = Σ_{p≡2 mod 3, e_p odd} v₃(p+1)
C = Σ_{p≡1 mod 3} v₃(e_p+2) + Σ_{p≡2 mod 3, e_p even} v₃(e_p+2).
```
Then v₃(S)=v₃(M)−A+B and v₃(F)=v₃(M)−A+C' with C'≥C.

Indeed at p=3 both local sums are units. For p≡1, LTE gives v₃(σ(p^e))=v₃(e+1). The binomial expansion for F/T in Results.md is 3-adically integral because r≥v₃(r+2) for r≥1 and p−1 is divisible by 3. Thus v₃(F(p^e))≥v₃(e+1)+v₃(e+2). For p≡2 and e odd the S valuation is v₃(e+1)+v₃(p+1) by LTE. Consequently (p−1)F(p^e)=p·(e+1)p^e−σ(p^e) has valuation exactly v₃(e+1). For p≡2 and e even the S valuation is zero and
```
(p−1)² F(p^e) = (e+1)(p^(e+2)−1) − (e+2)(p^(e+1)−1)
```
has valuation exactly v₃(e+2), since the first term has strictly larger valuation by LTE.

Write H=v₃(a+1). In cF+dS=(c+d)M one has v₃(c+d)=H. For a odd one has v₃(d)=H+1 by LTE and hence v₃(c)=H. For a even, v₃(d)=0. Therefore the following minima must be attained at least twice.
* a odd: min(C', B+1, A).
* a even: min(C'+v₃(c), B, A+H).

Notable special case: B=0 holds for every square m, or whenever all odd-exponent primes are 1 mod 3. If C≥2 then odd a forces A=1. If C≥1 then even a forces A=H=0. Thus B=0,A≥2,C≥2 exclude every a. In particular every square m divisible by 3 and having two other prime exponents 4 mod 12 is excluded.

For m=r⁴ with r squarefree and k=ω(r)≥3, C≥2, B=0 and A is 0 or 4. Thus a is even, 3∤r, and a≢2 mod 6. In this case F/M≡0 and S/M≡(−1)^j mod 3 where j counts the primes of r congruent to 2 mod 3. Consequently j is odd when a≡0 mod 6 and even when a≡4 mod 6. If a=0 this pattern also requires k≥14: k is even by Results.md, and for each even k≤12 the value F/M+S/M is strictly below 2 even at the first k primes beginning with 5, where each factor is maximal.

The exact branch-and-bound in fourth14.py also excludes k=14 in the a=0 case. If the last prime were ≥200, even its substitution by 200 together with the first thirteen possible primes gives F/M+S/M<2. Below 200, testing the maximum possible continuation of each prefix suffices, since the ratio decreases termwise in every prime. This visited 37 prefixes and used 159 exact integer comparisons. Thus odd n=r⁴, r squarefree with k≥3, requires k≥16.
