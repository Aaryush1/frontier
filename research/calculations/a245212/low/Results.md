# A245212. Uniform restrictions on the exponents of the odd part

Write n=2^a m with m>1 odd. Put M=mτ(m), S=σ(m), F=Σ_{d∣m}dτ(d), B=M−S, D=F−M.
The equality under investigation gives cD=dB for c=a·2^(a+1)+1 and d=2^(a+1)−1, both odd. Put h=v₂(c+d)=a+1+v₂(a+1). In particular
* cF+dS=(c+d)M,
* v₂(B)=v₂(D), and v₂(F−S)=v₂(B)+h.

## Necessary conditions, for arbitrary many prime factors

For p^e exactly dividing m, set t_p=v₂(e+1). Then
* v₂(F(p^e))=t_p+v₂(e+2)−1,
* v₂(σ(p^e))=t_p + [e odd]·(v₂(p+1)−1).

The latter follows by factoring p^(e+1)−1 or by LTE. To prove the former put y=p−1 and T=(e+1)(e+2)/2. Expand p^j=(1+y)^j and sum over 0≤j≤e. The hockey-stick identity gives
```
F(p^e)/T    = Σ_{r=0}^e 2 binom(e,r) y^r / (r+2) = A_p
σ(p^e)/(e+1)= Σ_{r=0}^e   binom(e,r) y^r / (r+1) = C_p.
```
For r≥1 the r-th term of A_p has valuation ≥r+1−v₂(r+2)≥1, hence A_p is an odd 2-adic unit.

Put E=Σ_{p∣m}(v₂(e+2)−1) and W=Σ_{e odd}(v₂(p+1)−1). Multiplicativity gives valuations of cF,dS,(c+d)M equal to v₂(M) plus E,W,h respectively. The minimum of E,W,h must be attained at least twice. Consequences include
* E≥0. Each odd exponent costs 1, exponents divisible by 4 contribute zero, and only exponents 2 mod 4 can compensate. This excludes every squarefree m>1, every nonsquare without an exponent 2 mod 4, and any pattern having more odd exponents than exponents 2 if all exponents are ≤5.
* If all exponents are even then W=0 forces E=0, so m is a fourth power.
* If E=0, then W=0, so every prime occurring to an odd exponent is 1 mod 4.
* If there is exactly one even exponent 2 mod 4, and r odd exponents, the even exponent must be at least 2^(r+1)−2. If it is larger in 2-adic valuation than required (v₂(e+2)>r+1), some odd exponent belongs to a prime 3 mod 4.

## Additional fourth-power obstruction

Suppose all e are even, and let l=min v₂(e)≥2, by the preceding restriction. We claim
```
∏_{p^e∥m} (1+e/2) ≡ 1 mod 2^(l+1).
```
Indeed C_p−1 has valuation at least v₂(e) by using binom(e,r)=(e/r)binom(e−1,r−1) and v₂(r(r+1))≤r for r≥1. Also
```
A_p−C_p = e Σ_{r=1}^e binom(e−1,r−1)y^r / ((r+1)(r+2)).
```
For r≥3 the terms inside the sum are even. The first two together equal x(1+(e−1)x)/3 for x=y/2 and are even since e is even. Thus A_p−C_p is divisible by 2^(l+1). Also p^e≡1 mod 2^l, so B=M−S is divisible by 2^l. Consequently F−S is divisible by 2^(l+1). Dividing by the odd S and using F(p^e)/σ(p^e)=(1+e/2)A_p/C_p gives the claim.

In particular, the minimum valuation l cannot occur an odd number of times. For uniform exponents e divisible by 8 the number of prime factors must be divisible by four. For e=4 the number of prime factors must be even. For any pattern with l≥3 the restriction is simply Σe ≡0 mod 2^(l+2), since all cross-terms vanish.

These are analytic obstructions only. They do not rule out all exponent patterns, e.g. (2,1) and (4,4,4,4) still satisfy the exponent-only tests.

## A unique 2-adic residue for an odd-exponent prime

Fix an odd exponent e, an odd cofactor b, and a. For any prime p not dividing b try m=b p^e. Subscript 0 denotes the invariants for b. Assume W₀≤h. If any solution exists then E₀≥W₀+1 since E=E₀−1 must be ≥min(W,h)≥W₀. The necessary congruence
```
c F(b) F(p^e) + d σ(b) σ(p^e) ≡ 0 mod 2^(v₂(τ(b))+v₂(e+1)+h)
```
specifies at most one odd residue p modulo 2^(h+1−W₀). In the common case E=0 this is at least 2^(a+2), because W=0.

Proof. Write t=v₂(e+1). For distinct odd integers p,q with k=v₂(p−q), interpret the local functions as their polynomials. Then
```
v₂(F(p^e)−F(q^e)) ≥ t−1+k,
v₂(σ(p^e)−σ(q^e)) = t−1+k.
```
For the first use A_p above, noting v₂((p−1)^r−(q−1)^r)≥k+r−1, so the r-th difference has valuation ≥k+r−v₂(r+2)≥k. For the second write σ(p^e)=u(p+1)L(p), with u=(e+1)/2 and L(p)=(1/u)Σ_{j<u}p^(2j). Expand L(p) as Σ_{r<u} binom(u−1,r)(p²−1)^r/(r+1). Since v₂(p²−1)≥3 and v₂(p²−q²)≥k+1, L(p) is odd and L(p)−L(q) is divisible by 2^k. Hence (p+1)L(p)−(q+1)L(q) has valuation exactly k.

Subtracting the necessary congruences for p and q now gives valuation exactly v₂(τ(b))+W₀+t−1+k because E₀>W₀. Thus k≥h+1−W₀. In particular one may build the only permitted residue bit by bit without a search through all odd residues.

## Two residue classes for a variable prime of a fourth power

In the all-even case fix a prime whose exponent e has minimal l=v₂(e). As shown above all exponents must be multiples of four. Then for fixed a and remaining factors, at most two residues of p mod 2^(h+1) work, one per odd class mod 4.

To see this take p≠q odd in the same class mod 4 and k=v₂(p−q)≥2. In the expansion of A_p−C_p above, the difference between p and q in the r=1 term has valuation l+k−1, and all others have valuation ≥l+k. For r=2 use that p+q−2 is divisible by 4. For r≥3 use r−1≥v₂((r+1)(r+2)). Also v₂(C_p−C_q)≥k, directly by its expansion and l≥2. As v₂(A_p−C_p)≥l+1, dividing the difference by the respective units C_p,C_q preserves this valuation l+k−1. Thus
```
v₂( F(p^e)/σ(p^e) − F(q^e)/σ(q^e) ) = l+k−1.
```
Now F(m)/σ(m) ≡ 1 mod 2^(l+h), and the other factors are units. Hence k≥h+1 as claimed.

## Restrictions on the divisor count alone

Let t=τ(m), t' its odd part and k=ω(m). Then
```
t' ≥ 3^(k/2),        t ≥ 6^(k/2).
```
Indeed r=v₂(e+2) contributes locally. For even e one has e+1≥3^(r/2): for r=1 this uses e≥4, for r≥2 use 2^r−1≥3^(r/2) by induction. Odd e has r=0. Multiplying and using Σr≥k proves the first bound. Similarly e+1≥√6·(√(3/2))^(r−1) for all e. For odd e the right side is 2, for r=1 it is √6, and for r≥2 compare 2^r−1, starting at r=2 with equality. Multiplication gives the second bound. Equality in the latter requires equal numbers of exponents 1 and 2, and all singleton primes must be 1 mod 4.

If t is odd then every exponent is divisible by 4, and the minimum ℓ of v₂(e) occurs an even number of times. Hence t≡1 mod 2^(ℓ+1), in particular t≡1 mod 8. If ℓ≥3 the stronger sum condition gives t≡1 mod 2^(ℓ+2). For t=p^b with p an odd prime ≡3 mod 4, every exponent has e+1=p^(2j). Thus ℓ≥v₂(p²−1)≥3, and LTE applied to p^b−1 forces b divisible by 8. Likewise p≡1 mod 8 forces b divisible by 4.
