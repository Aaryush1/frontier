# Arithmetic constraints on escaping Collatz orbits

Lean formalization by OpenAI GPT-6 and subagents. This is partial progress on the Collatz problem. The arithmetic uses the project’s full moving-unit and three-place subspace theorem infrastructure, including contributions by the coordinator, the convergence team, and the subspace theorem dependency used in ActualScale. No priority claim.

## Statements

In the namespace CollatzAlphabet.Digits, let T be the shortcut map and let weight b x be the sum of base-b digits.

* spacing gives the following gap theorem. Fix a digit-sum bound r and a positive integer K. There is a uniform B such that if two states x and T^[t] x have ternary digit sums at most r, or both have binary digit sums at most r and x is odd, then t ≤ B or (K+1)t > K floor(log₂ x). The bound is independent of the starting state.
* digit_bounds works in both ordinary and shortcut time. In the first N pairwise distinct states of a positive trajectory, let M count visits with ternary digit sum at most r+1, or odd visits with binary digit sum at most r+1, or exits from binary digit sum at most r+1. Then M^(r+1) ≤ C(r) N^r.
* Fast means that for some positive integer J, the orbit is eventually at least 2^floor(n/J). In either time convention, Fast.scarce and Fast.ternary_scarce improve the counts for odd binary and all ternary visits to o(log N). Fast.digit_banach gives zero logarithmic upper Banach density for all states of bounded digit sum, binary or ternary, via the reciprocal-weighted estimate on every multiplicative window [a,c] with c/a sufficiently large.
* Fast.transcendental uses shortcut time. If L > 0 is the real limit of 2^t T^[t]x / 3^(odds t x) and infinitely many states are sums of r terms 2^a 3^b for any fixed r, then L is transcendental over the rationals. Fast.long proves that if L is algebraic, the minimum mixed expansion length tends to infinity. Fast.dichotomy includes existence of this positive limit for a positive injective fast path and shows that either L is transcendental or both ordinary binary and ternary digit sums tend to infinity.

## Arguments and scope

DigitOverlap uses the common exponent lattice. Two exponentially close short sums must have overlapping supports after a common monomial shift, or a maximal term would survive subtraction. The overlap forces a rational ratio of two powers, bounding differences of both exponents. The clock-corrected endpoint expressions are exponentially close on a high interval. In the ternary case the gap in the exponent of 2 controls elapsed time, and in the binary case a digit potential controls elapsed time from the bounded number of odd steps. To count visits we split small values by their possible digit expansions and high ones by time windows and gap bounds. Ternary nonunits form an initial halving chain. Scaling by a large power of 3 bounds the number of sparse visits there as well.

The transcendence argument is separate from counting. For a sparse subsequence, the corrected height becomes a Laurent polynomial in moving units, with strictly negative 2-adic rate. A rational polynomial with nonzero constant coefficient therefore cannot have negative real rate on these values. Indeed, after clearing the monomial denominator its constant term survives by the 2-adic rate bound, and the polynomial lower bound at the real place applies. An algebraic limit would force an exponentially small real rate instead, using the geometric relative-error estimate and the minimal polynomial.

These results do not rule out fast escape, prove the limit algebraic, or control all slower escapes. The constants from the subspace theorem are ineffective.

## Verification

See [the replay procedure](README.md#verification). This part contains 19 modules and 17 axiom reports. The Lean checks cover partial results. Neither the existence of an unbounded trajectory nor the existence of a second positive cycle is resolved here.
