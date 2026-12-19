# Erdős 949. An invariant-mean obstruction

Let κ be the cardinality of the reals. Assume S is a subset of the reals with no x,y∈S and x+y∈S. The question asks for a subset A of its complement of size κ with A+A disjoint from S. In this note, such a set A is called independent.

For a fixed real t, the midpoint exception family
    E(t) = {a : a∉S, a−t∈S, a+t∈S}
is independent apart from the size requirement. Indeed a+b=(a−t)+(b+t)∉S for any a,b∈E(t), even when a=b. Thus under the assumption that no desired A exists, |E(t)|<κ for every t.

## The obstruction


If no desired independent set of size κ exists, S must have upper Banach density zero in the additive group of real numbers regarded as discrete. This argument is independent of the regularity of κ.

Let m be any translation-invariant mean. Every set of size less than κ has m-measure zero by taking arbitrarily many disjoint translates. Fix a nonzero z∈S, since S empty is trivial and 0∈S is impossible. Put H=ℚz. Consider the stationary probability distribution on {0,1}^H of the random pattern h↦1_S(y+h), with cylinder probabilities prescribed by m in the variable y. This countably additive law exists by consistency of the finite-dimensional probabilities. We use only these cylinder probabilities from the finitely additive m.

Almost surely the support T of the pattern is closed under midpoints. Indeed, a midpoint violation at a fixed pair of coordinates has probability zero, as the shifted midpoint belongs to a fixed midpoint exception family of size below κ. There are countably many coordinate pairs. Also T contains no pair of difference z by sum-freeness of S.

For fixed x,t∈H, condition on x and x+t lying in T. Poincaré recurrence for translation of the pattern by t shows that almost surely x+nt lies in T for some n≥3. Then x+2t lies in T too. To see this, choose k large and write 2·2^k=an+b with 0≤b<n and a+b≤2^k. The desired point is an average of a copies of x+nt, b copies of x+t and the remaining copies of x, with a total of 2^k inputs. Countability gives this implication for all x,t simultaneously.

Consequently T is empty or a coset of a subgroup. For x,y,u∈T, average x,y and reflect u about their midpoint to obtain x+y−u∈T. This subgroup must be proper by the difference-z exclusion. Every proper subgroup of the divisible group H has infinite index. Each such coset has density zero on any fixed Følner sequence of H, by comparing with arbitrarily many disjoint translates. The expected density on every term of that sequence equals m(S) by stationarity. Dominated convergence thus forces m(S)=0.

For example one may take the finite intervals of multiples k z/n! for integers |k|≤n·n!, which are Følner in H. The obstruction here is a mathematical argument, not an independently compiled Lean theorem. It does not yet rule out a very sparse S.

## Details of the averaging argument

Here m is a positive normalized translation-invariant linear functional on the bounded real functions on ℝ, and m(B) means m applied to the indicator of B. For each B of size below κ, the difference set B−B also has size below κ. Thus for any finite number of already chosen disjoint translates, a further translate disjoint from all the others can be chosen by avoiding a finite union of translates of B−B. Finite additivity and normalization imply m(B)=0.

The cylinder probabilities agree under every translation by H. More concretely, one may construct the probability law by enumerating H and repeatedly subdividing [0,1) into intervals for the zero and one extensions of each pattern, in the proportions prescribed by the two cylinder probabilities. Zero-length intervals cause no ambiguity. Lebesgue measure then gives exactly the required probabilities on all initial cylinders, hence on all finite-coordinate conditions. Equality on cylinders implies translation invariance on the generated sigma algebra.

For a fixed proper subgroup K of H, choose any positive integer N and N disjoint cosets of K, one of which is the coset under consideration. Such choices are possible because a finite-index subgroup of index r would contain rH=H. The relative counts on the specified Følner intervals for any two fixed cosets differ by a quantity tending to zero, since the intervals change by a vanishing relative amount under a fixed translation. The sum of the N relative counts is at most one. Thus the upper density of the original coset is at most 1/N. This reasoning applies separately to every sample support without needing a measurable choice of coset representatives.

In particular, a counterexample must be sparse under every invariant mean. The remaining issue is the possibility that sets of size below κ, one for each of fewer than κ many shifts, combine to cover a set of size κ when κ is singular. See notes.md for a separate combinatorial reduction and the low-degree obstruction.
