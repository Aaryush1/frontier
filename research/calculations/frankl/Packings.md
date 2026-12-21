# Fractional packings in a union-closed family

These are sufficient conditions for Frankl's conclusion. The unrestricted conjecture remains open. The profile conjecture that motivated the investigation also remains unproved here. No priority claim is intended.

Let F be a finite union-closed family with the empty member adjoined if necessary, and let m count the resulting members. A packing assigns a nonnegative real weight to each of some nonempty members, with the weights on sets containing any fixed point summing to at most one. Write s for the sum of all assigned weights.

## Verified statements

For every positive integer k, either of the following conditions guarantees a point in at least half of the rows of F.

- s ≥ k and m ≤ 2^(k+1).
- s > k and m ≤ 3·2^k. This also works at k = 0.

In particular, k disjoint nonempty rows suffice if m ≤ 2^(k+1). Another sufficient condition is r nonempty rows with a private point in each, where m ≤ 3·2^(r−1). A private point of a selected row belongs to none of the other selected rows.

The Lean declarations are `FranklBlocks.fractional_endpoint`, `FranklBlocks.fractional_rows`, `FranklBlocks.disjoint_rows`, and `FranklBlocks.private_rows`. Their conclusions have the same half-frequency expression as the pinned problem. Each theorem has additional hypotheses. If the empty member was adjoined first, use `insert_empty_closed` and `remove_empty_conclusion` from Consequence.lean.

## Proof

1. **Rounding.** Assign arbitrary real scores c to the positively weighted rows. Choose an inclusion-minimal cover T of all their points by positive-weight rows. Minimality gives private points. Subtract the minimum weight v in T from every weight in T. This lowers all nonempty loads by at least v, and removes at least one positive-weight row. Induct on the remaining support, now with capacity 1−v. Combining scores shows that some private family has sum of scores at least the weighted score. Ties can always be resolved in favor of a disjoint family when the resulting score equals the weighted score. Indeed, continue into the smaller support when scores tie and there is residual capacity. If the minimum weight is the entire capacity, any two members meeting would violate that capacity. This proves the arbitrary-score statement `FranklPacking.roundStrong` by finite induction, without any linear programming theorem.
2. **Private rows.** All 2^r subunions of r privately witnessed rows are distinct. A point in d of these rows occurs in exactly 2^r − 2^(r−d) of those subunions. If two of the r rows overlap, some point therefore appears in at least three quarters of the subunions. This suffices for m ≤ 3·2^(r−1).
3. **Disjoint rows.** Suppose instead that the r rows are pairwise disjoint blocks. Remove their 2^r subunions, leaving a residual family Q of size q. Pick one representative in each block. Let L(Q) be the sum over Q of the number of representatives missed. For an arbitrary family stable under adding any whole block, one has L(Q) ≤ C(q) for *every* representative choice, where C(n) = n log₂(n)/2 and C(0) = 0. To see this, find a row missing a representative, and split off the class G of all rows with the same intersection with its block. Adding the whole block injects G into the remainder R. The class G is stable under adding other blocks, and R is stable under all upgrades. Induct on the number of rows and use C(g)+C(r')+min(g,r') ≤ C(g+r'), the chord bound for binary entropy on [0,1/2].
4. **Residual estimate.** The actual Q can fail stability only when a row exits to the removed cube by completing its sole partial block. In this case split off G by that partial intersection. All other blocks can still be added freely to G, and R satisfies the same exit condition as Q. Prove simultaneously L(Q) ≤ C(q)+q for all representative choices and L(Q) ≤ C(q) for some choice. The first follows immediately by the induction bounds. For the second, if |G| ≤ |R|, optimize the representatives on R and charge the extra |G| possible misses to the entropy chord. Otherwise choose a representative in G's fixed nonempty intersection and use the arbitrary-choice bound on R. This time the extra |R| is absorbed by the same chord. The selected representatives miss exactly half the rows each in the removed cube. Since q ≤ 2^r, they together miss at most rq/2 in the residual family. Some representative therefore occurs in at least half of F.
5. **Combination.** For unit scores, the rounding step gives at least s privately witnessed rows, with disjointness in the equality case. If s ≥ k and m ≤ 2^(k+1), we either have more than k private rows, or k disjoint rows. If s > k and m ≤ 3·2^k, at least k+1 private rows suffice.

## Reproduction and scope

Run [replay.py](replay.py) as described in the [reproduction instructions](README.md#reproduction). [The recorded checks](checked.txt) use the three standard Lean axioms. No Frontier verdict has been obtained for the unrestricted conjecture.

## Profile motivation

Consider the maximal entropy f(t) of a random row of F with all membership probabilities ≤ t. If f(t)/h(t) were nondecreasing up to t = 1/2, for binary entropy h, then Frankl would follow. Otherwise the uniform law would maximize f(t) throughout a left-neighborhood of 1/2, so f(t)/h(t) would strictly decrease there whenever F has more than one member. The dual objective at nonnegative point prices u is

    log Σ_{A in F} exp(−u(A)) + t Σ_i u_i,

where u(A) = Σ_{i in A} u_i. **Profile.lean** proves this is at least s h(t) for every feasible packing of weight s and every 0 < t < 1. More precisely, the price sum on the left can be restricted to points in the support of the input rows. To prove this, round with scores log(1 + exp(−u(A))). For the chosen private rows, the product of (1 + exp(−u(A))) is bounded by the partition sum, since all subunions are distinct and overlap only reduces prices. The scalar bound log(1 + exp(−a)) ≥ h(t) − t a follows from log concavity.

The corresponding lower bound on f itself also has a direct argument. The cover peeling proof decomposes the packing into a mixture of private row indicators, with the empty family for unused capacity. Given the sampled private family, independently include each selected row with probability t and take their union. Private points recover the independent bits, so conditional entropy averages to s h(t). The unconditional frequencies are at most t by a union bound and the packing constraints. Conversely, if ν is the maximum packing weight, any law with all marginals ≤t has nonempty probability p≤ν t by taking weights equal to its nonempty probabilities divided by t. Its entropy is at most h(p)+p log(m−1) for m>1. Thus f(t)/h(t) tends to ν as t decreases to zero. This last distributional interpretation and limit are mathematical observations outside the Lean code. The dual lower bound alone does not imply monotonicity of f(t)/h(t).
