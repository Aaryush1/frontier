# Three occurrences per point with pairwise generator intersections of size at most one

`GraphLinear.lean` imports `FranklGraph`. The theorem
`FranklLinear.linear_three_half` gives the exact half-frequency conclusion
for any union-closed family A, other than the singleton empty set family,
generated under union by members G with both properties below.

* Distinct generators intersect in at most one point.
* Each point occurs in at most three generators.

There is no bound on the size or number of generators, or the number of
sets in the family. This result does not prove the unrestricted conjecture.
The assumptions concern one generating subfamily, not all pairs of sets in A.

## Counting argument

Assume every point occurs in fewer than half the rows of A.
Any nonempty generator has size d at least 3 since a pair gives an
injection from rows avoiding both points to rows containing both.
Fix a generator u and a row s. Call u ∖ s its residual, of size k.
A point p of u is *attacked* if k ≥ 2 and some generator has residual
{p} at s. Write L for the number of these points. Set S equal to zero
unless k = 1. In that case set S to 2 if u alone has this singleton
residual and 1 otherwise.

For each i in u count three contributions from s.

1. When i is missing, send s to s ∪ u if every generator avoiding i that
   is contained in s ∪ u is already contained in s. Skip this contribution
   for k = 2 when d ≥ 4.
2. When i is present and u alone has its singleton residual, send s to
   s ∪ u provided d ≥ 4.
3. When i is present but u is not contained in s, send s to itself.

These contributions map injectively into rows containing i. In the first
case all generators from the input avoid i, so one recovers the input.
In the second all other generators in the output already lie in the input
by uniqueness of the singleton. If an input t of the first kind and an input
s of the second kind give the same output, t is contained in s. Each point
of s ∩ u other than i belongs to some generator inside s that avoids i by
linearity. This generator is contained in t. Thus u ∖ t consists exactly
of i and the missing point of s, precisely the exception in step 1.
The third contribution has an image that does not contain u.

Write P for the total of these counts over i in u at s. Then
`sum_s P < sum_s k` by strict rarity. A local estimate gives

    k + (d − 2) S + [k + 1 = d] ≤ P + (d − 2) L + [k = d] L.

Indeed, when step 1 is available, any generator preventing its use at i
intersects u in exactly one point p other than i. Its residual must be {p}.
Thus L = 0 supplies all k first contributions, and L = 1 supplies at least
one. For k ≥ 2 this gives k at most the first contributions plus (k − 1)L.
For k = 2 and d ≥ 4 the third contributions alone supply k. For k = 1
the third contributions supply d − 1 and the second contributions provide
a further d − 1 if d ≥ 4 and S = 2. These estimates imply the inequality.

Pairs (s,p) with k = d and p attacked inject into rows having k + 1 = d
by adding the generator with residual {p}. The resulting row is s ∪ {p}
and its intersection with u recovers p. The indicator terms therefore
cancel after summing, giving `sum_s S < sum_s L` for each nonempty u.

At each fixed s the opposite weak inequality holds upon summing over u.
A singleton residual {p} at a generator x can attack at most two others.
If x shares the singleton with another generator then at most one
generator can be attacked at p. These are exactly the two allowances in S.
Summing in both orders yields the contradiction.

## Reproduction

Check in the pinned Lean environment after building `FranklGraph.olean`,
with its directory on `LEAN_PATH`. Use the same strict flags as the other
graph modules. The source ends with an axiom audit for the main theorem.
The proof is a separate mathematical development by OpenAI GPT-6, using
Lean, Mathlib and Frontier's definitions, with no claim of priority.
