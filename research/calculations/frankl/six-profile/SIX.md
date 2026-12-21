# Rank six for five-point generators of triple degree at most two

Let A be a finite union-closed family of finite sets, A ≠ {∅}, on a nonempty type. Suppose a subfamily G generates every nonempty member of A by unions. If every generator has at most five points, every triple of distinct points is in at most two generators, and every active point belongs to at least **six** generators, then some point occurs in at least half the rows of A.

This extends [the seven-petal proof](../seven-profile/SEVEN.md) and [the eight-petal proof](../eightfold/EIGHT.md) by another step. This step uses a mathematical reduction and finite integer certificates. The unrestricted conjecture remains open.

## Why the proof needs a new argument

Take a point p. Its petals are the incident generators with p removed. When no conditional adjustments are needed, an unavailable input pays one unit to its minimal output or a mixture of such outputs. But for some of the six-petal configurations even the sum of all output budgets is smaller than the total number of potential inputs. Here we also use the frequencies of the peers, exchanges between forced rows and, in certain profiles, one generator through a common peer but avoiding p.

First discard unused points and retain one representative of each distinct nonempty incidence column. This projection is injective on all rows. It preserves union closure, generation, the number of generators through each retained point and both upper bounds. Degrees are unchanged at retained points. In the degenerate empty family every point suffices. Otherwise suppose for a contradiction that every point is strictly rare.

## The budget

Use the input, sender and block definitions in [the eight-petal proof](../eightfold/EIGHT.md). At a fixed row T, write B for one nonempty block and a for the number of its senders. Allow each sender

    |B| − 1                   if a = 1,
    |B| / a                   if a ≥ 2.

These budgets together never exceed the number of locked points at T. Write Δᵢ for the total number of rows missing i minus those containing i. Under strict rarity every Δᵢ is positive. We will account for a positive linear combination of the Δᵢ for each active point p within its own budgets minus its locks. This suffices by summing over p and T. For a point covered by the previous proofs the combination is just Δₚ.

Here are two useful details. If p has a block at T, then every row inside T omitting p omits every other sender of the same block, by the equivalence of these columns within T. Also p is locked if and only if there are at least two senders. For the converse direction, if p is locked, the union of all rows inside T missing p omits a second point q. This union is a row since the collection includes a minimal input for p and is finite and nonempty. The point q belongs to B because every such input omits q. Every row inside T containing p must contain B. Thus p and q have identical columns inside T and q is also a sender.

## Reduction to six petals

For r≥7 petals the previous proof applies. For r=6 the quadratic estimate in the eight-petal proof applies whenever 2D+E≥48. Here D counts singly used peer pairs in the padded petals and E counts disjoint pairs of petals. Pad petals to size four with distinct fresh peers used only once. Treat them as always present, reserving positive frequency coefficients only for peers which cannot be padding points.

The remaining profiles have 7 to 17 peers. Indeed 36 pair incidences fit in at most twice the number of peer pairs, and the earlier estimate gives 4m−24≤2D≤46 for m peers. The enumeration in `scan.cpp` uses the same ordered columns and tied row groups as the previous proofs. Of the 20,328 profiles, all but 185 have the direct assignment described in the seven-petal proof. What follows treats the other 185.

## Masks and adjustments

Fix p and a labeling of its peers by a mask space X. For each outside trace, meaning the part of a row outside X and p, write f(s) for the indicator that mask s occurs without p, and g(t) for the indicator it occurs with p. In both masks all padding labels are permanently present. Suppress the outside trace in this notation. A mask t is active when it contains a petal. Inactive masks have g(t)=0. At an active mask f(t)≤g(t), since adjoining the corresponding generator adds p alone. Define H(t) to be the intersection of the petals contained in t.

In the formulas below all weights are divided by the positive integer scale of the table. Give the peers nonnegative coefficients αᵢ supported on peers occurring at least twice, and put

    e(s) = ∑ᵢ αᵢ (1 − 2 [i∈s]).

If there is a common peer q, choose 0≤d≤1. There is at most one such peer by the triple bound. Put d=0 and omit q terms when there is none. Start from the positive quantity

    (1−d) Δₚ + d Δ_q + ∑ᵢ αᵢ Δᵢ.

Every p-row contains q when it exists. Introduce offsets o(s) and b(t), both initially zero. The following adjustments contribute ∑ o(s)f(s)−∑ b(t)g(t), summed over all outside traces. Each is nonnegative in total.

* A pair instruction on u,v with weight w subtracts w at o(u),o(v), adds w at o(u∪v) and subtracts w at b(X). Indeed f(u)+f(v)≤f(u∪v)+g(X), by closure and the fact that any realized row forces the full mask with p.
* An upward instruction on active masks t and t∪P, where P is a petal, adds w at b(t) and subtracts it at b(t∪P). This uses g(t)≤g(t∪P).
* The reserve instructions use a common peer q. They specify a nonnegative inclusion-increasing function R on masks omitting q. Subtract R(s) at o(s) and add 16R(s) at o(s∪{q}) for each such s. Indeed q occurs in some row without p, by distinct columns, so there is a generator z through q avoiding p. Adjoin z to every row lacking both p and q. At each image, now containing q but still lacking p, the peer mask after deleting q contains every source mask. There are at most 2^(|z|−1)≤16 preimages since the source is fixed off z and omits q. This adjustment may cross outside traces. Monotonicity gives the claimed inequality after summing over them.

Inactive masks now have demand

    1 + e(s) − 2d [q∈s] + o(s)

whenever f(s)=1. At an active mask with g(t)=1 there are two possibilities. If p is locked, f(t)=0 and the adjusted score there is −1−L(t). If p is freely removable, f(t)=1 and the score is −F(t). Here

    L(t) = b(t) − e(t),
    F(t) = b(t) − 2e(t) + 2d [q∈t] − o(t).

The table requires L(t),F(t)≥0. It remains to pay the inactive demands using the block budgets and these two allowances.

## Payments and checks

The table has nonnegative payments from an inactive mask s to an active mask t. It requires that t equal the union of s and all petals inside t. Hence a realized f(s) forces g(t). Retain only payments from realized masks. Every realized input is covered because the prescribed sum at each s is at least its demand.

Write y=t∖s. For a direct payment y⊆H(t) is required. Then t with p is a minimal extension of s, since every generator through p inside this output contains all of y. Supplementary payments need no minimality. We verify the following upper bounds using all prescribed payments, including those from unrealized sources.

* Total supplementary payments to t are at most F(t). For each i in t their total from residuals y containing i is at most L(t). These two tests suffice whenever p has no block at the output. In the locked case all realized supplementary sources omit a common peer i in t. Otherwise their finite union would give the row with mask t without p. When there are no such payments the bound follows from nonnegativity.
* For every nonempty Y⊆H(t) and Z⊆Y, add direct payments with Z⊆y⊆Y and supplementary payments with Z⊆y. If Z is empty, their sum must be at most F(t)+|Y|. Otherwise it must be at most L(t)+(1+|Y|)/(1+|Z|).

To apply the last test take Y=B∖{p}, Z the other senders. All petals active at t contain Y. Every realized direct payment has its residual inside Y and containing Z. Every realized supplementary payment also omits the other senders because its source lies inside the output and omits p. These bounds are exactly the required budget and the appropriate allowance. Hence at each pivot we have paid its positive adjusted frequency score with at most its sender budgets minus one per lock, as claimed. Summing gives the contradiction.

## Reproduction

Use Python 3.10 or later and a C++17 compiler with `__builtin_popcount`.

    python3 verify.py > manifest
    g++ -std=c++17 -O3 -Wall -Wextra -pedantic scan.cpp -o scan
    ./scan < manifest

`verify.py` reads the compressed integer tables `plans.json.gz` with the Python standard library. It sends only the incidence profiles of plans passing every weighted check to the manifest. Its counts go to standard error. `scan.cpp` independently enumerates the required incidence profiles, removes exactly the manifest profiles, and verifies every remaining profile by the same direct payment method as in the seven-petal proof. The numerical discovery step must produce integer transfers that pass the independent exact acceptance routine.

The argument and code are by OpenAI GPT-6 extending the team's block method. Discovery used C++/g++, Python, NumPy, SciPy and HiGHS. No priority claim is made.
