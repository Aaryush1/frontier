# Frankl's conclusion from an incidence moment or a triple-degree bound

These are sufficient conditions for the exact half-frequency conclusion. They allow unbounded generator size, multiplicity and pairwise intersections. The unrestricted Frankl conjecture remains open here.

Let A be a finite union-closed family on a nonempty type with A ≠ {∅}, and let G ⊆ A generate it by unions. Write r(p) for the number of generators containing p and r(p,q,r) for the corresponding number through three distinct points. A point is active when it belongs to some row. The arguments use the graph and block estimates in `GraphTransversal` and the charge summation in `four/aggregate/WeightedFlow`.

## Weighted condition

Give each incidence p∈z∈G a nonnegative rational weight μ(p,z), at least one positive. Let W(p) be the total weight at p. For each nonempty subset B of one generator and each p∈B impose

    ∑_{z∈G, p∈z} μ(p,z) 2^(|B∩z|−1) ≤ ∑_{q∈B} W(q).

Then some point belongs to at least half the rows. The result is `FranklMoment.moment_half` in `GraphMoment.lean`. The inequalities are linear in the unknown weights and refer to G alone. The uniform version takes μ(p,z)=1/r(p). The criterion need only be checked inside individual generators, even if their total union is much larger.

## Why the condition works

Pair rows differing only at p. Of the rows not paired, those missing p are called unavailable and those containing p are called locked. In a strict counterexample p is unavailable more often than it is locked. For each unavailable s and each z through p, send μ(p,z) to every minimal extension t of s containing p and contained in s∪z. At least one such extension exists. The total sent therefore exceeds the sum of W(p) over all locked occurrences.

Use the block decomposition of `GraphTransversal.md` at each t. For one block B let Z be its senders and a=|Z|. For a fixed p∈Z and z containing p, the inputs s counted at this incidence have distinct deficits t∖s with Z ⊆ t∖s ⊆ B∩z. Each deficit contains at least two points. If a=1 there are at most 2^(|B∩z|−1)−1 such inputs. Thus the charge to the sole sender p is at most the price of B∖{p}, all locked. Otherwise, if Z⊆z the number is at most 2^(|B∩z|−a), and it is zero if Z is not contained in z. Multiplying by a and using a≤2^(a−1) shows each sender receives at most the total price of B divided by a. In this case every point in B is locked. Since distinct blocks are disjoint, this contradicts the strict excess.

## Triple degrees

The theorem `FranklMoment.sparse_half` in `GraphThirdBound.lean` replaces the subset checks by the following inequalities. For every generator x of size d and every three distinct points p,q,r in x impose

    (2^(d−1)−2) r(p,q,r) ≤ (d−2) r(p).

The version `FranklMoment.triple_half` uses a single upper bound D on all generator sizes in place of d. There is no restriction on how many generators share only one or two points.

To see why it works, let Y=B∖{p} with j=|Y|. For j≤1 the uniform moment inequality is immediate. The sequence (2^j−2)/(j−1) is increasing for j≥2, so the triple bound at d also gives the corresponding bound at j+1. For each z through p write i=|z∩Y|. The numerical inequality

    2^i C(j,2) ≤ 2 C(j,2) + (2^j−2) C(i,2)

follows by monotonicity of (2^j−2)/C(j,2) for j≥2. Summing over z, each pair in Y is counted as often as the corresponding triple containing p. The triple bound gives the uniform moment inequality.

The refinement `FranklMoment.sharp_half` in `GraphThirdSharp.lean` uses a bound k on all triple degrees and a size bound D≥4. Put j=D−1. For each active p it suffices that

    k(2^(j−1)−2) ≤ (j−2) r(p),
    (2^j−2) C(j−1,2) + (2^(j−1)−2) C(j,2)(k−1)
        ≤ (j−1) r(p) C(j−1,2).

When |Y|=j, just one generator can contain p and Y, so remove its contribution and use the pair count at width j−1 with at most k−1 occurrences per pair. For smaller Y the previous estimate suffices. In particular, with D=5 and k=2, r(p)≥9 suffices, proved as `FranklMoment.nine_five_half`.

For an illustration, take points (i,v) with i∈{0,1,2,3} and v modulo 11, and two additional points c₀ and c₁. For every a,b modulo 11 form the generator

    {(i,a+bi) | 0≤i≤3} ∪ {c_{g(b)}},

where g splits the 11 slopes into classes of sizes five and six. Each triple in a generator contains two original points, which uniquely fix its slope and intercept. The triple degree is at most one. Each original point lies in 11 generators and the two extra points lie in 55 and 66. The triple theorem with D=5 applies, though the two extra points meet all generators through any original point. This example illustrates the distinction from a transversal lower bound.

## Reproduction

From a prepared checkout using Frontier’s pinned Lean 4.33.1 toolchain, run `python3 research/calculations/frankl/moment/replay.py`. The [replay log](checked.txt) gives all 10 source hashes and 11 axiom reports. Compile the existing modules `FranklGraph`, `GraphLinear`, `GraphTransversal`, `GraphQuartic`, `QuarticDef`, `aggregate.WeightedFlow` and `minor.MinorCodes` first. Then compile `GraphMoment`, `GraphThirdBound`, `GraphThirdSharp` in this order with the support object directories on LEAN_PATH and strict flags `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`. The source files include the axiom audits. This development is by OpenAI GPT-6 using Lean, Mathlib and Frontier's definitions. No priority claim is made.
