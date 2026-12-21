# A rank-eight threshold for five-point generators with bounded triple degree

Let A be a finite union-closed family of distinct finite sets on a nonempty type, other than {∅}. Let G⊆A generate each nonempty member by unions. Suppose

* every generator has at most five points,
* every triple of distinct points is in at most two generators,
* every active point belongs to at least eight generators.

Then some point occurs in at least half the rows. This improves the threshold nine in the incidence moment argument. The proof here is a mathematical reduction plus an independently checkable collection of finite integer certificates. It introduces a way to use closure even when unit payments to minimal outputs alone cannot satisfy the required budgets. The unrestricted Frankl conjecture remains open.

## Budget at a point

We use the decomposition described in `GraphTransversal.md` and `moment/GraphMoment.md`. Here are the relevant facts to make the proof self-contained. Assume A has at least one active point. For p define Dₚ to be the inputs s∈A missing p and with s∪{p} absent from A. Define Lₚ to be the rows t∈A containing p for which t∖{p} is absent from A. Every other row belongs to a pair differing at p only. If all points are strictly rare then |Dₚ|>|Lₚ|.

An input s∈Dₚ can use t if t∈A is an inclusion-minimal extension of s containing p. Minimal extensions exist. They are exactly the distinct minimal sets among s∪x for generators x through p. In particular t∖s has at least two points. At a fixed t define Bₚ as the union of all differences t∖s of inputs that can use t. Only points with nonempty Bₚ are senders at t.

Every row inside t containing p contains Bₚ, by adjoining that row to each input. If Bₚ and Bᵣ meet, an input for p missing a common point must miss r by this implication, hence r∈Bₚ. Likewise p∈Bᵣ. It follows that rows inside t containing either contain both. Thus the inputs, and hence the blocks, are identical. Distinct blocks are disjoint. Every point in Bₚ other than p is locked at t. For a block B with a senders, there are therefore at least |B|−1 locks if a=1 and |B| locks otherwise.

For each fixed p it suffices to account for all |Dₚ| at rows t where p is a sender, within the following budget per t,

    |B| − 1                      if a = 1,
    |B| / a                      if a ≥ 2.

Indeed summing over the senders and then over t pays at most the total number of locks. This contradicts strict rarity. The budget is available whenever p is a sender regardless of which inputs we choose to account for there.

Write Pᵢ=xᵢ∖{p} for the r petals of p, one for each generator through p. They have size at most four. Any pair of peers occurs in at most two petals. If a petal is empty, Dₚ is empty and the point requires no calculation. Pad smaller petals to size four with fresh points used once, distinct in all incidences. Call these points permanently present in every input and output during the calculation for p. This preserves residuals Pᵢ∖s, the minimal-extension test and the whole budget. The padded petals are distinct.

## Most points by a quadratic bound

Give the petals nonnegative weights μᵢ summing to one. It suffices that for every Y contained in some petal,

    ∑ᵢ μᵢ 2^|Pᵢ∩Y| ≤ |Y| + 1.                                 (1)

Indeed from each input send μᵢ to a minimal extension contained in s∪{p}∪Pᵢ. At t write Y=B∖{p}. All active petals at t contain Y, and at least one is active. For a payment through Pᵢ, the distinct residuals R=t∖(s∪{p}) are nonempty subsets of Pᵢ∩Y and contain all a−1 other senders. For a=1 the bound is the left side of (1) minus one. For a≥2 it is the left side divided by 2^(a−1), at most |B|/a.

Let D count pairs of peers occurring in exactly one petal. Let E count unordered pairs of disjoint petals. We show (1) whenever

    2D + E ≥ r (26 − 3r).                                       (2)

This is automatic for r≥9. Define the symmetric matrix M by the size of intersection of two petals, allowing both petals to be the same,

    j              0       1      2      3      4
    Mᵢⱼ          −1/2      0      2      6     14.

Each entry dominates 2^j−2. The sum of all entries is 26r−2D−E. Indeed off the diagonal and away from disjoint pairs use twice the number of pairs in the intersection. There are (6r−D)/2 peer pairs shared by two petals.

On the probability simplex minimize μᵀMμ. By the uniform vector the minimum c is at most 3. Moving mass between two positive coordinates shows (Mμ)ᵢ=c wherever μᵢ>0. The bound c≥14μᵢ−(1−μᵢ)/2 gives μᵢ≤7/29<1/4 for every i. There is at most one other petal meeting Pᵢ in size three, since two triples in a four-set share a pair. Thus on a zero coordinate (Mμ)ᵢ≤2+4·(7/29)<3. This proves (1) for four-element Y. For zero or one element (1) is immediate. For two elements only two petals can give a positive value to 2^j−2 and each has weight at most 1/4.

For a three-set Y, first suppose Pᵢ and Pₖ contain it. No other petal meets Y in two points. Adding the bounds (Mμ)ᵢ,(Mμ)ₖ≤3 gives 21(μᵢ+μₖ)−1≤6, which suffices. Otherwise only Pᵢ contains Y. If x=μᵢ≥1/8 use (Mμ)ᵢ≤3, observing that the diagonal saves 8x on restricting to Y. For x≤1/8 let S be the other petals meeting Y in two points and let b be their total weight. We have |S|≤3. If |S|≤2, then 6x+2b≤6/8+1<2. If |S|=3 these three petals meet pairwise, so summing their three row bounds gives

    14b + 6x − (3/2)(1−x−b) ≤ 9.

Hence 6x+2b≤(156x+42)/31≤2, as required. This proves (1).

## The remaining eight-petal profiles

Now r=8 and 2D+E<16. There are between eight and eleven distinct peers. The lower bound follows by counting 48 incidences of peer pairs, each used at most twice. For the upper bound let v be a peer in d petals, and ℓ the number of singly used pairs through v. We have ℓ≥4−d. This is immediate for d=1. For d=2 use distinctness of the two petals. For d=3 use oddness of 3d. Summing gives 2D≥4m−32 for m peers, proving m≤11. Also 3d≤2(m−1).

Partition all actual rows by their trace outside p and the peers. Within one such fiber, encode rows without p by masks s on the peers. The set S of masks avoiding every petal contains exactly the potential unavailable inputs. Each realized such input gives one mask, injectively in this fiber. A certificate prescribes a nonempty inclusion-minimal residual y among Pᵢ∖s. The payment goes to the row obtained by adding p and y. It is a minimal extension. Write t=s∪y for the output mask, dropping p.

For fixed t let H be the intersection of all petals contained in t. For every Y⊆H and Z⊆Y, count all certificate assignments reaching t with Z⊆y⊆Y. The checker requires

    count ≤ |Y|                                  if Z is empty,
    (1+|Z|) count ≤ 1+|Y|                        otherwise.

Applying this to Y=B∖{p} and Z the other senders proves the budget. Only realized inputs need be counted, so omitting unused assignments preserves the bound.

Twenty-five of the twenty-six profiles have direct tables for all S. One symmetric profile has the following petals in decimal bit masks,

    212, 204, 178, 170, 113, 105, 23, 15.

They can also be described by choosing one peer in each of four pairs, with a parity restriction on three of the pairs. In this profile 130 masks have all minimal outputs among just 32 four-peer-core outputs of budget four. Thus direct routing can cover at most 128 of them. Closure resolves the shortfall.

Use the direct table `reserve.txt` on its 57 listed inputs. The other 130 are split between four alternative tables, each omitting one input of the first pair below and one input of the second pair. The omitted inputs are chosen separately in each fiber. Prefer an unrealized mask in each pair.

    first pair       union      reserved output
    163, 228          231             239
    second pair
    147, 201          219             223

If both masks of a pair occur, their union is an actual row in the same fiber, absent p, still avoiding all petals. Its reserved output is a minimal extension. Therefore p has a nonempty block at this output, and the budget there is at least one. Account for the omitted unit at this output. No other payments for p in this fiber use either reserved output. The `reserve` and `omit` tables also use disjoint sets of outputs for p. This pays every input, completing the proof.

## Reproducibility

Run `python3 verify.py` from this directory with Python 3.10 or newer. The check needs only Python's standard library. `verify.log` records the output.

The checker independently enumerates all incidence matrices of the residual profiles. Label petals as rows, peers as nonempty columns. After permuting labels we may take the columns in decreasing order of sizes, then decreasing binary masks, and the rows in decreasing lexicographic order. To see this choose the lexicographically greatest list of column masks among all simultaneous relabelings respecting the size order. Any inversion of rows or equal-size columns would contradict maximality. Thus within any group of still tied rows a new column takes an initial segment. The test `need` counts pending pair incidences from each existing column to future ones. Each future column can use at most two, and an odd demand forces one singly used pair. All cuts follow from these observations and the degree bounds above.

The canonical profile identifier iteratively splits ordered groups of rows according to each column. The recorded counts in each group determine the next split, so equal identifiers imply incidence isomorphism. The checker removes one identifier for each verified table and requires the coverage set to become empty. It also checks the two reserved unions and all output disjointness conditions.

The argument and code are by OpenAI GPT-6, extending the team's block accounting. Construction used C++/g++, Python, SciPy, NumPy and HiGHS. The verification uses integer and bit-set operations in Python. No priority claim is made.
