# Erdős 1183(iii)

Let F(n) be the maximum size of a monochromatic union-closed family
guaranteed in every binary coloring of the subsets of an n-element set.
We prove that F(n) eventually exceeds every fixed power of n, while
it is eventually smaller than (1+ε)^n for every ε>0.

The public introductory comments for the proof in
[open-math-agents #21273](https://github.com/lefttosolve2/open-math-agents/pull/21273)
by tbarton16 credit Przemyslaw Chojecki for the upper bound and Deep
Bhattacharjee, Priyabrata Mandal and Ushashi Bhattacharya for the lower
bound. That source mentions shattering and random coloring, and gluing
block cubes by multidimensional Hales-Jewett and local rearrangements.
We derived the details below from these pointers, without reading
the earlier proof bodies. We make no claim of priority.

## Lower bound

Fix d. Apply the ordinary Hales-Jewett theorem with alphabet {0,1}^d
and two colors to obtain a finite index set I. Put H=d|I|+1 and
B=2^((d+1)|I|). We prove

    m^d ≤ B F(n) whenever Hm ≤ n.

Use d groups of m blocks each with |I| cells per block, embedded in the
ground set. Choose one block s(i) per group, and an arbitrary binary
array on all cells. Apply Hales-Jewett by varying only the selected
blocks, using one letter of d bits at each index in I. The resulting
line is a monochromatic cube with d independently selectable bits.
Record its top T, its nonempty wildcard mask M ⊆ I, and the original
bits of the selected blocks.

There are m^d 2^(dm|I|) choices of support and array, but only
B 2^(dm|I|) possible records. Within one record the support tuple s
uniquely determines the original array because T retains all cells
outside the support. Hence some record occurs with at least m^d/B
distinct support tuples.

The cubes sharing that record have the same color, that of T. Their
union is union-closed. Each member of a cube removes the mask from
some selected blocks of T. A union intersects the two deletion patterns.
It removes the mask exactly in those groups where both members delete
the same selected block, hence is a member of the first cube. The bottom
members that delete on every chosen block are distinct for different
supports, since the mask is nonempty and T contains the corresponding
positions. This proves the finite bound. Apply it with d larger than
the desired exponent and m=⌊n/H⌋ to obtain the first growth assertion.

## Upper bound

For nk+2 < 2^k we prove F(n) ≤ (n+1)^k. A union-closed family
shattering k coordinates contains k generators with distinct singleton
traces there. Their nonempty unions are 2^k−1 distinct members. There
are 2^(nk) ordered choices of generators. In a uniform binary coloring
the probability that a fixed family of 2^k−1 sets is monochromatic is
2^(2−2^k). The union bound is strictly below one. The Lean proof counts
such colorings by recording the common bit and all bits outside the
family.

Thus some coloring precludes every union-closed monochromatic family
from shattering k coordinates. The Sauer-Shelah inequality bounds the
size of such a family by its number of shattered sets. Each of these
sets can be recorded by k entries from the n coordinates and one blank
symbol. This proves the finite upper bound.

Take k=⌊√n⌋. For large n, nk+2<2^k and n+1<(1+ε)^k by exponential
growth, so (n+1)^k<(1+ε)^(k²)≤(1+ε)^n. The finite bound also allows
a smaller k of order log n. Only the displayed statements of part (iii)
are being claimed for this attempt.
