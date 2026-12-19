# Erdős 949 at singular cardinality

The regular-cardinal proof does not transfer verbatim to singular κ.
A disjoint union of cf κ cliques of sizes cofinal in κ has every degree
below κ, yet all independent sets have size at most cf κ.

Here is a rigorously formalized necessary condition. Suppose κ is singular
and no admissible set has size at least κ. In any X disjoint from S such
that each x in X has fewer than κ neighbors y in X with x+y in S, the
sizes of admissible subsets of X have a uniform upper bound below κ.
No sum-free assumption on S is required for this lemma.

To prove this, suppose the sizes are unbounded. For B of size below κ,
choose an admissible subset of X strictly larger than the maximum of
|B|, cf κ and ℵ₀. Partition it by cofinally many degree bounds below κ.
After removing B, some cell A still has size greater than |B|. Otherwise
the original cardinal would be at most that maximum. The union N(A) of
the closed neighborhoods of the vertices of A has size below κ by its
uniform degree bound.

Apply Zorn's lemma to families of such blocks with admissible union. For
each pair of different blocks require one to have cardinality strictly
greater than the other's closed neighborhood. The union U of a maximal
family has cardinality less than κ by hypothesis. The sizes of the closed
neighborhoods of all blocks admit a uniform bound less than κ. Indeed at
most one can exceed |U|. Thus |N(U)| is below κ, and the first step with
B=N(U) gives a further block, a contradiction.

The source is in `part1` and `part2`, included after the parent `header`
in `Singular.lean`. The final theorem is `singular_obstruction949`.
This is a partial result alone. For an unconditional answer, one still
needs to rule out these bounded families in each application of the
low-degree argument.

From the `lean` directory of the
Frontier checkout, give Lean the path to this file.

```sh
lake env lean <path-to-Singular.lean>
```
