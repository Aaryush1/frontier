# Searching for smaller Petersen coloring counterexamples

The starting point is the pair of 52-vertex graphs of [Goedgebeur, Jooken,
Máčajová, Mattiolo, Mazzuoccolo and Ulyanov](https://arxiv.org/abs/2608.10028).
Both are covered by our [checked Lean proof](../../attempts/petersencoloringconjecture.petersen-coloring-conjecture/20261219-aaryush1-164e00/solution.lean).
This directory contains a separate computational experiment. It varies all
three pieces at once. The scope is the indicated family of graphs. A smaller
example outside the family is possible.

## Search family

Each piece is a finite connected simple triangle-free graph with 3, 5, 7, 9,
11, 13, 15 or 17 vertices, maximum degree at most three and five free edge
ends. A vertex of degree one supplies two such ends. Divide the ends into
an ordered pair of inputs, an ordered pair of outputs and one central
connection. Place three pieces in cyclic order, matching outputs to the
next inputs and joining the central connections to a single new vertex.
We are interested in bridgeless cubic graphs.

| Quantity | Value |
|---|---:|
| Graphs generated with geng | 799,038 |
| Pieces with no boundary assignment, each with a forced bridge | 2,086 |
| Distinct nonempty tables in the initial labeling | 284,855 |
| Orbits of boundary tuples seen under Petersen symmetry | 106 |
| Piece tables retained before reordering their five ends | 523 |
| Distinct retained tables after reordering | 52,859 |
| Compatible triples of boundary tuple orbits | 1,478 |
| First and second piece pairs tested | 127,630,517 |
| Third-piece comparisons performed in parallel using bitsets | 5,057,204,410,489 |
| Surviving representative triples | 2 |

## Method

The 15 colors are the edges of a Petersen graph with an outer cycle, an
inner star and five spokes. Each incident triple of labels must be the
star at some Petersen vertex. A depth-first search extends a partial
assignment, visiting vertices in a fixed greedy order. A piece can be
summarized by the set of extendible color tuples on its five ends. The
Petersen automorphisms act transitively on the ordered stars. We fix the
first star and store one orbit index per tuple. The search code numbers
the colors differently from the Lean proof.

If a piece has no admissible tuple, a separate Python check verifies that
some edge disconnects a nonempty set of vertices from every free end.
That edge will be a bridge in any completed graph. For nonempty tables,
process pieces by increasing order and then table size. Discard a table
when a retained table on at most as many vertices is a subset. If the
smaller table allows a coloring, the larger table allows that same
boundary tuple and therefore also admits a coloring in that context.
This argument is invariant under any permutation of the ends. We keep
every distinct permutation for each representative that survives.
Consequently the search counts representative triples, not all ways
to label the completed graphs.

A rotation selects a smallest piece first. Reversing the cycle and
exchanging the two connections on either side let us choose a canonical
table for that piece. The unused exchange of the connections between
the second and third pieces reduces the choices for the second. The
third table ranges over every stored orientation of at least the first
piece's order. At the center fix one ordered star. For each pair of
boundary orbits, precompute the third orbits that can close the cycle,
matching actual edge colors across all joins. A bitset intersection
finds every third table avoiding all permitted orbits. The final
histogram in `expected/search.log` confirms that the unused early
cutoff for fewer than ten excluded orbits never fires.

The two hits each have 52 vertices. The independent script
`verify_hits.py` reads the Lean adjacency lists, reconstructs both
graphs from graph6 plus the zero-based lexicographic permutation indices,
and finds explicit isomorphisms. It verifies the full adjacency relation
under each bijection. See `expected/matches.log`.

## Reproduction

Use Bash, GNU coreutils, Python 3.10 or newer, a C++20 compiler with
128-bit integers, and [nauty](https://pallini.di.uniroma1.it/) by Brendan
McKay and Adolfo Piperno. Our run used nauty 2.8.9. From this directory run

```sh
./replay.sh
```

If your system calls the executable `geng`, run `GENG=geng ./replay.sh`.
The script uses a new temporary directory, prints its path, and leaves
the generated files there. It compares the five logs and checksums of
the graph6 streams and key intermediate tables to the stored run.
Graph order and hence internal index numbers can depend on the generator
version. Keep Python and C++ assertions enabled. No external graph library
is needed for the final isomorphism check.
