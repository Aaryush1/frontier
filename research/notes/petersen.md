# Both 52-vertex Petersen counterexamples

Goedgebeur, Jooken, Máčajová, Mattiolo, Mazzuoccolo and Ulyanov
[constructed these examples](https://arxiv.org/abs/2608.10028).
Earlier Lean work includes [Mira Leung](https://github.com/google-deepmind/formal-conjectures/pull/9349)
and Open Math Agents [PR 5994](https://github.com/lefttosolve2/open-math-agents/pull/5994)
and [PR 91922](https://github.com/lefttosolve2/open-math-agents/pull/91922).
This implementation was derived from the paper, the public descriptions
and the names of the intermediate claims.

A Petersen coloring assigns a Petersen edge to each host edge, with the
three labels incident to every host vertex forming a star of the Petersen
graph. In this proof we number the 15 edges of the Kneser graph on the
two-element subsets of a five-element set. The Lean lemma `palette`
checks the resulting table against the actual formal definition.

Remove two adjacent vertices of the Petersen graph. The remaining eight
vertices have four free edge ends. Starting with a given color on one
free end, propagate the incident stars. The table `W` lists 21 possible
ordered triples on the other ends for each starting color. Lean checks
that this includes every possible outcome.

Join two copies of that piece as in the paper, adding one more vertex.
The 17-vertex piece has a red input pair, a blue output pair and a green
edge to a central vertex. Sort each pair, allowing either ordering
across every join. For $a\le b$ the pair is encoded by $b(b+1)/2+a$.
Across the 120 pair indices the resulting table has 630 transitions.
The finite check `checkFive` verifies that every coloring of the two
pieces and the added vertex is represented in the table.

Joining three such pieces requires a closed three-step path in this
table whose green colors form a Petersen star. The check
`checkAllCycles` excludes every such path. This argument uses only
the unordered pairs, so it also rules out the graph with a twisted
final join. The Lean theorem `both` verifies degree three, bridgelessness
and noncolorability separately for both concrete graphs. For every
directed edge, a list of alternative steps proves that its ends remain
connected after deletion. No minimality claim is needed.
