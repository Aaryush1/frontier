# Coloring almost disjoint families with no singleton intersection

The pinned catalogue asks whether a family of countably infinite sets
has Property B whenever any two different members meet in a finite set
of cardinality other than one. The answer is yes. An earlier public
formal proof appears in Cameron-Lyons's
[open-math-agents PR 43816](https://github.com/lefttosolve2/open-math-agents/pull/43816)
using Claude Opus 5.5. The argument below was developed independently,
with no use of their source code. It makes no claim of priority.

## Reservations

Work first with a nonempty family. It suffices to assign colors to a
nonempty set of vertices so that every edge touching this set is already
split, meaning that it contains assigned vertices of both colors. Indeed
Zorn's lemma on such partial colorings gives a maximal one, and if any
edge remains disjoint from its domain, apply the partial construction
to all remaining edges and extend.

At each finite stage the permanently assigned vertices form two disjoint
sets. For each color c we also reserve some unassigned vertices for c.
Reservations for different colors are disjoint. Reservations come in
levels. Write R(c,k) for the vertices currently reserved for c at levels
at most k, with R(c,0) empty. At stage n there are no levels above n.
Each total R(c,n) is contained in the union of finitely many edges with at least one permanently assigned point.

If an edge already contains an assigned vertex and still misses color c,
it has at least one c-reservation. For an edge with only finitely many
such reservations we maintain the following rule. Until the edge receives
color c, every prefix R(c,k) meeting it continues to meet it, and the
total number of c-reservations in the edge stays finite at each stage.
Old levels can only shrink. At every step we remove only finitely many
old reservations. Thus an infinite intersection with a reservation set
stays infinite at all later finite stages.

## Assigning any chosen vertex

Give the vertex x color c, respecting any existing reservation. Old edges
which thereby split need no further attention. We must arrange reservations
of the opposite color d for every edge through x previously having no
assigned points. If there are none, just remove the reservation of x.
Otherwise choose one such edge W and form a finite collection U initially
consisting of W. We shall reserve for d all still unassigned points in the
union of U which are not reserved for c. Each new edge B through x must therefore have a point in this union
outside the surviving c-reservations. Initially B meets W at some vertex
other than x by the no-singleton condition, using that W itself has at
least two points when B equals W. W itself meets only finitely many c-reservations,
since every edge used to support reservations already has an assigned
point. W will therefore receive infinitely many d-reservations.

Process the old c-levels in increasing order. We maintain that each such
B has an unassigned point in the union of U outside the surviving prefix
processed so far. At level k, consider all c-reservations of this exact
level lying in the union of U. There are only finitely many. Delete as
many of these as possible while preserving every nonempty c-prefix
intersection on the old, still unsplit edges with finite c-reservation
trace. These deletions do not harm infinite traces.

Each point y in the finite set which we have to keep has a witness
edge E. This is an old edge with color d already assigned, no assigned c,
and with y the sole surviving reserved c-point in its prefix through
level k. Indeed, a prefix that would become empty by deleting y must
include level k. Its intersection with the prefix ending at k is then
also the singleton y. Add one such E for each kept y to U. Their
c-reservation traces were finite, as required for the next step.

If B loses its current witness at this step, that witness is just such
a kept point y. Now B meets E at y and therefore at a second point.
This second point is unassigned, because B had no previous assignments
and E excludes x. It lies outside the surviving c-prefix through k, as
desired. The induction ends after the finitely many old levels.

Introduce the resulting d-reservations as a new last level. A previously
unsplit edge missing d has an assigned c-point so differs from each
added witness E, and it differs from W unless W was just assigned its
first vertex. Consequently its new trace grows by only finitely many
points. Every new B other than W likewise has finite trace, since no
added E contains x. The rules are restored.

## Finishing a partial coloring

Begin by assigning a vertex on an edge. Continue for countably many stages
with a fair schedule. Every current reservation set is countable because
it is contained in a finite union of countable edges. Schedule each vertex
in the current reservation sets for eventual assignment. Also schedule
a task for every edge meeting a current reservation set infinitely.
There are only finitely many such edges per stage, by almost disjointness.
For this second task, give an unassigned point in that edge the prescribed
color, choosing it from the corresponding current reservation set.
Such a point always exists by persistence of infinite traces.

At the limit, take the union of the permanent assignments. Consider any
edge touched at a finite stage. If a missing color had an infinite
reservation trace, the second kind of scheduled task supplies the color.
If the trace was finite, its old prefix must keep at least one unassigned
reserved vertex until the color is supplied. Yet every one of the original
finitely many vertices is eventually assigned, and old prefixes only
shrink. The color is therefore supplied in this case too. This proves
the required partial extension and hence the result.

The same reasoning allows edges of any countable cardinality at least
two. For finite W, the level procedure produces a reservation for W as
for every other new edge. In the Lean code the internal argument uses
countability and the existence of a second intersection point even when
the two edges coincide.
