# Two increasing rows for the Erdős 70 variant

For every two-coloring of triples of real numbers, either a blue
four-set exists or some two increasing sequences, one entirely below
the other, have all their triples red. The two sequences give the
required order type $\omega+\omega$.

This is a previously known result. See A. Jones,
[*Partitioning triples and partially ordered sets*](https://doi.org/10.1090/S0002-9939-07-09170-8)
and the Open Math Agents contributions [#37098](https://github.com/lefttosolve2/open-math-agents/pull/37098)
and [#167249](https://github.com/lefttosolve2/open-math-agents/pull/167249).
The Lean proof here develops the two cases and ultrafilter strategy
recorded in those contributions. It incorporates exceptional pairs
into a maximal family of colors and uses one selection theorem in
both the pair and triple arguments.

## Interleaving

Let $F$ be an ultrafilter supported by a countable set $C$ of reals and
approaching a real $z$ from the left. Maintain finite sets of chosen points
of a first row from $C$ and a second row from an uncountable set $T$.
Also retain uncountably many candidates for the next second-row point.
The invariant demands all currently required relations and requires the
remaining one-point tests on a set in $F$.

For each candidate, a set in $F$ of first-row points can be appended,
since only finitely many tests are active. Countability of the support
lets us choose one first-row point preserving uncountably many candidates.
To append a second-row point, require that in every uncountable subset
some point has uncountably many larger neighbors meeting the pair tests.
The Lean predicate `Interleave` specifies these two hypotheses.

## Pairs

First consider pairs of points of an uncountable set, colored with
finitely many colors, allowing also countably many exceptional larger
partners for each point. We seek two increasing separated rows with
all pairs in a single genuine color. Assign exceptions their own color.
Restrict to an uncountable set maximizing the collection of colors
with only countably many larger neighbors per point. Every remaining
color is rich, in the sense of the previous paragraph.

Suppose the desired rows do not exist. If a filter $F$ as above has
iterated pair color $c$ and $c$ is rich, then only countably many
$y>z$ can have color $c$ to $F$-many points. Otherwise interleaving
with those $y$ would give the rows.

Now allow a set $J$ of colors to be excluded as follows. For every
countable set of tests $D$, require uncountably many points $z$ admitting
a countably supported ultrafilter, converging to $z$ from the left or
principal at $z$, that agrees with $z$ on colors to $D$ and whose color
toward each $y>z$ lies outside $J$, except for countably many $y$.
The maximized initially sparse colors are excludable using principal
filters. Choose a maximal such family containing them.

A countable approximation produces a strictly left-approaching filter
that avoids $J$ even toward $z$ itself. Here is the key sampling step.
For each finite color profile on the tests and each rational lower
bound, take countably many eligible points matching the profile above
the bound, coinitial in the set of choices. Add these points, their
filter supports and their exceptional sets to the tests. Iterate
countably many times and take the union $B$. Choose a point $z$ eligible
for all tests in $B$ and outside $B$. Every finite test profile of $z$
on $B$ was therefore sampled arbitrarily close below $z$. Taking an
ultrafilter limit of these sampled filters over finite test sets gives
the required filter. All supports are in $B$, and the filter agrees
with $z$ over $B$. Thus its iterated pair color is its color toward
$z$, outside $J$.

That color is rich. The interleaving consequence above makes it
excludable as well. To make the choice of new color uniform, if each
possible new color failed, unite its countable failing test set and
the countably many exceptional eligible points over all possible colors
before sampling. This gives a contradiction to maximality.

## Triples

Assume no blue four-set or red pair of rows exists. For any countably
supported filter tending from the left, any separated uncountable set
must have only countably many points seeing red on the iterated
two-point filter. Otherwise interleaving applies. Indeed, if the pair
tests required to extend the second row were to fail, finitely many
fixed tests and the filter test would cover the pairs of an uncountable
subset by blue links, apart from countably many larger partners per
point. The pair theorem gives two rows with a common blue link.
Any triple in them has a point witnessing all three blue links at
once, so the triple must be red by the ban on blue four-sets.

We can therefore choose growing finite blocks in each of two separated
intervals so that every pair within a block sees every later point in
either interval in blue. At each step use the two-point filter property
and preserve uncountably many future points by countability of the
support.

Take an ultrafilter on block entries containing complements of all sets
with uniformly bounded numbers of entries per block. For each of the
eight patterns assigning three successive entries to the two rows, the
iterated limit must be red. Indeed if blue, choose two eligible first
entries from the same block, then a common second and third entry in
later blocks. The two triples with the doubled first pair are blue by
construction and the other two are blue by choice, a contradiction.
One diagonal selection now realizes every pattern. Alternate selected
entries between rows so that all triples come from distinct stages.
