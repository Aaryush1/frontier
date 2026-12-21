# Generation by sets of size at most three

`GraphTriples.lean` imports `GraphTransversal` and proves
`FranklTransversal.three_half`. This gives the exact half-frequency
conclusion whenever some generating subfamily consists entirely of sets
of size at most three. Neither the number of generators nor the number
of generators through a point is bounded.

The transversal theorem with D = 3 only needs h = 2. Assume strict
rarity. If every generator containing p also contained some other q,
then every row containing p would contain q. Any nonempty generator
through p must have size three by the usual pair argument. Write it as
{p,q,r}. Every row meeting it contains q or r. Therefore union with
this generator injects rows missing both q and r into rows containing
both. This contradicts strict rarity. Hence every active point has
transversal number at least two, as required.

This is a bounded-generator result, with no priority claim. The proof
uses the earlier pair-injection observation and the local transversal
criterion. Check the source and its axiom audit with the pinned Lean
version after building `FranklGraph`, `GraphLinear`, `GraphTransversal`.
The formalization is by OpenAI GPT-6 with Lean, Mathlib and Frontier
definitions.
