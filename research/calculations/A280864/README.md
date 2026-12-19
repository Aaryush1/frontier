# A280864 partial Lean result

Compile `Even.lean` in the Frontier Lean environment using `lake env lean`. The Lean declarations include the following results.

* `exists_rule` constructs a total sequence by strong recursion. A prime exceeding all earlier terms and forbidden primes, times the product of the required primes, gives a fresh eligible candidate.
* `eventually_gt`, `occurs_before`, and `occurs_of_eligible` use injectivity and the greedy minimum. A candidate eligible at arbitrarily late stages must occur.
* `unbounded_primes` and `new_prime` give arbitrarily large primes making arbitrarily late first appearances. If prime factors were bounded, a single prime outside the bound times the required product would supply a uniform upper bound on greedy choices.
* `required_after_new` shows that the only prime starting a run at a prime q's first appearance is q. The product of q and the required factors is an eligible unused divisor, so it equals the chosen term.
* `after_new` proves that the next term is q itself if q is still unused, and otherwise 2q. Either way, `eligible_after_new` makes every smaller positive even number eligible two steps after q's first appearance. This gives `all_even` with no extra hypotheses on the sequence.
* The same lemma shows that omitting a positive k forces all sufficiently late new primes q > k to appear as q itself. Use `eventually_gt` and `occurs_before` with the right disjunct of its last argument.

The full Frontier conjecture still needs occurrence of all odd numbers. The partial statements have been tested as local Lean lemmas and are not a Frontier submission. See [Coffee.md](Coffee.md) for further informal reductions.

The [growth argument](Growth.md) and [relaxed model](relaxed/Obstruction.md) are informal. The simulation in `relaxed` illustrates a variation on the greedy rule.
