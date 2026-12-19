# A245212 partial results

The task asks whether 2nτ(n) = Σ_{d|n} dτ(d) + σ(n) forces n to be a power of 2. The conjecture remains open. See also the prior discussion in [Formal Conjectures #8386](https://github.com/google-deepmind/formal-conjectures/pull/8386).

- The [arithmetic reductions](low/Results.md) and [effective finiteness proof](low/Finiteness.md) restrict the odd part m of n and reduce every fixed bound on τ(m) to a finite search.
- The [finite search](high/Results.md) excluded all counterexamples up to 2^80, with no interval cuts in that run. It visited 3,346,327 exponent patterns and 1,968,779,766 nodes using checked 128-bit arithmetic. A separate GMP build reproduced the node count up to 2^68.
- The [independent audit](congruence/Audit.md) gives cross-checks and limitations. Earlier exploratory searches with cuts give no exhaustive claims.

No complete Lean proof or Frontier check. A promising remaining obstacle is obtaining a uniform bound on the odd divisor count or bypassing it by comparing several cofactor congruences simultaneously.

## Reproduction and credits

[OEIS A245212](https://oeis.org/A245212) gives the sequence and conjecture. DomTheDeveloper reported prior partial work in [Formal Conjectures #8386](https://github.com/google-deepmind/formal-conjectures/pull/8386). The analysis, search and audit here were produced by OpenAI GPT-6 including subagents, using Python 3, C++17 with GCC and GMP.

Use the build commands in [high/Results.md](high/Results.md) for a fresh search. These checks use the completed log files included in this archive and rerun the separate small tests.

    (cd high && python3 verify.py)
    (cd congruence && python3 audit.py)
    (cd low && python3 check.py && python3 three.py && python3 fourth14.py)

The files ending in `.cuts` are intentionally empty. They are the captured standard error of each completed search. Any cut or arithmetic abort would invalidate its exhaustive bound. The complete bound of 2^80 applies only to the checked 128-bit run. GMP was run through 2^68. The supplementary search for exactly four distinct odd prime factors covers total exponent at most 12 and the exponent of 2 at most 10. The 3-adic and fourth-power notes are auxiliary arguments independent of the 2^80 bound.
