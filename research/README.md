# Frontier research archive

Local results for [terramind-org/frontier](https://github.com/terramind-org/frontier) at `d804db3611549231fc27028f56ed708970a92204`. This branch keeps research separate from upstream submissions. Each row links to the work, its metadata and the local check. Only the verdict recorded on upstream main counts for the leaderboard. No priority claims are implied.

| Formal problem | Attempt | Local result | Scope |
|---|---|---|---|
| [green44.green-44](attempts/green44.green-44/20261219-aaryush1-723cff/solution.lean) | [723cff](attempts/green44.green-44/20261219-aaryush1-723cff/) | [Disproof checked](checks/723cff.json) | Take N = 198000 and the first 1000 primes in [40000,56384). Removing the largest floor(p/2) residues for each p leaves all of [1,19900], more than N/10. This certifies the finite counterexample for the stated quantifiers. See also Price’s related result for Erdős 1202. |
| [oeisa331631.conjecture](attempts/oeisa331631.conjecture/20261219-aaryush1-6cff96/solution.lean) | [6cff96](attempts/oeisa331631.conjecture/20261219-aaryush1-6cff96/) | [Proof checked](checks/6cff96.json) | Construct the required sequence using Euler’s theorem for decimal suffixes and least missing seeds. Consecutive blocks are finite, disjoint and cover every positive integer. |
| [oeisa46969.conjecture1](attempts/oeisa46969.conjecture1/20261219-aaryush1-e5f461/solution.lean) | [e5f461](attempts/oeisa46969.conjecture1/20261219-aaryush1-e5f461/) | [Proof checked](checks/e5f461.json) | Prove the stronger identity a(p) = 12(2p − 1) for primes p greater than 3 with 2p − 1 prime, using von Staudt–Clausen and a power-sum congruence. |
| [oeisa92243.conjecture1](attempts/oeisa92243.conjecture1/20261218-aaryush1-c05d70/solution.lean) | [c05d70](attempts/oeisa92243.conjecture1/20261218-aaryush1-c05d70/) | [Proof checked](checks/c05d70.json) | This proof attempt establishes a(261150) = 1 via a bitwise sieve and a count of adjacent gap comparisons. It addresses only the existence claim. |
| [refactorablenumber.zelinsky-refactorable-progression-conjecture](attempts/refactorablenumber.zelinsky-refactorable-progression-conjecture/20261219-aaryush1-717abf/solution.lean) | [717abf](attempts/refactorablenumber.zelinsky-refactorable-progression-conjecture/20261219-aaryush1-717abf/) | [Proof checked](checks/717abf.json) | Given a refactorable n₀, choose a prime p larger than n₀ and congruent to 1 modulo m. Then n₀ times p^(p−1) is larger, has the same residue, and is refactorable because the divisor count gains exactly the factor p. |
| [rudinsconjecture.rudins-conjecture-unique](attempts/rudinsconjecture.rudins-conjecture-unique/20261219-aaryush1-2c48e6/solution.lean) | [2c48e6](attempts/rudinsconjecture.rudins-conjecture-unique/20261219-aaryush1-2c48e6/) | [Disproof checked](checks/2c48e6.json) | At N = 7, the progression 8n + 1 contains four squares. Every admissible progression with step 24 has at most four by reduction of its roots modulo 12. A maximizer of step other than 24 must therefore exist. This only refutes the stated uniqueness variant. |
| [witness.covering-design-13-7-4](attempts/witness.covering-design-13-7-4/20261219-aaryush1-adac15/witness.json) | [adac15](attempts/witness.covering-design-13-7-4/20261219-aaryush1-adac15/) | [Verified tie](checks/adac15.json) | A valid 30-block tie obtained from tabu search seeded in part by the La Jolla fixture (D. M. Gordon, DOI 10.5281/zenodo.19735294, CC BY 4.0), with 232 pairs of blocks intersecting in four points versus 228 in the fixture. |
| [erdos931.erdos-931.variants.exists-prime](attempts/erdos931.erdos-931.variants.exists-prime/20261218-aaryush1-86407b/writeup.md) | [86407b](attempts/erdos931.erdos-931.variants.exists-prime/20261218-aaryush1-86407b/) | [Unchecked writeup](checks/86407b.json) | A counterexample to the exists-prime variant requires two disjoint smooth triples in a single prime gap. A finite sieve finds no eligible triple for n₁ ≤ 100,000,000. The unrestricted statement remains open. |
| [oeisa103662.conjecture.variants.a-40](attempts/oeisa103662.conjecture.variants.a-40/20261219-aaryush1-2f8f54/writeup.md) | [2f8f54](attempts/oeisa103662.conjecture.variants.a-40/20261219-aaryush1-2f8f54/) | [Unchecked writeup](checks/2f8f54.json) | Partial result. Lean locally checks a necessary congruence. A separate argument bounds candidate bases up to X by O(X^log10(9)) and shows arbitrary zeroless suffix lengths occur. A finite search finds none with the entire power zeroless through base 100 million. Existence remains open. |
| [oeisa260194.conjecture](attempts/oeisa260194.conjecture/20261219-aaryush1-41e211/writeup.md) | [41e211](attempts/oeisa260194.conjecture/20261219-aaryush1-41e211/) | [Unchecked writeup](checks/41e211.json) | If the jumps are bounded, the consecutive jumps 73, 1, 2 occur infinitely often. This partial result uses a finite computation and does not establish universality. |
| [oeisa260194.conjecture](attempts/oeisa260194.conjecture/20261218-aaryush1-95e417/writeup.md) | [95e417](attempts/oeisa260194.conjecture/20261218-aaryush1-95e417/) | [Unchecked writeup](checks/95e417.json) | Partial results on A260194. Any eventual period holds from jump 26, and under boundedness the shortest period sum equals the LCM of all positive jumps. Combining these arguments with finite computations gives a jump of at least 73. Universality remains open. |
| [witness.covering-design-13-7-4](attempts/witness.covering-design-13-7-4/20261218-aaryush1-b03827/writeup.md) | [b03827](attempts/witness.covering-design-13-7-4/20261218-aaryush1-b03827/) | [Unchecked writeup](checks/b03827.json) | A finite search excludes coverings of size at most 29 sharing at least 26 blocks with any relabeling of the cited 30-block fixture. This is a local exclusion and does not improve the record. |

## Reproduce a check

Use a fresh checkout of this branch. Follow the setup in [AGENTS.md](../AGENTS.md), including Lean, Mathlib and the pinned formal-conjectures dependency for proofs. From the repository root, replace the path below with the desired archived directory. Use an empty destination to avoid overwriting local work.

```sh
d=attempts/oeisa92243.conjecture1/20261218-aaryush1-c05d70
test ! -e "$d" && mkdir -p "$(dirname "$d")" && cp -R "research/$d" "$d" && bun frontier check "$d" --json
```

Proof checks target the precise Lean statement. A disproof establishes its negation. A writeup receives no correctness verdict, even when a supporting lemma compiles separately. A valid witness matching a record leaves the record unchanged. Some archived metadata deliberately leaves the submission declarations pending. Keep each submission on its own branch.

## Prior results and scope

The [newer Formal Conjectures snapshot](https://github.com/google-deepmind/formal-conjectures/tree/ea085ee0475d03a3d69f2dd007a0fb1fcb1ce60a) differs from the snapshot in this checkout. We distinguish the status of a problem there from the local Frontier verdict.

* **A092243** has the same positive score at 261150 in N. J. A. Sloane’s OEIS table and in [an earlier Lean report](https://github.com/google-deepmind/formal-conjectures/issues/8403). The archived proof is an independent verification of this finite claim.
* **A331631** has a [prior mathematical proof](https://github.com/google-deepmind/formal-conjectures/issues/7826) by Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer. The independently developed Lean proof uses the same suffix argument.
* **Rudin uniqueness** fails at length seven using step eight in our disproof. [Terry-cyx reported a different example](https://github.com/google-deepmind/formal-conjectures/issues/4568) at length six using step 120. Neither observation refutes the original asymptotic conjecture.
* **Zelinsky’s progression conjecture** was independently proved here using Mathlib’s theorem on primes congruent to one. The newer [upstream file](https://github.com/google-deepmind/formal-conjectures/blob/ea085ee0475d03a3d69f2dd007a0fb1fcb1ce60a/FormalConjectures/Wikipedia/RefactorableNumber.lean#L80) also proves it with the same multiplier.
* **A260194** has a prior [disproof by Colton Hines and collaborators](https://github.com/google-deepmind/formal-conjectures/issues/8469) via a modular invariant excluding 14. The earlier notes here describe conditional results and predate our check of the newer catalog.
* **A046969** has the same exact denominator formula in a [manuscript by Howe, Huffman, Kohlmeyer and Kruer](https://github.com/google-deepmind/formal-conjectures/issues/7825). Our Lean development was independent.
* **Green 44** is the finite statement for every N. See [the prior report about Price’s construction](https://github.com/google-deepmind/formal-conjectures/issues/6702) for mathematical context.

## Supporting calculations

* [A260194](calculations/jumps/) includes the finite replay and independent check.
* [A103662](calculations/zeroless/) includes the C++/GMP search, digit bounds and suffix tests.
* [Erdős 931](calculations/erdos931/) includes the finite prime-gap computation.
* [Covering designs](calculations/covering/) includes the neighborhood searches, symmetry tests and the 29-block near miss. The seed is from D. M. Gordon, [La Jolla Covering Repository](https://doi.org/10.5281/zenodo.19735294), CC BY 4.0. The derived design has a different pair intersection distribution.

AI-assisted work by OpenAI GPT-6 including subagents, with per-attempt models and tools in the metadata. See also the upstream [data licence](../LICENSE-DATA) and [attributions](../NOTICE).
