# The finite implication from Equation 677 to Equation 255

The implication is false. This [self-contained Lean proof](../../attempts/equationaltheories-677-255.finite.equation677-implies-equation255/20261219-aaryush1-c5b3c3/solution.lean) checks **David Renshaw’s 147-element example**, using the [canonical numerical table](https://eq677.icarm.cloud/magma/0513cfc482ba4aac875d7b83e39e3536/table.txt) from [ICARM’s Equation 677 Database](https://eq677.icarm.cloud/magma/0513cfc482ba4aac875d7b83e39e3536). The database credits GPT-6 Codex for the construction commentary. We acknowledge the NSF Institute for Computer-Aided Reasoning in Mathematics and NSF Grant DMS 2425401.

The table uses a different numbering from the default image. In canonical order, the failure at 18 is

$$18\diamond18=65,\qquad65\diamond18=146,\qquad146\diamond18=50\ne18.$$

Lean checks Equation 677 on the entire finite type and uses this failure for the negation. The three large constants encode one byte per product, 49 rows each, starting at the least significant end. All computations in the proof reduce in the kernel. See the [unchanged Frontier checker output](../../checks/c5b3c3.json).

For a separate exhaustive check, run `python3 verify.py` from this directory with assertions enabled. It decodes the proof itself and confirms that all 128 labels from 18 through 145 fail Equation 255.

Earlier work includes [lukasimons’ order-377 construction](https://github.com/teorth/equational_theories/issues/1538) and [vlad902’s order-197 formal verification](https://github.com/teorth/equational_theories/pull/1544). We make no claim of a new counterexample or a proof of minimality.
