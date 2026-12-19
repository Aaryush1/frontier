# A261876, part 3. An infinite family of counterexamples

With coefficients $(42,98,14)$, none of the 37,516 ordered nonnegative four-square decompositions of 56,271 makes $xy(42x^2+98y^2+14z^2)$ a square. The obstruction persists at $4^k\cdot56271$ for every natural number $k$.

## How Lean checks the finite part

Every coordinate is in $[0,237]$. The natural numbers `fwd` and `rev` store sets of bit positions. The kernel first verifies that for every allowable $z$, position $z^2$ is set in `fwd` and position $56271-z^2$ is set in `rev`. For fixed $x,y$, intersecting `fwd` with `rev` shifted right by $x^2+y^2$ therefore includes every allowable $z^2$.

The expression $u\mathbin{\&}(u-1)$ removes the lowest set bit of $u$. Lean proves that if bit $i$ is removed, the decrease is exactly $2^i$. The residues $2^{z^2}\bmod 563$ are distinct for $0\le z<238$. A table of 16-bit fields decodes the dropped position, and the kernel checks each required entry. The loop accepts only if the bitset becomes empty and all visited positions were rejected by a quadratic residue test. The kernel also verifies that the nine residue tests never reject a square.

## Extending the counterexample

If four squares sum to a multiple of four, all four coordinates have the same parity. When the coefficients sum to 2 modulo 4, all odd coordinates would make the weighted product equal to 2 modulo 4, which is impossible. Halving four even coordinates divides the product by 16 and preserves squareness. Thus every instance at $4n$ would give an instance at $n$, proving the claimed infinite family.

## Additional computational checks

An independent C++ search for $n\equiv7\pmod 8$ through $10^8$ gave the following failures for the seven triples in part 3. The search for the related part 1 gave none in this range. For each individual failure a second program exhausts all ordered decompositions with no modular filters.

| Coefficients | $n$ | Ordered decompositions | Valid |
| --- | ---: | ---: | ---: |
| 42, 98, 14 | 56,271 | 37,516 | 0 |
| 42, 98, 14 | 80,519 | 40,848 | 0 |
| 42, 98, 14 | 867,711 | 656,320 | 0 |
| 18, 38, 18 | 822,335 | 496,920 | 0 |
| 18, 38, 18 | 3,249,407 | 1,856,808 | 0 |

Only the first row and its extension by powers of four are asserted by this Lean proof. The other rows are computational evidence.

## Prior work

We rediscovered these witnesses independently. [Formal Conjectures PR 8070](https://github.com/google-deepmind/formal-conjectures/pull/8070) credits samuelburbulla for the formal counterexample at 56,271. Zhi-Wei Sun had already removed the triple $(42,98,14)$ from a later version of [his paper](https://arxiv.org/abs/1604.06723). The triple remains in Frontier's pinned statement. [DomTheDeveloper](https://github.com/google-deepmind/formal-conjectures/pull/8070#issuecomment-7213110107) reported the counterexample at 822,335. No priority claim is made for the additional rows.
