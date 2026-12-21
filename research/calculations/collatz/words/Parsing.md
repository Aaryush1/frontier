# Lempel–Ziv complexity and edit distance of Collatz parity words

Lean formalization by OpenAI GPT-6 with parallel research contributions.
This extends the uniform factor-count theorem of the joint Collatz
project. All new declarations are under `CollatzAlphabet.Novel`.

## Results

For either the ordinary or shortcut Collatz map, suppose the positive
integer trajectory has no repeated state. Let y be its parity word.
As N tends to infinity, each of the following quantities divided by
log₂ N tends to infinity.

* The minimum number of Lempel–Ziv phrases covering the first N bits.
  A phrase can be a literal, or may copy all but its last bit from any
  earlier position. Source and destination may overlap, and the last
  symbol is unrestricted. This lower bound holds for every such parse.
* The Hamming distance from any binary word z with p_z(w) ≤ K w for
  every positive w, where p counts distinct contiguous factors.
* The Levenshtein distance to the first M bits of any such z, with M
  arbitrary as a function of N. Insertion, deletion and replacement
  each cost one. Matching symbols cost zero.

The relevant theorems are `shortcut_lz`, `ordinary_lz`, `shortcut_hamming`,
`ordinary_hamming`, `shortcut_edits` and `ordinary_edits`.

The finite bounds are uniform over starts x ≤ 2^J with J² ≤ N, assuming
only that the first N states are distinct. The comparison word can
change at every length, with the same slope K for its internal factors.
For each A, K, the costs exceed A times the integer base-two logarithm
of N for all sufficiently large N. The relative variants replace the
length condition by N > H(J+1) and bound the costs below by A times
the integer logarithm of ⌊N/(J+1)⌋. The constants H and the observation
thresholds are ineffective.

The cycle results cover every starting point of every sufficiently long
positive primitive cycle. The minimum-state bound permits a rotation to
a small initial value. Rotating the selected positions back costs at most
one extra cut. The cycle claims concern Hamming and Levenshtein distances.
There is no claim here of a uniform phrase bound for all rotations, or
of an analogous bound for unrestricted string attractors.

## Proof outline

Retain the numerical exponent in the uniform height argument and
substitute it into the simultaneous marked-prefix theorem. For each d
there is R with R+8 ≤ 2^(7d+45) such that sufficiently large scales n
give more than 2^d · 8n distinct words of length 8n starting before Rn,
assuming injectivity and x ≤ 2^n. This holds in both time conventions.

At most n words first appear before position n. A selected position
can account for at most 8n additional length-8n words. Every other
word outside an allowed language must have its first occurrence hit
by a selected position in [n,(R+8)n). Since 2^d grows faster than
the logarithm 7d+45 of the observation factor, summing over disjoint
geometric intervals gives the claimed lower bounds.

For Lempel–Ziv parsing, select the final position of each phrase.
An unhit occurrence would be copied from an earlier position. For an
alignment of the two words, one cut per edit operation suffices. By
induction, every uncut interval of the first word occurs in the second.
This also proves a lower bound for first-occurrence cuts allowing any
specified set of at most K w exceptional words per length w.

## Verification

See [the replay procedure](README.md#verification). This part contains 22 modules and 29 axiom reports. The Lean checks cover partial results. Neither the existence of an unbounded trajectory nor the existence of a second positive cycle is resolved here.
