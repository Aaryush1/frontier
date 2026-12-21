# Mixed fragments and straight-line programs

This chapter uses the [parsing estimates](Parsing.md) proved in the preceding step.

For each A,K there is a threshold beyond which an N-step parity word
with N distinct input states and start x ≤ 2^J, J² ≤ N, has both
properties below. This holds for the ordinary and shortcut clocks.

* Any segmentation into fragments, each either a copy of an earlier
  occurrence (overlap allowed) or a word with at most Kw distinct
  length-w factors for each positive w, has more than A log₂ N internal
  cuts, with the logarithm rounded down. The low-complexity language can
  be different for each fragment.
* Any straight-line program for the same word needs more than A log₂ N
  rules. Rules can supply arbitrary low-complexity leaves with the above
  bound, concatenate two shorter outputs, or extend a shorter output by
  copying from an earlier position with overlap. The last operation can
  encode an arbitrary power of a word and a partial final repetition.

In `FreshIntervals`, count just starts of first-occurring factors. Cutting
an interval can create fewer than w crossing starts. An induction leaves
slack for the first n positions in a length-8n observation. In
`MixedFragments`, a copied fragment can contain no first occurrence,
while the other case is bounded by its own word count. In
`PowerPrograms`, place a single marker at each rule's split in its first
occurrence. Any uncut interval can be located by descending the program
to a leaf, a copy or the repeated tail of a periodic extension. An unused
rule may add a harmless extraneous marker.

## Verification

See [the replay procedure](README.md#verification). This part contains 4 modules and 5 axiom reports. The Lean checks cover partial results. Neither the existence of an unbounded trajectory nor the existence of a second positive cycle is resolved here.
