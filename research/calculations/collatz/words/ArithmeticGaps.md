# Rigidity of Collatz parity words with arithmetic gaps

This supplement concerns the ordinary and shortcut Collatz clocks on the natural numbers. In `AffineGap.Trace`, a true bit means an even state. It places constraints on hypothetical nonperiodic orbits. Neither convergence nor the exclusion of other cycles follows.

## What Lean proves

Take two unknown fixed parity words S and W of positive lengths s and p. Starting at any time t₀, ask whether the successive blocks can be S, SW, SWW, SWWW, and so on. This includes any arithmetic progression of copy counts with positive increment, by absorbing initial copies into S and grouping each increment into W.

* `Law.schedule_iff` says this is possible exactly when the **state at t₀** returns after gcd(s,p) steps. The period may divide the gcd. All separator starts carry that same state by `Law.periods`.
* `Law.finite_schedule` uses only the blocks indexed 0 through L, inclusive. Assume the starting state is at most 2^B and 10r + 1 ≤ L for a positive integer r. Unless that gcd return already holds, the following inequality is necessary.

      p r² ≤ 4(B + 2s + 2p + 3) + 4(24s + 16p + 12) r.

  If pr ≥ 8(24s + 16p + 12), then `Law.square_bound` gives p r² ≤ 8(B + 2s + 2p + 3). For fixed lengths this bounds the number of blocks by a constant times the square root of the bit length plus one. The bound concerns blocks, whose individual lengths vary. `Law.prefix_iff` turns an observation past this bound into an infinite schedule. Instantiate the laws with `shortcut_law` or `ordinary_law`.
* `sharp_examples` proves that the square-root dependence is optimal in order. For every L there is a positive x below 2^((L+2)(L+3)) whose shortcut trace has one odd marker followed by i even bits in each block i = 0,…,L. Its ordinary trace has one odd marker followed by i+1 even bits. Both orbits are injective up through the corresponding endpoints. Conversely `odd_rows_bound` requires r² ≤ 4(B+7) + 208r for the shortcut marker pattern through index 10r+1 and any x ≤ 2^B. This lower bound does not assume injectivity.
* For a substitution φ with φ(c) = cU, φ(U) = UW and φ(W) = W on nonempty words U and W, `quadratic_iff` characterizes generation by **any** letter-to-bit coding. It suffices to check agreement with the coded second iterate and that the state after one step returns after gcd(|U|, |W|) steps. `quadratic_read_iff` instead tests a single sufficiently long coded iterate. Coprime lengths exclude every positive initial value on either clock. The argument uses these substitution identities and leaves other polynomial-growth morphisms open.

## Proof outline

For a segment obeying 2^a z' = 3^b z + c, the expression (3^b − 2^a)z + c changes by the ratio 3^b / 2^a. A repeated tile has matching endpoint parity, giving 0 < a and b ≤ a on both clocks. In these coordinates the separator introduces a constant translation. The resulting signed integers obey

    V Q^i (d_i − A) = U P^i d_{i+1},

where P = 2^a, Q = 3^b and R = 3^a bounds both. The case A = d₀ = 0 forces immediate periodicity. Otherwise two integer difference tables F and B give the identity

    V^n Q^(n(m+n+1)) F_n(m) = U^n P^(n(m+n)) B_n(m+n+1).

Adjacent B entries cannot both vanish. At one of two offsets coprimality therefore forces P^(n(m+n)) ≤ |V|^n |F_n(m)|. Writing T(j) = j(j−1)/2, the upper bound retains the growth factor (R/P)^T(m+n+1) as well as R^T(n) from the differences. With n = 4r and m = 2r or 2r+1 this gives

    (P^42)^(r²) ≤ (|d₀| + |A| + 1) · (|V|^4 · 2^4 · (|V|+1)^8 · R^8)^r · (R^26)^(r²).

The strict margin 2·3^52 ≤ 2^84 yields the bit bound by squaring. This argument treats expanding and contracting maps uniformly and uses no infinite series. For general coprime P ≠ Q, `Data.threshold` gives P^21 ≤ R^13 for an infinite nontrivial recurrence with R ≥ max(P,Q).

For the matching examples, the shortcut parity map is a bijection from any interval of 2^w consecutive inputs onto all w-bit words. The construction takes such an interval above 3^m, where m includes the extra ordinary halvings. A return within m steps would force the initial value to be at most 3^m.

## Verification

See [the replay procedure](README.md#verification). This part contains 12 modules and 26 axiom reports. The Lean checks cover partial results. Neither the existence of an unbounded trajectory nor the existence of a second positive cycle is resolved here.
