# Linear generation by members of size at most six

`GraphSix.lean` imports `GraphQuintic` and proves
`FranklSix.linear_six_half`. The exact half-frequency conclusion holds
when the family has a generating subfamily of sets of size at most six,
any two of which intersect in at most one point. Multiplicities of
points and the size of the ambient family are unbounded.

The proof uses the point and fibre counts from `GraphQuintic.md`, with
a second scale depending on the generator size. A separate estimate
on small fibres handles the case of no roots.

## Counting over a point

Take a point p shared by r ≥ 2 generators. For a generator x containing
p put d = |x| and let w be 6 for d ≤ 4 and 4 otherwise. D, L and N
are the counts of unavailable absent rows, locked present rows and
toggle pairs at p. Let B be the total toggle bonus for x, H the number
of marked locks for x. In a putative counterexample, D > L.

Use the following integer score per incidence.

    w(D − L) + νD − αN + βB − μH

| r | ν | α | β | μ |
| --- | --- | --- | --- | --- |
| 2 | 2 | 14 | 14 | 4 |
| 3 | 2 | 12 | 18 | 6 |
| 4 | 6 | 8 | 16 | 24 |
| 5 | 10 | 4 | 10 | 50 |
| 6 | 10 | 4 | 12 | 60 |
| 7 | 10 | 2 | 7 | 70 |
| ≥ 8 | 12 | 0 | 0 | 96 |

Summed over all generators through p, B is at least 2N and H is at
most L. Since 2β = rα and μ ≤ rν, the total score at p is strictly
positive. As in the size-five proof, the multiplicity-two theorem
handles the case with no shared points.

## Counting over a fibre

Fix a generator x and output t containing x. Sum the same scores over
the rows s with s ∪ x = t, ignoring points of multiplicity one. Write
a for the number of roots and b for the number of optional points of
x at t. There are M rows besides t in the fibre. Each such row omits
every root. At each optional point any row in this fibre can switch
the point on individually by taking a union. Thus M ≤ 2^b, and the
strict rarity hypothesis implies 3 ≤ a+b ≤ 6 for nonempty x.

When a is positive, each shared root contributes at most
`topBill d a M`, and an optional point contributes at most
`−refund d b M`. The source gives explicit integer expressions and
checks them from the fibre counts. In particular, the optional point
has D = B = 0, L ≥ 1, L+2N = M+1 and N ≥ M − 2^(b−1). It receives
a mark exactly when N > 0. Since the bill is nonnegative, the same
bound applies to private roots, which score zero. The arithmetic in
`fibre_budget` shows that the b refunds cover the a bills.

When a = 0, every point is optional. For M ≥ 6 each point contributes
at most zero. For M ≤ 5 write Vₚ = 1 if t with p deleted is present
and 0 otherwise. For each p, three times its score is at most

    w(4Nₚ + 8Vₚ − 3(M+1)).

Every row besides t omits either one or two points. Indeed, a row
omitting three would generate a subcube of size eight by switching
those points on. Thus ∑Nₚ + ∑Vₚ ≤ 2M, since each single deletion is
a distinct row omitting just one point. Also ∑Vₚ ≤ min(d,M). These
give 4∑Nₚ + 8∑Vₚ ≤ 8M + 4 min(d,M) ≤ 3d(M+1) for d ≥ 3 and M ≤ 5.

Nonpositivity on every fibre contradicts the positive total at each
shared point.

## Reproduction and attribution

Build `FranklGraph`, `GraphLinear`, `GraphTransversal`, `GraphQuartic`,
`GraphQuintic` and `GraphSix` in order in the pinned Lean environment.
Include the olean directory on `LEAN_PATH`. The final command audits
the axioms. The argument and formalization are by OpenAI GPT-6 using
Lean, Mathlib and Frontier definitions. Python, NumPy and SciPy helped
identify coefficients. Lean checks all inequalities directly with
integer arithmetic. No priority claim is made.
