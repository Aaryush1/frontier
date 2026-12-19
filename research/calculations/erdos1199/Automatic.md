# A positive answer to Owings’ question for binary automatic colorings

This is a partial result for Erdős 1199. It is an informal proof. No Lean
verification or Frontier verdict is claimed. This argument was developed
without consulting external proof text. No priority claim is intended.

## Statement and the state relation

Suppose that $c:\mathbb N\to\{0,1\}$ has no infinite set A with
$c$ constant on $A+A$. Put $g(n)=c(2n)$. We prove that g cannot be
computed by a finite-state machine reading the binary digits of n from
most to least significant. In particular no binary automatic c is a
counterexample.

Suppose otherwise. Write $q(n)$ for the state after reading n, in the
minimal machine for g with arbitrary leading zeros allowed. Equivalently,
a state records for each finite binary word w the bit
$$
 g(2^{|w|} n+\operatorname{val}(w)).
$$
The empty continuation is included. Let Z and Y append bits 0 and 1,
respectively, writing state actions on the right. Thus $q(0)Z=q(0)$.
The complement of a state means the pointwise complement of its whole
continuation function. It commutes with appending every word and cannot
fix a state.

Let $n_j$ be a strictly increasing sequence and k a fixed nonnegative
integer. By thinning and infinite Ramsey we may suppose $q(2n_j+k)$
has constant value s and $q(n_i+n_j+k)$, for $i<j$, has constant
value t. Then
$$
                         t=\overline{s}.                       \tag{1}
$$
Indeed, if the two states agree on a continuation w with value r, take
$a_i=2^{|w|}(2n_i+k)+r$. The colors of $2a_i$ and of $a_i+a_j$
are exactly the corresponding continuation values of s and t. This
contradicts the choice of c.

Let Q consist of the states attained at infinitely many positive
integers. This set is closed under both transitions. It is closed under
complement too. For each state in Q choose infinitely many occurrences
of the same parity and write their indices as $2n_j+k$, where k is
that parity. Apply (1). With i fixed, the resulting pair indices are
infinitely many. Hence the complement is in Q. There is an N such that
every $n\ge N$ has $q(n)\in Q$.

## A source component must be closed

In the directed graph of transitions on Q choose a source strongly
connected component C, so no edge enters C from another component.
Its complementary component $\overline C$ is also a source. Every
vertex in Q has a predecessor in Q, by taking infinitely many occurrences
and deleting the last bit. It follows that C contains a cycle even when
it has only one vertex, and every vertex of C admits an infinite
continuation within C.

Fix $m\ge N$ with $q(m)\in C$. Call a binary continuation good if
its whole path starting at $q(m)$ stays in C. A bad finite word u
cannot be lexicographically above a good infinite continuation, comparing
their first $|u|$ bits. For suppose otherwise. Choose the greatest
good infinite branch $\beta$ whose first $|u|$ bits are strictly
below u. Such a branch exists by successively choosing the greatest bit
admitting an extension. For each j let $n_j$ be m followed by the
first j bits of $\beta$. Thin to an infinite set of j with a common
next bit k and apply (1). Then $q(2n_j+k)\in C$, so
$q(n_j+n_i+k)\in\overline C$.

Fix i and take j sufficiently large. Adding the fixed positive integer
$n_i+k$ to $n_j$ leaves prefix m unchanged and makes the first
$|u|$ suffix bits at most u. This follows because
$n_i+k<2^{j-|u|}$. The new j-bit suffix is strictly greater than
the first j bits of $\beta$. It cannot be good, since any finite
good suffix extends to a good infinite branch, and its first $|u|$
bits cannot equal the bad word u. It therefore exits C. A path from
C that exits C cannot end in any source component, contradicting
membership in $\overline C$.

Consequently if a good infinite branch ever contains a zero, replace
that zero by a one. Every continuation after this modified prefix stays
in C by the preceding paragraph. Strong connectivity then makes C
closed under both digits. If C is not closed, the only good infinite
continuation from any of its states is the all-ones branch. Indeed all
its vertices occur for arbitrarily large m. In this case there is no
zero edge inside C, since such an edge could be extended indefinitely.
The same holds for $\overline C$.

Use $n_j=(m+1)2^j-1$ and $k=1$ in (1). The diagonal index
$2n_j+1$ has prefix m followed by ones. Thus for fixed i and
arbitrarily large j we have
$$
             q((m+1)2^j+n_i)\in\overline C .
$$
This is a path from $q(m+1)\in Q$ with a long initial string of zeros.
Since its endpoint is in a source component, the entire path must be in
that component. This contradicts the absence of zero edges inside
$\overline C$. Hence C is closed.

## The final component has period one

Take $n_j=m2^j$, $k=0$. For fixed i and large j both the diagonal
and pair indices have prefix m, so (1) and closedness show
$C=\overline C$. For any $t\ge N$ with $q(t)\in C$, take
$n_j=(t+1)2^j-1$ and $k=1$. The diagonal index has prefix t.
For fixed i and large j the pair index has prefix $t+1$. Its state
is in C by (1), so $q(t+1)\in C$ since C is a source. Induction gives
$q(t)\in C$ for all sufficiently large t.

Let d be the gcd of lengths of positive closed walks in C. Each state
has a phase h modulo d, given by the length of any path to it from a
fixed vertex. The choice of path does not matter, by appending a
common return path. Each digit increases h by one. Complement adds a
fixed amount e to h, since it commutes with both digits and C is
strongly connected.

In (1) for $n_j=t2^j$ and $k=0$, the pair index, for fixed i and
large j, is t followed by j digits. The diagonal index is t followed
by $j+1$ digits. Thus $e=-1\pmod d$. For
$n_j=(t+1)2^j-1$ and $k=1$, the pair index is $t+1$ followed
by j digits and the diagonal is t followed by $j+1$ digits. Hence
$h(q(t+1))=h(q(t))$ for every sufficiently large t. But
$h(q(2t))=h(q(t))+1$, proving $d=1$.

## Aligned words give a contradiction

Choose a positive L with $E=Z^L$ idempotent on the finite set of
all states. For a word w of length a multiple of L, let $F_w=E T_w E$,
where $T_w$ is its digit action. These transformations are closed
under composition by inserting $0^L$ between two words. If w represents
a positive integer t, use $n_j=t2^{Lj}$ and $k=0$ in (1). For
fixed i and sufficiently large j the pair index reads as two copies of
w with a positive multiple of L zeros between and a positive multiple
of L zeros after them. The diagonal reads as one copy followed by a
positive multiple of L zeros and then one extra zero. Consequently
$$
               q(0)F_w^2=\overline{q(0)F_w Z}.                 \tag{2}
$$

Take a positive word w long enough to have $q(0)F_w\in C$, and by
taking a positive power of its transformation arrange that $F=F_w$
is idempotent. With $x=q(0)F\in C$, (2) gives
$x=\overline{x Z}$. Also $x E=x$.

There is a word v of length a multiple of L carrying x to
$\bar x$. Indeed the closed walks at x have gcd one, since inserting
a closed walk at any other vertex into an excursion to that vertex
shows their gcd divides every closed-walk length. Modulo L the closed
walk lengths at x form an additive subgroup and hence give every
residue. Prepend one to an arbitrary path to $\bar x$. By
commutation with complement, $H=F_v$ likewise sends x to
$\bar x$. Now $G=F H$ is another aligned positive transformation,
and
$$
    q(0)G=\bar x,\qquad q(0)G^2=\bar x F H=\overline{x F H}=x.
$$
But (2) gives $q(0)G^2=\overline{\bar x Z}=x Z=\bar x$, impossible.
