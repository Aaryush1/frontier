# Complementary sumsets for regular cardinals

[Erdős 949](https://www.erdosproblems.com/949) asks whether every sum-free
set \(S\subseteq\mathbb R\) admits a set \(A\) of cardinality the continuum
such that \(A\) and \(A+A\) both avoid \(S\).

**Partial result.** For every infinite regular cardinal
\(\kappa\leq\mathfrak c\) and every such \(S\), one can find such an \(A\)
of cardinality at least \(\kappa\). Consequently the answer is yes when
the continuum is regular. If the continuum is singular, the theorem gives
admissible sets of arbitrarily large cardinality below the continuum.
Obtaining a single set of cardinality the continuum in that case remains
unresolved by this argument.

The Lean file `Erdos949Regular.lean` proves these two regular-cardinal
statements. The unrestricted Frontier question remains open in this
work. The argument was developed independently. A related earlier
[discussion of 949](https://github.com/the-omega-institute/trureturing/issues/9836)
also observes the five-term Schur obstruction and records midpoint
and reflection tests for large admissible sets.

## A sparse graph observation

Fix \(\kappa\) and suppose there is no such \(A\) of cardinality at least
\(\kappa\). Say a statement holds *generically* in \(y\) when its exceptions
number less than \(\kappa\). Finite conjunctions and injective substitutions
preserve generic statements. Call \(u\) a candidate if both \(u\) and
\(2u\) avoid \(S\).

Let \(v\) be an injection carrying a set \(Y\) into the candidates.
If for every fixed \(x\in Y\), generically in \(y\in Y\) we have
\(v(x)+v(y)\notin S\), then \(|Y|<\kappa\). Indeed, take a maximal
independent subset of \(Y\) for the graph with edges given by membership
of this sum in \(S\). Its image is admissible, so the subset has size
less than \(\kappa\). Its union with all its neighborhoods covers \(Y\).
Regularity ensures that this union has size less than \(\kappa\).
This is the only use of regularity.

We will often use the equivalent formulation that if \(v(Y)\) avoids
\(S\) and the same condition on edges holds, then generically
\(2v(y)\in S\) on \(Y\). Apply the observation to the subset where this
conclusion fails.

## A chain of forced diagonal sums

For each fixed \(d\), if \(y,y+2d\in S\) then generically \(y+d\in S\).
Otherwise the exceptional midpoints form an admissible set, since the sum
of two such midpoints is a sum of two members of \(S\).

If \(d\in S\) or \(-d\in S\), no two members of \(S\) differ by \(d\).
By taking midpoints once or twice, generically no \(y\in S\) has
\(y+2d\in S\) or \(y+4d\in S\).

For the same fixed \(d\) we claim that
\[
 y\in S \quad\Longrightarrow\quad 2y+2d\notin S
 \qquad\text{generically.}
\]
Start on the contrary set where both \(y,2y+2d\in S\).
The value \(v(y)=2y+d\) avoids \(S\) by separation at distance \(d\).
For fixed \(x\) in this set,
\[
 v(y)+v(x)=(2y+2d)+2x
\]
avoids \(S\) generically by separation at distance \(2x\). Therefore
\(4y+2d\in S\) generically.

Restrict to the subset where all three memberships hold. Both
\(w(y)=4y+d\) and \(w'(y)=4y+3d\) avoid \(S\). Their pair sums are
\[
 w(y)+w(x)=(4y+2d)+4x,\qquad
 w'(y)+w'(x)=(4y+2d)+2(2x+2d).
\]
For each fixed \(x\), both sums generically avoid \(S\) by the separation
results. Thus both \(8y+2d\) and \(8y+6d\) belong to \(S\) generically,
contradicting separation at distance \(4d\). This proves the claim.

## Two disjoint sum-free colors

For generic \(y\in S\), one has \(4y\in S\). Apply the sparse graph
observation to \(v(y)=2y\) using the preceding claim with fixed
\(d=x\in S\). Also, generically \(y/4\in S\) for \(y\in S\). Indeed,
if \(y/4\notin S\), it is a candidate since \(y/2\notin S\). For fixed
\(x\in S\), membership of \((x+y)/4\) in \(S\) would generically give
\(x+y\in S\), which is impossible for \(y\in S\).

Write
\[
 C=S\cup\{y:2y\in S\}.
\]
The two colors are disjoint and sum-free. Membership of \(y\) in \(C\)
generically implies membership of both \(2y\) and \(y/2\) in \(C\).
For fixed \(d\in S\), generically \(y,y+d\) cannot both belong to \(C\).
The two equal-color cases follow from separation at distances \(d\)
and \(2d\). The two mixed cases follow from the claim with \(d\)
and \(-d\). By doubling, this generic separation holds for every fixed
\(d\in C\).

## Extending arithmetic progressions

For each fixed \(d\), generically
\[
 y,y+d\in C \quad\Longrightarrow\quad y+d/2\in C.
\]
An exceptional midpoint is a candidate. For fixed \(x\) with
\(x,x+d\in C\), the sum of the two midpoints equals \(y+(x+d)\),
which generically avoids \(C\) by separation.

For each fixed \(d\), we likewise have generically
\[
 y,y+d\in C \quad\Longrightarrow\quad y+2d\in C.
\]
We may also require \(y/4\in C\). On the exceptional set,
\(v(y)=y+2d\) is a candidate. If for fixed exceptional \(x\),
\(v(y)+v(x)=y+x+4d\in S\), then two midpoint steps with \(y\) yield
\(y+d+x/4\in C\) generically. This contradicts separation from \(y+d\)
by \(x/4\in C\).

Iterating the extension, for fixed \(m\in\mathbb N\) and \(d\),
generically \(y,y+d\in C\) implies \(y+md\in C\). Hence if
\(md\in C\), generic separation also holds at distance \(d\).

## Division and Schur's obstruction

For fixed \(d,m\), suppose \(my,y+d\in C\). Then generically
\(y+d/2\in C\). Indeed, any exception gives a candidate \(v(y)=y+d/2\),
and \(v(y)+v(x)=(y+d)+x\) generically avoids \(C\) for each fixed
exception \(x\) since \(mx\in C\). One step of extension from
\(y+d,y+d/2\) now gives \(y\in C\) generically.

Removing the assumption on \(y+d\), we obtain generically
\(my\in C\Rightarrow y\in C\). For each fixed exceptional candidate
\(x\), the last paragraph with \(d=x\) shows that \(y+x\in S\) can occur
for fewer than \(\kappa\) exceptional \(y\).

If \(60y\in C\), then dividing by \(60,30,20,15,12\) generically puts
\(y,2y,3y,4y,5y\) all in \(C\). This is impossible. In any two-coloring
of the first five multiples with both classes sum-free, the first and
fourth share one color and the second has the other color. The sums
\(1+3=4\) and \(1+4=5\) force the third and fifth multiples into the
second color. Then \(2+3=5\) gives a contradiction.

Thus \(C\) has size less than \(\kappa\), so its complement consists of
candidates each with fewer than \(\kappa\) neighbors. The sparse graph
observation contradicts \(|\mathbb R|\geq\kappa\), finishing the proof.
