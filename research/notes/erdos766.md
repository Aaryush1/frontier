# An edge-by-edge bound for Erdős 766(ii)

Let $f(n,k,r)$ be the least $m$ such that every $n$-vertex graph with
exactly $m$ edges contains some $k$-vertex subgraph with $r$ edges.
The subgraph can vary with the host. It need not be induced.

The Lean theorem `forcing_gap` gives
$$ f(n,k,r) \ge f(n,k,l) + r-l
\qquad (n\ge k,\ 0\le l\le r\le \tbinom{k}{2}+1). $$
Thus there is no need to take a limit in $n$. The extra endpoint
is meaningful because the definition permits a vacuous guarantee when
no host with the specified number of edges exists.

For the one-step bound, put $m=f(n,k,l+1)$. The empty graph shows that
$m>0$. Consider any host with $m-1$ edges. If it is complete we can pick
$l$ edges on $k$ of the vertices. Otherwise add one missing edge and
use the guarantee for $m$. An injection of vertices induces an
injection on unordered pairs, so at most one witness edge is lost when
we undo the addition. Retain any $l$ surviving edges. Induct on the
difference of the requested sizes.

This answers the varying-subgraph question from the 1964 source.
The separately stated minimum-extremal-number question requires a
single fixed graph and remains outside this argument.

Earlier formal results on part (ii) are recorded by
[Open Math Agents](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos766.erdos_766.parts.ii.lean),
including work submitted by [timlantin](https://github.com/lefttosolve2/open-math-agents/pull/9389),
[wtho704](https://github.com/lefttosolve2/open-math-agents/pull/21232),
[jacklarmer](https://github.com/lefttosolve2/open-math-agents/pull/63080) and
[mnewlin](https://github.com/lefttosolve2/open-math-agents/pull/167053).
The present implementation was derived from the definition without consulting their proof code.
