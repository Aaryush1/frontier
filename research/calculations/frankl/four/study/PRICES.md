# Integer certificates for prices at a heavy pivot

There are 15 canonical petal families in [Prices.lean](./Prices.lean). The theorem `FranklFour.High.concrete_prices` combines nine direct proofs with ten small integer tables covering the other six families. This note explains the ten tables.

A petal is a generator with the pivot removed. Write $S$ for the selected petals and $J$ for their union. Let $U$ be the set of subordinate points and $h$ their dominators. The special value `none` means domination by the pivot. Each petal containing $x\in U$ has size three, contains no other subordinate point and also contains $h(x)$ when this is a different point from the pivot.

## Organization

An input is a trace $s\subseteq J$ containing no petal. If $x\in s\cap U$, then $h(x)$ must be a point of $s$. For each $s$, the table gives nonnegative integers $w(s,e)$ indexed by $e\in S$. The proof uses $W=w/10$ on eligible inputs and zero otherwise.

Each table has masks `need` and `ban` specifying points that are required to be subordinate or required to be ineligible for subordinate status. [TableBranches.lean](./TableBranches.lean) chooses a table. Shape 11, with petals $\{0,3,4\},\{1,2,5\},\{0,1,2\}$, uses the first of $0,1,2$ marked as subordinate, or the case that none is marked. Shape 13, with petals $\{0,1,4\},\{0,2,3\},\{1,2,3\}$, splits on point 2. The other four use one table each.

## Removing the dependence on the full map of dominators

For a point $x$ define
$$
D(x)=\bigcap_{e\ni x}(e\setminus\{x\}).
$$
If $x\in U\cap s$ on an eligible input then $D(x)\cap s$ is nonempty. Every input satisfying this weaker condition for the mandatory marks and containing no petal has table sum ten. This verifies the input requirement for every actual $U,h$ in that branch.

At the output $y\subseteq J$, let $T\subseteq y$ have size at most three and $Q\subseteq T$. There is at most one subordinate point in $T$. Check the possibilities of no subordinate or one point $x$ there, respecting the masks. In the latter case the containing petals must all have size three, and if $D(x)$ is empty then $x\in Q$ is required. For each $\varnothing\ne R\subseteq T$ with $Q\subseteq R$, use the input $s=y\setminus R$. With $x$ subordinate, omit the term if $x\in s$ and $D(x)\cap s$ is empty. Each other term contributes
$$
\sum_{e\in S,\ R\subseteq e}w(s,e).
$$
The resulting integer sum must be at most $\lfloor10\cdot\text{highCap}\rfloor$ with the block and sender sizes $|T|+1$ and $|Q|+1$. These tests ignore further restrictions from petals included in $y$ or from subordinate points outside $T$. Since the prices are nonnegative, the bounds apply to the original inputs.

## Verification

The tables in [CertTables.lean](./CertTables.lean) use one four-bit digit per input mask in each column. Bit $i$ of a mask represents point $i$. The digit at offset $4s$ of the column for $e$ equals $w(s,e)$. [CheckPrice.lean](./CheckPrice.lean) checks the inequalities with natural arithmetic and [Footprint.lean](./Footprint.lean) checks the concrete labels. The kernel performs the finite reductions via `decide +kernel`.

[CellMask.lean](./CellMask.lean) proves the encoding and the coverage of the subset enumeration. [LabelData.lean](./LabelData.lean) and [TraceCheck.lean](./TraceCheck.lean) prove that the required input and output tests occur. [PriceSound.lean](./PriceSound.lean) converts the integer inequalities into the rational `Prices` interface. The numerical search used SciPy mixed-integer optimization. Its output is verified in Lean independently of the optimizer.

The optional Python cross-check parses those exact hexadecimal columns and verifies the branch partition, 228 input obligations and 28,208 output inequalities by integer and rational arithmetic in a separate enumeration order.

OpenAI GPT-6 developed this calculation with Lean, Mathlib and Python.
