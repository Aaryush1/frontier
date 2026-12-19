# Erdős 949. Disproof search and audit

I found no counterexample. The current regular-cardinal proof in the parent directory avoids the main obstacle to a transfinite construction of a sum-free counterexample by forcing divisibility of almost all elements in the union C of S and its half. This yields a finite two-color Schur obstruction. My independent contributions are the dyadic affine step and a second derivation of the ladder. Both have been incorporated upstream in this work directory. I audited the regular argument informally, including the mixed midpoint step. The mixed midpoint argument at fixed t can be written as follows.

Suppose y and m(y+t) belong to C, yet y+t/2 is outside C. This gives a family of candidates v(y)=y+t/2. An edge satisfies y+(x+t)∈S. For each fixed x with m(x+t)∈C, use generic interpolation to get y+λ(x+t)∈C for λ=m/2^k≤1. This is impossible for a large set of y by generic avoidance of the difference λ(x+t)∈C. For regular cardinality, choose a large independent subset by transfinite recursion if the exceptions were large. Thus y+t/2∈C generically, and then affine extension gives y+t∈C generically. Apply this to the family with m y∈C but y∉C. For fixed x a large set of neighbors y would have x+y∈C, so take t=−x and base point x+y. No extra covering lemma is needed.

## Singular case

A graph-theoretic obstruction to naive extension is the disjoint union of cf κ cliques of sizes tending to κ. Every vertex has degree less than κ, but every independent set has size at most cf κ. One can still prove a useful two-level lemma.

**Lemma.** In a graph on κ vertices without an independent set of size κ, let L be the vertices of degree less than κ. If κ is singular, then the independent subsets of L have a common size bound μ less than κ.

Proof. Otherwise, recursively construct cf κ consecutive independent blocks of increasing regular sizes converging to κ. Each selected block has a uniform degree bound below κ. At each stage the union of prior blocks and their neighborhoods has size below κ since the number of blocks used so far is below cf κ and each has its own bound. Choose an independent set in L of regular size larger than cf κ, this prior union, and the next target size. Remove the prior union. Partition by a cofinal sequence of degree bounds below κ. One cell has the full regular size, giving the new block. The union of all blocks is then independent and has size κ.

Consequently a failed low-degree step in the regular proof forces neighborhoods unbounded in size below κ, yet uniformly bounded independence number. For each fixed red shift x, a midpoint exception family
    E(x) = {a ∉ S | a−x, a+x ∈ S}
is independent under addition into S. If such families have unbounded sizes, the graph on their union necessarily contains a vertex with κ neighbors. The same holds for any subfamily retaining cofinally large individual independent sizes. This produces a fixed red-adjacency translate across many blocks, but I have not shown how to enforce the matching shifts needed to repeat the regular proof.

## Early alternative route

Assume that one can choose a sequence of generic red points e_j and a fixed red x. Let T_j be the offsets h on prior points with e_j+h in C. After affine extension the T_j are dyadic submodules disjoint from C. Give i<j the label r when e_i+rx∈T_j. If labels ij=a, ik=b, jk=c with a≠b and c/(a−b) dyadic, then T_k contains
    e_j+c x + c/(a−b) (e_i+b x) = e_j+c/(a−b) (e_i+a x),
which lies in C, a contradiction. This excludes certain non-row-constant triangles. The plain two-color graph obstruction is insufficient. A binary Suslin tree, if one exists, supports colors on comparable pairs given by the earlier node's branch choice. The colors are row-constant on chains and each color graph has no uncountable independent set. The direct division proof supersedes this route for regular cardinals.

## An unconditional structural obstruction for the singular case

If no desired independent set of size κ exists, S must have upper Banach density zero in the additive group of real numbers regarded as discrete. This argument is independent of the regularity of κ.

Let m be any translation-invariant mean. Every set of size less than κ has m-measure zero by taking arbitrarily many disjoint translates. Fix a nonzero z∈S, since S empty is trivial and 0∈S is impossible. Put H=ℚz. Consider the stationary probability distribution on {0,1}^H of the random pattern h↦1_S(y+h), with cylinder probabilities prescribed by m in the variable y. This countably additive law exists by consistency of the finite-dimensional probabilities. We use only these cylinder probabilities from the finitely additive m.

Almost surely the support T of the pattern is closed under midpoints. Indeed, a midpoint violation at a fixed pair of coordinates has probability zero, as the shifted midpoint belongs to a fixed midpoint exception family of size below κ. There are countably many coordinate pairs. Also T contains no pair of difference z by sum-freeness of S.

For fixed x,t∈H, condition on x and x+t lying in T. Poincaré recurrence for translation of the pattern by t shows that almost surely x+nt lies in T for some n≥3. Then x+2t lies in T too. To see this, choose k large and write 2·2^k=an+b with 0≤b<n and a+b≤2^k. The desired point is an average of a copies of x+nt, b copies of x+t and the remaining copies of x, with a total of 2^k inputs. Countability gives this implication for all x,t simultaneously.

Consequently T is empty or a coset of a subgroup. For x,y,u∈T, average x,y and reflect u about their midpoint to obtain x+y−u∈T. This subgroup must be proper by the difference-z exclusion. Every proper subgroup of the divisible group H has infinite index. Each such coset has density zero on any fixed Følner sequence of H, by comparing with arbitrarily many disjoint translates. The expected density on every term of that sequence equals m(S) by stationarity. Dominated convergence thus forces m(S)=0.

For example one may take the finite intervals of multiples k z/n! for integers |k|≤n·n!, which are Følner in H. The obstruction here is a mathematical argument, not an independently compiled Lean theorem. It does not yet rule out a very sparse S.
