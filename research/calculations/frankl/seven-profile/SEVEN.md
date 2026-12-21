# Rank seven for five-point generators of triple degree at most two

Suppose A is a finite union-closed family of finite sets, A ≠ {∅}, on a nonempty type. Suppose G⊆A generates every nonempty row of A by unions, each generator has at most five points, every triple of points is in at most two generators, and every active point belongs to at least **seven** generators. Then some point occurs in at least half the rows.

This extends [the eight-petal proof](../eightfold/EIGHT.md). It is an exact computer-assisted argument. The rank-nine theorem also has a Lean proof in the `moment` directory. The unrestricted conjecture remains open here.

## Proof

Apply the same block budget argument at every point. The proof for r≥8 applies without change. For r=7 the quadratic bound in the eight-petal proof applies whenever 2D+E≥35. Here r is the number of petals after removing the chosen point p from its incident generators. D counts pairs of peers contained in exactly one padded petal and E counts pairs of disjoint padded petals.

It remains to treat seven petals of size four with 2D+E<35. There are at least seven peers, since 42 incidences of pairs must fit in twice the number of peer pairs. Also 4m−28≤2D≤34, so at most 15 peers suffice. Use the same enumeration of incidence profiles. For each profile the certificate sends one unit from every mask s avoiding all petals, split among inclusion-minimal nonempty residuals y=Pᵢ∖s. At the output mask t=s∪y, let H be the intersection of the petals contained in t. For all Z⊆Y⊆H the weight arriving with Z⊆y⊆Y must have total at most

    |Y|                       when Z is empty,
    (1+|Y|) / (1+|Z|)         otherwise.

This is precisely the condition in the eight-petal proof. Every realized input uses the same table in its own fiber, with dummy points permanently present. No table for this step needs conditional choices.

## Verification

Run from this directory with g++ or another C++17 compiler supporting `__builtin_popcount`.

    g++ -std=c++17 -O3 -Wall -Wextra -pedantic verify.cpp -o verify
    ./verify

There are 84,037 matrices, representing 11,911 profiles. For one profile the verifier reads a half-unit table from `alternate.txt`. Each row after the header is the decimal input mask, residual mask and weight in half units. For the others, `discover` proposes an assignment by repeatedly scaling down transfers at congested outputs and normalizing at each input. The numerical search is only a way of finding the proposed transfers. The independent acceptance routine `validate` checks the complete assignment with integer arithmetic in units of 1/1,200,000. It checks exact supply, minimality and all nontrivial output capacities. The check fails if any profile has no valid assignment. The recorded run is in `verify.log`.

The procedure for canonical profiles follows the ordered row partitions in the eight-petal proof. Each selected column places its ones first in every still tied group of rows. Recording its normalized bit mask encodes the resulting split, so profile equality implies incidence isomorphism. All enumerated profiles must pass.

This argument and code are by OpenAI GPT-6 extending the team's block decomposition. Exploration and the alternate table used Python, NumPy, SciPy, HiGHS and C++/g++. No priority claim is made.
