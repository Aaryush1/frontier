"""Check all local inequalities for size and multiplicity five.

Run from the directory containing F3, F4, F5. These files are generated
by the companion family.cc. Uses only Python's standard library.
"""
from itertools import combinations, product
from collections import Counter
from coeffs5 import BASE, TABLE

UNIT = 120
assert BASE == (27, 18, 9, 34, 13, 8, 8, 2, 6, 2)

def points(y):
    while y:
        p = y & -y
        y -= p
        yield p

def subsets(y):
    s = y
    while s:
        yield s
        s = (s - 1) & y
    yield 0

def capacity(d, H, p):
    # All nonempty projected proper supports adding p within the cell.
    full = (1 << d) - 1
    proper = [z for z in H if p & z and z != full]
    if not proper:
        return 1
    # One proper support would give a stable trace contained in
    # every proper row through p.
    for b in range(1, full):
        if p & b and all((b | a) in H for a in H) and all(b & z == b for z in proper):
            return 2
    return 3

def bounds(d, mask):
    X = (1 << d) - 1
    F = frozenset(y for y in range(X + 1) if mask & (1 << y))
    assert X in F and all((a | b) in F for a, b in combinations(F, 2))
    P = tuple(points(X))
    Y = {X ^ y for y in F}
    H = Y - {0}
    R, B, V = X, 0, 0
    for y in H:
        R &= y
        B |= y
        if y.bit_count() == 1:
            V |= y
    C = {p: capacity(d, F, p) for p in P}
    E = {p: 2*sum(bool(y & p) for y in Y) - len(Y) for p in P}
    N = {p: sum((y ^ p) in Y for y in Y if y & p) for p in P}
    blocks, used = [], 0
    atoms = {y for y in H if not any(y & z == z and y != z for z in H)}
    for Z in atoms:
        shell = [y for y in H if [z for z in atoms if y & z == z] == [Z]]
        m = sum(y.bit_count() >= 2 for y in shell)
        if not m:
            continue
        b = 0
        for y in shell:
            b |= y
        assert b & used == 0
        assert b & V == (Z if Z.bit_count() == 1 else 0)
        used |= b
        blocks.append((Z, b, m))
    for k in range(d - 2):
        for subordinate in combinations(P, k):
            U = sum(subordinate)
            if any(C[u] >= 5 for u in subordinate):
                continue
            maximal = X ^ U
            guards = [[p for p in points(maximal)
                       if all(p & a for a in F if u & a)] for u in subordinate]
            for hs in product(*guards):
                top = dict(zip(subordinate, hs))
                designated = set(hs)
                for private in [0, *points(U & R)]:
                    # Private and other subordinates are ordered separately.
                    ordered = sorted(subordinate, key=lambda u: u != private)
                    ordered_h = tuple(dict.fromkeys(top[u] for u in ordered))
                    for S in ([maximal] if d-k == 3 else subsets(maximal)):
                        short = {p: int(bool(p & S)) for p in P}
                        short_ok = S | sum(u for u in subordinate if top[u] & S)
                        key = (d, k, len(designated), int(bool(private)),
                               tuple(short[h] for h in ordered_h),
                               (S & ~sum(designated)).bit_count())
                        A = TABLE[key]
                        W, G, T, L = {}, {}, {}, {}
                        score = 0
                        for p in P:
                            if p & U:
                                role = ('U', int(p == private), short[top[p]])
                                W[p], T[p], G[p], L[p] = ((0, 0, 0, 4) if p == private
                                                         else (2, 6, 2, 4))
                            else:
                                role = (('H', short[p], int(top.get(private) == p))
                                        if p in designated else ('P', short[p]))
                                W[p], T[p], G[p], L[p] = ((34, 13, 8, 5) if p & S
                                                          else (27, 18, 9, 5))
                            assert A[role] >= 0
                            score += UNIT * (A[role]*E[p] - T[p]*N[p])
                            if p & B and not p & (used | V):
                                score -= UNIT * W[p] // L[p]
                        for marked in ([0, 1] if B != X else [0]):
                            val = score
                            if marked:
                                val += UNIT * sum(G[p] for p in points(X ^ B))
                            for p in points(V & ~used):
                                val += UNIT * L[p] * T[p] // max(1+marked, C[p])
                            for Z, b, m in blocks:
                                lo = max(1+marked, max(C[p] for p in points(Z)))
                                hi = 1 if b == 31 or private else 4
                                if lo > hi:
                                    break
                                a = Z.bit_count()
                                total = 0
                                for p in points(Z):
                                    if p & U:
                                        m2 = min(m, (1 << max(0, 4-a)) - (a == 1)) if b == 31 else m
                                        total += 60 * W[p] * (m + m2)
                                    elif p & S:
                                        cap = 0
                                        if not Z & ~short_ok and (Z & S).bit_count() <= 3:
                                            width = (b & short_ok).bit_count() - max(0, (b & S).bit_count()-3)
                                            cap = (1 << (width-a)) - (a == 1)
                                        total += UNIT * (13*m + 8*min(m, cap))
                                    else:
                                        total += 60 * W[p] * m
                                    if p & V:
                                        total += UNIT * L[p] * T[p]
                                total -= UNIT * sum(W[p] for p in points(b & ~V))
                                total -= UNIT * sum(G[p] for p in points(b & ~Z))
                                val += max(total // i for i in range(lo, hi+1))
                            else:
                                if val > 0:
                                    raise AssertionError((d, sorted(F), U, top, private, S, marked,
                                                          blocks, C, val))
                                yield key, val

if __name__ == '__main__':
    total, ties = Counter(), Counter()
    for width in (3, 4, 5):
        families = 0
        with open('F%d' % width) as rows:
            for line in rows:
                families += 1
                for tag, z in bounds(width, int(line)):
                    total[tag] += 1
                    ties[tag] += (z == 0)
        print(width, 'representatives', families, 'running total', sum(total.values()), flush=True)
    assert set(total) == set(TABLE)
    print('profiles', len(total), 'checks', sum(total.values()), 'ties', sum(ties.values()))
