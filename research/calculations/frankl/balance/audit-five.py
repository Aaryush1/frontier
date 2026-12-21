"""Independent integer audit of all missing-trace reductions and score bounds."""
from itertools import permutations, product

# Each key lists f(0),...,f(4). Values are the degree vector followed
# by the projection vectors at the indicated thresholds.
PLANS = {
    '10000': ([0, 3, 6, 6, 6], {3: [2, 0, 1, 1, 1]}),
    '10001': ([0, 6, 12, 12, 14],
              {2: [0, 0, 1, 1, 1], 3: [0, 0, 2, 2, 2], 4: [1, 2, 0, 0, 0]}),
    '10012': ([4, 5, 5, 9, 9], {3: [2, 0, 2, 2, 2]}),
    '10043': ([1, 3, 3, 3, 3], {3: [0, 1, 1, 1, 1]}),
}
POINTS = range(5)
PERMS = list(permutations(POINTS))


def banned(f, p=POINTS):
    return {m for i, j in enumerate(f)
            for m in (1 << p[j], (1 << p[j]) | (1 << p[i]))}


def check_assignments():
    variants = [banned(list(map(int, s)), p) for s in PLANS for p in PERMS]
    count, orbits = 0, set()
    for f in product(*([j for j in POINTS if j != i] for i in POINTS)):
        omit = banned(f)
        assert any(v <= omit for v in variants)
        rep = min(tuple(p[f[p.index(i)]] for i in POINTS) for p in PERMS)
        orbits.add(rep)
        count += 1
    assert count == 1024 and len(orbits) == 13
    print(f'Accepted {count} assignments in {len(orbits)} orbits.')


def families(masks, k, A):
    # Adding x to an already closed A only forces x and x | y for y in A.
    # Each forced mask is at least x, so no earlier decision changes.
    while k < len(masks) and masks[k] in A:
        k += 1
    if k == len(masks):
        yield A
        yield A | {0}
        return
    x = masks[k]
    yield from families(masks, k + 1, A)
    yield from families(masks, k + 1, A | {x} | {x | y for y in A})


def check_template(s, w, terms):
    omit = banned(list(map(int, s)))
    allowed = set(range(32)) - omit
    assert all(x | y in allowed for x in allowed for y in allowed)
    assert 0 in allowed and 31 in allowed
    masks = sorted(allowed - {0, 31})
    assert min(min(v) for v in [w, *terms.values()]) >= 0
    margin = sum(w) - 3 * sum(sum(v) for v in terms.values())
    assert margin > 0
    total = tight = 0
    for A in families(masks, 0, {31}):
        c = len(A)
        n = [sum(x >> i & 1 for x in A) for i in POINTS]
        score = sum(w[i] * (2 * n[i] - c) for i in POINTS)
        for k, v in terms.items():
            rate = k - 3 * max(k - c, 0)
            score += sum(v[i] * (-3 * c if n[i] == c else rate) for i in POINTS)
        assert score >= 0
        tight += score == 0
        total += 1
    print(s, margin, total, tight)
    return total


if __name__ == '__main__':
    check_assignments()
    print('template margin families equality')
    n = sum(check_template(s, w, terms) for s, (w, terms) in PLANS.items())
    print(f'Accepted {n} template-family pairs.')
