"""Exact verification of the supplementary rank-six certificates.

Run python3 verify.py > manifest, then run ./scan < manifest.
Only the Python standard library is needed.
"""
from collections import Counter, defaultdict
from functools import reduce
import gzip
import json
from operator import and_, or_
from pathlib import Path
import sys

totals = Counter()


def subsets(x):
    y = x
    while y:
        yield y
        y = (y - 1) & x
    yield 0


def inside(x, y):
    return (x & ~y) == 0


def validate(plan):
    scale, petals = plan['scale'], plan['P']
    assert type(scale) is int and scale > 0
    assert len(set(petals)) == len(petals) == 6
    assert all(type(p) is int and p > 0 and p.bit_count() == 4 for p in petals)
    m = max(petals).bit_length()
    assert 7 <= m <= 17
    n = 1 << m
    full = n - 1
    assert reduce(or_, petals) == full
    common = reduce(and_, petals)
    assert common.bit_count() <= 1
    for i in range(m):
        for j in range(i):
            assert sum(inside((1 << i) | (1 << j), p) for p in petals) <= 2

    # H[t] = intersection of all active petals. -1 means inactive.
    H, joined = [], []
    for t in range(n):
        active = [p for p in petals if inside(p, t)]
        H.append(reduce(and_, active, -1))
        joined.append(reduce(or_, active, 0))

    alpha, domination = [0] * m, [0] * m
    sent = [0] * n
    offset = [0] * n
    support = [0] * n
    reserve = [0] * n
    direct = [defaultdict(int) for _ in range(n)]
    additional = [defaultdict(int) for _ in range(n)]
    for op, *u, w in plan['W']:
        assert type(w) is int and w > 0
        assert all(type(i) is int and 0 <= i < n for i in u)
        totals[op] += 1
        if op == 'a':
            i, = u
            # A peer in at least two petals cannot be a padding point.
            assert i < m and sum(bool(p & (1 << i)) for p in petals) >= 2
            alpha[i] += w
        elif op == 'dom':
            i, = u
            assert common == (1 << i)
            domination[i] += w
        elif op == 'ramp':
            a, = u
            assert common and not a & common
            reserve[a] += w
            offset[a] -= w
            offset[a | common] += 16 * w
        elif op == 'pair':
            a, b = u
            offset[a] -= w
            offset[b] -= w
            offset[a | b] += w
            support[full] -= w
        elif op == 'up':
            a, b = u
            assert H[a] >= 0 and any(a | p == b for p in petals)
            support[a] += w
            support[b] -= w
        elif op in ('min', 'sup'):
            s, t = u
            assert H[s] < 0 and H[t] >= 0
            assert s | joined[t] == t
            sent[s] += w
            y = t ^ s
            if op == 'min':
                assert y and inside(y, H[t])
                direct[t][y] += w
            else:
                additional[t][y] += w
        else:
            raise AssertionError(op)
    assert sum(domination) <= scale
    for a, w in enumerate(reserve):
        if w:
            for i in range(m):
                if (1 << i) != common:
                    assert w <= reserve[a | (1 << i)]

    for t, c in enumerate(H):
        e = sum(-v if t & (1 << i) else v for i, v in enumerate(alpha))
        d = sum(v for i, v in enumerate(domination) if t & (1 << i))
        if c < 0:
            assert sent[t] >= scale + e - 2 * d + offset[t]
            totals['inputs'] += 1
            continue
        locked = support[t] - e
        free = support[t] - 2 * e + 2 * d - offset[t]
        assert min(locked, free) >= 0
        assert sum(additional[t].values()) <= free
        for i in range(m):
            assert sum(v for y, v in additional[t].items() if y & (1 << i)) <= locked
        for Y in subsets(c):
            if not Y:
                continue
            for Z in subsets(Y):
                a = sum(v for y, v in direct[t].items() if inside(y, Y) and inside(Z, y))
                b = sum(v for y, v in additional[t].items() if inside(Z, y))
                excess = a + b - (locked if Z else free)
                assert excess * (Z.bit_count() + 1) <= scale * (Y.bit_count() + int(bool(Z)))
                totals['capacity'] += 1
    return petals


def main():
    assert __debug__, 'run without optimization'
    with gzip.open(Path(__file__).with_name('plans.json.gz'), 'rt') as f:
        accepted = [validate(json.loads(line)) for line in f]
    print('weighted certificates', len(accepted), file=sys.stderr)
    for k, v in sorted(totals.items()):
        print(k, v, file=sys.stderr)
    print(len(accepted))
    for petals in accepted:
        print(*petals)


if __name__ == '__main__':
    main()
