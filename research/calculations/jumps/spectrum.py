"""Reproduce the A260194 invariant and check the seven crossing windows.

Requires Python 3.9 or later, standard library only. Run with the Lean file
as the sole argument to compare all 1,230 generated rows with the proof.
The Lean kernel checks the underlying certificates independently of Python.
"""
from collections import deque
from functools import cache
from math import gcd, lcm
from pathlib import Path
import sys

KEY = 630


@cache
def divisors(s):
    return tuple(d for d in range(1, s + 1) if s % d == 0)


def step(v, d):
    x, y, a = v
    return (y, d, (a + d) % KEY)


def allowed(s, r, m, d):
    return gcd(d, m) == gcd(r, gcd(s, m))


def transfer(r, m, d):
    # c ≡ r (mod m) and d | c. A zero modulus means c = r exactly.
    if m == 0:
        return r + d, 0
    modulus = lcm(m, d)
    c = next(w for w in range(r, r + modulus, m) if w % d == 0)
    return (c + d) % modulus, modulus


def cover():
    # Partition states by (two jumps, current term modulo KEY).
    # In each part maintain one congruence containing all incoming terms.
    start = (1, 1, 3)
    classes = {start: (3, 0)}
    todo = deque([start])
    while todo:
        v = todo.popleft()
        x, y, _ = v
        r, m = classes[v]
        for d in divisors(x + y):
            if not allowed(x + y, r, m, d):
                continue
            w = step(v, d)
            new_r, new_m = transfer(r, m, d)
            if w in classes:
                a, b = classes[w]
                new_m = gcd(new_m, b, new_r - a)
                if new_m == b:
                    continue
                new_r %= new_m
            classes[w] = (new_r, new_m)
            todo.append(w)
    return classes


def required_factor(target, d):
    # Smallest f with target | lcm(f,d).
    common = gcd(target, d)
    rest = target // common
    while (factor := gcd(common, rest)) > 1:
        rest *= factor
        common //= factor
    return rest


def certificate():
    classes = cover()
    index = {v: i for i, v in enumerate(classes)}
    rows = []
    needed = []
    for v, (r, m) in classes.items():
        x, y, _ = v
        s = x + y
        links = {d: index[step(v, d)] for d in divisors(s) if allowed(s, r, m, d)}
        rows.append((x, y, r, m, links))
        # Retain enough information to recognize exactly the same jumps.
        needed.append(next(t for t in divisors(gcd(s, m))
                           if all((d in links) == allowed(s, r, t, d)
                                  for d in divisors(s))))
    # Propagate congruence requirements backwards to a fixed point.
    while True:
        old = needed.copy()
        for i in reversed(range(len(rows))):
            for d, j in rows[i][-1].items():
                needed[i] = lcm(needed[i], required_factor(needed[j], d))
                assert rows[i][3] % needed[i] == 0
        if old == needed:
            break
    groups = {}
    for (x, y, r, m, links), t in zip(rows, needed):
        groups.setdefault((x, y, r % t, t), len(groups))
    cert = []
    for x, y, r, m in groups:
        edges = []
        for d in divisors(x+y):
            if allowed(x+y, r, m, d):
                a, b = transfer(r, m, d)
                j = next(i for (u, v, R, M), i in groups.items()
                         if (u, v) == (y, d) and b % M == 0 and a % M == R)
                edges.append((d, j, (a - d) % b))
        cert.append((x, y, r, m, edges))
    return cert


def playback(x, y, c, length):
    hits = set()
    for _ in range(length):
        hits.add(y)
        x, y = y, gcd(x + y, c)
        c += y
    return hits


def main():
    cert = certificate()
    assert len(cert) == 1230 and cert[0][:3] == (1, 1, 3)
    if len(sys.argv) == 2:
        proof = Path(sys.argv[1]).read_text()
        pages = []
        for i in range(30):
            lines = [f'  ⟨{x}, {y}, {r}, {m}, {edges}⟩'
                     for x, y, r, m, edges in cert[i*41:(i+1)*41]]
            pages.append(f'noncomputable def page{i} : List Row := [\n'
                         + ',\n'.join(lines) + ']')
        assert all(page in proof for page in pages)
        print('All 30 pages of the Lean certificate match.')
    possible = {y for x, y, r, m, edges in cert}
    period = lcm(*(lcm(m, x+y) for x, y, r, m, edges in cert))
    assert all(0 < y <= m for x, y, r, m, edges in cert)
    assert period == 9626819098296074875200
    print(f'{len(cert)} rows, common modulus {period}.')
    seen = set()
    for base, length in [(76089372242, 69), (2601212814, 83), (657735962, 59),
                         (2047014, 20), (1600437722, 55), (4466828404922, 58),
                         (876138824564715, 91)]:
        # At the first crossing of base + k*period, the offset is < y.
        starts = {(x, y, base + j) for x, y, r, m, edges in cert
                  if (j := (r-base) % m) < y}
        assert starts
        common = set.intersection(*(playback(*s, length) for s in starts))
        print(f'{base}, {len(starts)} states, new forced jumps {sorted(common-seen)}')
        seen.update(common)
    assert seen == possible and 14 not in possible
    print('Exact positive spectrum:', sorted(possible))


if __name__ == '__main__':
    main()
