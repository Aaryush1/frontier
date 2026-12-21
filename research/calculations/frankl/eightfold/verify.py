"""Independent integer check for the eight-incidence theorem.

Run with python3 verify.py. No numerical or nonstandard dependencies.
"""
from pathlib import Path

BASE = Path(__file__).resolve().parent
PC = int.bit_count


def columns_to_arms(C):
    return tuple(sum((1 << j) for j, y in enumerate(C) if y & (1 << i))
                 for i in range(8))


def edges_to_columns(P):
    return tuple(sum((1 << j) for j, y in enumerate(P) if y & (1 << i))
                 for i in range(max(P).bit_length()))


def search(m):
    # Columns are sorted by decreasing size then decreasing 8-bit integer.
    # The eight rows run from highest to lowest incidence vector.
    # Within each interval of tied rows the new column gets the highest bits.
    choices = tuple(sorted(range(1, 256), key=lambda c: (PC(c), c), reverse=True))

    def visit(C, used, rows, d):
        left = m - len(C)
        demand = sum(used)
        if left == 0:
            if demand or len(set(rows)) != 8:
                return
            e = sum(not (x & y) for i, x in enumerate(rows) for y in rows[:i])
            if 2 * d + e < 16:
                yield rows
            return
        upper = min(PC(C[-1]) if C else (2 * m - 2) // 3, demand - left + 1)
        lower = (demand + left - 1) // left
        if lower > upper or max(used) > left:
            return
        allowed = sum(1 << i for i, a in enumerate(used) if a)
        must = sum(1 << i for i, a in enumerate(used) if a == left)
        tie = sum(1 << i for i in range(7) if rows[i] == rows[i + 1])
        for col in choices:
            if PC(col) < lower:
                break
            if PC(col) > upper or col & ~allowed or must & ~col:
                continue
            if C and PC(col) == PC(C[-1]) and col > C[-1]:
                continue
            if col & tie & ~(col >> 1):
                continue
            intersections = [PC(col & v) for v in C]
            if any(a > 2 for a in intersections):
                continue
            newd = d + intersections.count(1)
            if newd >= 8:
                continue
            N = C + (col,)
            b = [a - ((col >> j) & 1) for j, a in enumerate(used)]
            # Every pair lies in at most two arms. Every odd remaining
            # demand forces a pair belonging to just one arm.
            need = [sum(b[i] for i in range(8) if (v >> i) & 1) for v in N]
            if max(need) > 2 * (left - 1) or newd + sum(a % 2 for a in need) >= 8:
                continue
            newrows = tuple(x + (((col >> i) & 1) << len(C))
                            for i, x in enumerate(rows))
            yield from visit(N, b, newrows, newd)

    yield from visit((), [4] * 8, (0,) * 8, 0)


def canonical(P):
    # Refining ordered partitions by the bits of successive columns
    # encodes incidence up to permutations of the eight arms and peers.
    def go(C, parts):
        if not C:
            return ()
        def key(col):
            return PC(col), tuple(PC(col & a) for a in parts)
        largest = max(map(key, C))
        nxt = []
        for x in set(C):
            if key(x) != largest:
                continue
            rest = list(C)
            rest.remove(x)
            split = tuple(b for a in parts for b in (a & x, a & ~x) if b)
            nxt.append(go(rest, split))
        return (largest,) + max(nxt)
    return go(edges_to_columns(P), (255,))


def subsets(x):
    y = x
    while y:
        yield y
        y = (y - 1) & x
    yield 0


def missing(P):
    full = (1 << max(P).bit_length()) - 1
    return {s for s in subsets(full) if all(x & ~s for x in P)}


def table(path):
    lines = path.read_text().splitlines()
    P = tuple(map(int, lines[0].split()))
    assert len(set(P)) == len(P) == 8 and all(PC(x) == 4 for x in P)
    C = edges_to_columns(P)
    assert min(C) > 0 and all(PC(x & y) <= 2 for i, x in enumerate(C) for y in C[:i])
    pairs = [tuple(map(int, s.split())) for s in lines[1:]]
    assert len(dict(pairs)) == len(pairs)
    return P, dict(pairs)


def check(P, assignment, domain, unused=()):
    assert set(assignment) == domain
    where = {}
    for s, y in assignment.items():
        residuals = {e & ~s for e in P}
        assert y and y in residuals and all(z == y or z & ~y for z in residuals)
        t = s | y
        assert t not in unused
        where.setdefault(t, []).append(y)
    checks = 0
    for t, charges in where.items():
        active = [p for p in P if p & ~t == 0]
        assert active
        common = t
        for e in active:
            common &= e
        assert all(y & ~common == 0 for y in charges)
        for B in subsets(common):
            for Z in subsets(B):
                hits = sum(not (y & ~B or Z & ~y) for y in charges)
                if Z:
                    assert (1 + PC(Z)) * hits <= 1 + PC(B)
                else:
                    assert hits <= PC(B)
                checks += 1
    return checks, len(assignment)


def main():
    assert __debug__, 'run Python without optimization'
    coverage = set()
    count = 0
    for m in range(8, 12):
        for P in search(m):
            coverage.add(canonical(P))
            count += 1
        print('up to', m, 'peers', count, 'matrices', len(coverage), 'profiles', flush=True)
    checks = links = 0
    for path in sorted(BASE.glob('link*.txt')):
        P, assign = table(path)
        coverage.remove(canonical(P))
        n, k = check(P, assign, missing(P))
        checks += n
        links += k
    P, restore = table(BASE / 'reserve.txt')
    coverage.remove(canonical(P))
    assert not coverage
    allrows = missing(P)
    reserve = set(restore)
    primary = allrows - reserve
    assert reserve <= allrows
    special = [(163, 228, 239), (147, 201, 223)]
    for a, b, t in special:
        u = a | b
        assert a in primary and b in primary and u in reserve
        y = t & ~u
        assert u | y == t and y and y in {p & ~u for p in P}
        assert all(p & ~u == y or p & ~(u | y) for p in P)
    n, k = check(P, restore, reserve, [239, 223])
    checks += n
    links += k
    for i in (163, 228):
        for j in (147, 201):
            Q, reduced = table(BASE / ('omit%d_%d.txt' % (i, j)))
            assert Q == P
            n, k = check(P, reduced, primary - {i, j}, [239, 223])
            checks += n
            links += k
            assert not {s | y for s, y in reduced.items()} & {s | y for s, y in restore.items()}
    print('complete', links, 'minimal extensions', checks, 'capacity checks')


if __name__ == '__main__':
    main()
