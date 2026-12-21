"""Independent exact arithmetic cross-check of the tables stored in CertTables.lean.

Only the standard library is required. Lean checks the source directly
using its own executable predicate and general soundness proof.
"""
from fractions import Fraction
from pathlib import Path
from hashlib import sha256
from itertools import combinations
import re

HERE = Path(__file__).resolve().parent
expected = {
    '00A': ((3, 12), 0, 0),
    '01A': ((3, 28), 0, 0),
    '06A': ((3, 13, 14), 0, 0),
    '11A': ((25, 38, 7), 0, 7),
    '11B': ((25, 38, 7), 4, 3),
    '11C': ((25, 38, 7), 2, 1),
    '11D': ((25, 38, 7), 1, 0),
    '13A': ((19, 13, 14), 0, 4),
    '13B': ((19, 13, 14), 4, 0),
    '14A': ((7, 11, 13, 14), 0, 0),
}


def subsets(v):
    xs = [1 << i for i in range(9) if (v >> i) & 1]
    return [sum(s) for k in range(len(xs) + 1) for s in combinations(xs, k)]


def capacity(t, q, x):
    b, a = 1 + t.bit_count(), 1 + q.bit_count()
    d, r = int(bool(x)), int(bool(x & q))
    sub_cap = 3 if (b, a) == (4, 2) else 2 ** (b - a)
    if a == 1:
        return b - 1 - Fraction(2, 5) * d
    return (b - Fraction(2, 5) * d - Fraction(3, 5) * r * sub_cap) / (a - r)


def audit(petals, need, ban, cols):
    v = 0
    for e in petals:
        v |= e
    bits = [1 << i for i in range(9) if (v >> i) & 1]
    dom = {i: sum(j for j in bits if j != i and
                  all(j & e for e in petals if i & e)) for i in bits}

    def payment(s, e):
        return (cols[e] >> (4 * s)) & 15

    pay_checks = 0
    output_checks = 0
    coverage = {u for u in subsets(v) if u & need == need and not u & ban}
    for s in subsets(v):
        if any(s & e == e for e in petals):
            continue
        if any(not dom[i] & s for i in bits if i & need & s):
            continue
        assert sum(payment(s, e) for e in petals) == 10
        pay_checks += 1
    for y in subsets(v):
        for t in subsets(y):
            if t.bit_count() > 3:
                continue
            rs = subsets(t)
            for q in rs:
                for x in [0] + [i for i in bits if i & t]:
                    if need & t & ~x or ban & x:
                        continue
                    if x and any(e.bit_count() != 3 for e in petals if e & x):
                        continue
                    if x and not q & x and not dom[x]:
                        continue
                    amount = 0
                    for r in rs:
                        if not r or r & q != q:
                            continue
                        s = y - r
                        if s & x and not s & dom[x]:
                            continue
                        amount += sum(payment(s, e) for e in petals if r & e == r)
                    assert Fraction(amount, 10) <= capacity(t, q, x)
                    output_checks += 1
    return coverage, pay_checks, output_checks


def main():
    if not __debug__:
        raise RuntimeError("Run Python without -O so the checks are enabled")
    source = (HERE / "CertTables.lean").read_text()
    entries = re.findall(
        r"def c(\w+) : Table :=\s+⟨\[([0-9, ]+)\], \(fun e ↦(.*?)0\), (\d+), (\d+)⟩",
        source, re.S)
    assert [entry[0] for entry in entries] == list(expected)
    covered = {}
    a = b = 0
    print("table  petal masks           need ban   pay outputs")
    for name, labels, raw, need, ban in entries:
        petals = tuple(map(int, labels.split(',')))
        cols = {int(k): int(v, 16) for k, v in
                re.findall(r"if e == (\d+) then 0x([0-9a-f]+) else", raw)}
        need, ban = int(need), int(ban)
        assert (petals, need, ban) == expected[name]
        assert tuple(cols) == petals
        cov, paid, tested = audit(petals, need, ban, cols)
        seen = covered.setdefault(petals, set())
        assert seen.isdisjoint(cov)
        seen.update(cov)
        a += paid
        b += tested
        print(f"{name:6s} {str(petals):21s} {need:4d} {ban:3d} {paid:5d} {tested:7d}")
    for petals, parts in covered.items():
        v = 0
        for e in petals:
            v |= e
        assert parts == set(subsets(v))
    print(f"Verified {a} input obligations and {b} output inequalities in {len(entries)} tables.")
    print("SHA256", sha256(source.encode()).hexdigest())


if __name__ == "__main__":
    main()
