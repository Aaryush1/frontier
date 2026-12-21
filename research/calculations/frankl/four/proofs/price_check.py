#!/usr/bin/env python3
"""Integer verification of the local star tables. No numerical solver is used.

Sets are bit masks. Price column c stores the numerator at the input
trace s in the s-th hexadecimal digit from its right. Divide by 10.
"""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run without -O to enable every check.")


def sets(v):
    i = v
    while True:
        yield i
        if not i:
            break
        i = (i-1) & v


def bits(v):
    while v:
        yield v & -v
        v &= v-1


def contained(x, y):
    return x & ~y == 0


def shapes():
    """Read the 15 canonical configurations from the Lean declaration."""
    source = (root.parent / "study" / "Prices.lean").read_text()
    configs = re.findall(r"S = (\{\{[0-8, }{]+\}\})", source)
    assert len(configs) == 15
    for config in configs:
        yield [sum(1 << int(c) for c in e.split(",")) for e in
               re.findall(r"\{([0-8,]+)\}", config)]


def check(table, petals, ground, dom):
    assert table["S"] == petals and len(table["weights"]) == len(petals)
    assert all(0 <= col < (1 << (4*(ground+1))) for col in table["weights"])
    need, ban = table["need"], table["ban"]
    assert not need & ban and contained(need | ban, ground)
    amounts = {}
    for s in sets(ground):
        row = [(n >> (4*s)) & 15 for n in table["weights"]]
        amounts[s] = row
        assert sum(row) <= 10
        avoids = all(not contained(e, s) for e in petals)
        if avoids and all(dom[x] & s for x in bits(need & s)):
            assert sum(row) == 10

    # In the proof a price is zeroed if the full set of implications
    # fails. To overestimate any incoming total, retain just the one
    # implication for a subordinate that lies in T, if any. Allow its
    # dominator to be chosen afresh for each nonzero summand.
    tests = 0
    for y in sets(ground):
        for T in sets(y):
            k = T.bit_count()
            if k > 3:
                continue
            for x in [0, *bits(T)]:
                if (T & need) & ~x or x & ban:
                    continue
                if x and any(e & x and e.bit_count() < 3 for e in petals):
                    continue
                incoming = {}
                for R in sets(T):
                    if not R:
                        continue
                    s = y ^ R
                    if x & s and not (dom[x] & s):
                        continue
                    incoming[R] = sum(c for c, e in zip(amounts[s], petals) if contained(R, e))
                for Q in sets(T):
                    if x and not Q & x and not dom[x]:
                        continue
                    a, b = 1 + Q.bit_count(), 1 + k
                    d, r = int(x != 0), int(bool(x & Q))
                    value = sum(c for R, c in incoming.items() if contained(Q, R))
                    if a == 1:
                        lhs, rhs = value, 10*(b-1) - 4*d
                    else:
                        slots = 3 if (b,a)==(4,2) else 2**(b-a)
                        lhs, rhs = (a-r)*value, 10*b - 4*d - 6*r*slots
                    assert lhs <= rhs, (table["name"], y, T, x, Q, lhs, rhs)
                    tests += 1
    return tests


def main():
    data = json.loads((root / "prices.json").read_text())
    assert len(data) == len({d["name"] for d in data}) == 19
    tests = 0
    marks = 0
    for idx, petals in enumerate(shapes()):
        ground = 0
        for e in petals:
            ground |= e
        tables = [d for d in data if int(d["name"][:2]) == idx]
        assert tables
        dom = {x: ground ^ x for x in bits(ground)}
        for x in dom:
            for e in petals:
                if e & x:
                    dom[x] &= e
        for U in sets(ground):
            if any(e & U and (e.bit_count()!=3 or (e & U).bit_count()!=1) for e in petals):
                continue
            marks += 1
            assert any(contained(d["need"], U) and not d["ban"] & U for d in tables)
        for table in tables:
            n = check(table, petals, ground, dom)
            print(f"{table['name']}  {petals}  {n} bounds")
            tests += n
    print(f"OK. 15 shapes, {len(data)} tables, {marks} admissible marked sets and {tests} bounds.")


if __name__ == "__main__":
    main()
