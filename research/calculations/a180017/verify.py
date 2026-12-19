"""Independently check the 24 shifts and match the Lean declarations."""
from pathlib import Path
from re import findall

def ternary_digit_sum(n):
    result = 0
    while n:
        n, d = divmod(n, 3)
        result += d
    return result

def shifts(rows):
    assert len(rows) == 6
    for j, row in enumerate(rows):
        s, *pq = map(int, row.split())
        assert s == 4**j and len(pq) == 8
        for i, delta in enumerate((-4*s, -2*s, 2*s, 4*s)):
            p, q = pq[2*i:2*i+2]
            a, b = 2**p, 3**q
            assert a >= 2**(16*s) and b >= 2**(16*s)
            assert p + 2*q + 1 <= 64*s
            assert ternary_digit_sum(a) - b.bit_count() == delta
            k = max(a.bit_length(), b.bit_length()).bit_length()
            assert a < 3**(2**k) and b < 2**(2**k)
            yield (p, q, k)

here = Path(__file__).resolve().parent
source, = (here.parent.parent / "attempts/oeisa180017.conjecture").glob("*/solution.lean")
actual = [tuple(map(int, triple)) for triple in
          findall(r"exact certify _ _ (\d+) (\d+) (\d+)", source.read_text())]
expected = list(shifts((here / "seeds").read_text().splitlines()))
assert expected == actual
print("All 24 shifts checked. The triples agree with the Lean source.")
