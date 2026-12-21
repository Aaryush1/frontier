#!/usr/bin/env python3
"""Check low precision rows independently by exact rational arithmetic."""
from fractions import Fraction
from pathlib import Path
import csv

Q = 1 << 61


def lift(previous):
    n = 3 * len(previous)

    def source(y):
        return 3 * previous[(2*y // 3) % len(previous)] if y % 3 == 2 else 0

    # Unroll along the powers of 2, then determine the first entry exactly.
    y, total, power = 1, 0, 1
    for _ in range(2 * len(previous)):
        total = 4 * total + source(y)
        power *= 4
        y = 2 * y % n
    assert y == 1
    p = [Fraction(0)] * n
    p[1] = Fraction(total, power - 1)
    y = 1
    for _ in range(2 * len(previous) - 1):
        p[2*y % n] = 4 * p[y] - source(y)
        y = 2 * y % n
    assert sum(p) == 1 and min(p) >= 0
    assert all(4 * p[y] == p[2*y % n] + source(y) for y in range(n))
    return p


def main():
    rows = list(csv.DictReader(Path(__file__).with_name('enclosures.csv').open()))
    assert len(rows) == 16
    p = [Fraction(1)]
    for k, fields in enumerate(rows, 1):
        row = {name: int(val) for name, val in fields.items()}
        assert k == row['k'] and 3**k == row['modulus']
        if k <= 7:
            p = lift(p)
            scores = [Fraction(0)] + [len(p) * p[y] / y**2 for y in range(1, len(p))]
            peak = max(scores)
            cert = sum(scores[1::2]) + Fraction(3, len(p))
            assert scores[row['odd_site']] == peak
            assert row['peak_lo'] <= Q*peak <= row['peak_hi']
            assert row['cert_lo'] <= Q*cert <= row['cert_hi']
        print(f"k={k:2} site={row['odd_site']:3} peak≈{row['peak_lo']/Q:.8f} "
              f"certificate≈{row['cert_lo']/Q:.8f}")
    print('Exact rational checks passed for k = 1 through 7.')


if __name__ == '__main__':
    main()
