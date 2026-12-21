"""Small exact examples of CollatzLattice scores, independent of the Lean audit."""
from fractions import Fraction
from argparse import ArgumentParser


def states(k):
    # Each state records b and 3^q. Distinct words stay in separate rows.
    values = [(0, 1)]
    for j in range(k):
        values += [(3*b + 2**j, 3*d) for b, d in values]
    return values


def total(terms):
    # Balanced additions avoid repeated addition to a large common denominator.
    while len(terms)>1:
        terms = [terms[j]+terms[j+1] for j in range(0, len(terms), 2)]
    return terms[0]


def level(k):
    n = 2**k
    starts = set()
    small = n
    u, v, m = [], [], []
    for b, d in states(k):
        y = ((b * pow(n, -1, d) - 1) % d) + 1
        r = n*y
        assert 0 <= b < r and (r-b) % d == 0
        x = (r-b)//d
        assert 1 <= x <= n and x not in starts
        starts.add(x)
        small = min(small, r//d)
        score = Fraction(d*d, r*r)
        u.append(score)
        v.append(score * Fraction(r, r-b)**4 if y>2 else Fraction())
        m.append(score*y)
    assert len(starts)==n
    return total(u), total(v), total(m), small


if __name__=="__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("levels", nargs="?", type=int, default=12)
    args = parser.parse_args()
    if not 0 <= args.levels <= 18:
        parser.error("Choose a maximum level in 0..18 for this exponential example.")
    print(" k        U(k)        V(k)      M_1(k)  floor")
    for k in range(args.levels+1):
        u, v, m, r = level(k)
        print(f"{k:2}  {float(u):10.7f}  {float(v):10.7f}  {float(m):10.7f}  {r:5}")
