"""Finite audit of all local inequalities, including unused mask patterns."""
from itertools import product


def states():
    for o, i, j, p, a, b in product(range(2), repeat=6):
        if a and b and not p:
            continue
        if a and not b and (i < o or p < j):
            continue
        if b and not a and (j < o or p < i):
            continue
        for s, t in product(range(3), repeat=2):
            if (s < 2 and not a) or (t < 2 and not b):
                continue
            yield o, i, j, p, a, b, s, t


def edge(cell, remote):
    o, i, j, p, a, b, s, t = cell
    f = s == 0 and o + j > 0
    g = t == 0 and o + i > 0
    single = joint = offer = bonus = 0
    if f:
        if t == 2:
            single = 2*o*(1-b)
        elif t == 1:
            single = 2*o+i+j
        elif not g:
            single = 2
        elif remote:
            single = 2
            joint = max(0, 2*o+i+j-2)
        else:
            single = 2*o+i+j
    if not a:
        if b and not t:
            offer = 2*p*j
        elif not b and remote:
            offer = 2*i if o else 2*p*j
            bonus = p*(i+j if o else 2)
        else:
            offer = (2+i+j if o else 4*j) if p else 2*i
    return single, joint, offer, bonus


def reverse(cell):
    o, i, j, p, a, b, s, t = cell
    return o, j, i, p, b, a, t, s


def score(cell):
    return sum(cell[:4])*sum(cell[-2:])-2*(2*cell[0]+cell[1]+cell[2])


def run():
    cells = list(states())
    singles = doubles = 0
    for X, x, y in product(cells, range(2), range(2)):
        D, R, B, Q = edge(X, y)
        E, S, C, K = edge(reverse(X), x)
        assert score(X) + D+R+E+S >= B+Q+C+K
    for X, Y, y in product(cells, cells, range(2)):
        o, i, j, p, a, b, s, t = X
        O, I, J, P, A, B, F, G = Y
        if p > P or (O and (i > I or j > J)) or i*J > P:
            continue
        D, R, _, _ = edge(X, y)
        _, _, offer, bonus = edge(Y, y)
        if D and not A and (O or J) and G >= t and (G == t if y else G >= 1):
            singles += 1
            assert D <= offer
        if R and not A and not B:
            doubles += 1
            assert R <= bonus
    print('states', len(cells))
    print('local tests', 4*len(cells))
    print('positive single transfers', singles)
    print('positive joint transfers', doubles)


if __name__ == '__main__':
    run()
