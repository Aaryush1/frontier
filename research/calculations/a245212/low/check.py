"""Sanity checks on the 2-adic local identities. No search for witnesses."""

def v(x):
    return (x & -x).bit_length()-1 if x else 10**4


def local(p, e):
    f, s, power = 1, 1, 1
    for j in range(1,e+1):
        power *= p
        f += (j+1)*power
        s += power
    return f,s


if __name__ == '__main__':
    tests = 0
    for e in range(1,65):
        values = {p: local(p,e) for p in range(1,80,2)}
        for p,(f,s) in values.items():
            assert v(f) == v(e+1)+v(e+2)-1
            assert v(s) == v(e+1) + (e%2)*(v(p+1)-1)
            if e%2 == 0:
                assert v(f-((e+2)//2)*s) >= v(e)+1+v(e+2)-1
            for q,(g,t) in values.items():
                if p >= q:
                    continue
                tests += 1
                k = v(p-q)
                if e%2:
                    assert v(s-t) == v(e+1)-1+k
                    assert v(f-g) >= v(e+1)-1+k
                elif k>=2:
                    assert v(f*t-g*s) == v(e)+k-1+v(e+2)-1
    print("Passed",tests,"polynomial comparisons")
