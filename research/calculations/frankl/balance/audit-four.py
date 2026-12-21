"""Direct integer audit of the four-point inequality, independent of Lean."""
from collections import Counter

# Representatives use the forbidden singleton {0}, mask 1, and full row 15.
def families(k, A):
    while k in A and k < 15:
        k += 1
    if k == 15:
        yield A
        return
    yield from families(k + 1, A)
    yield from families(k + 1, A | {k} | {k | x for x in A})

def check():
    n, tight = Counter(), Counter()
    for F in families(2, {15}):
        for A in (F, F | {0}):
            assert 1 not in A and 15 in A
            assert all(x | y in A for x in A for y in A)
            freq = [sum(x >> i & 1 for x in A) for i in range(4)]
            scores = [2 * a - len(A) for a in freq]
            gamma = [2 if a < len(A) else -3 * len(A) for a in freq]
            value = 4 * (scores[0] + 3 * sum(scores[1:])) + 3 * sum(gamma)
            assert value >= 0
            k = freq.count(len(A))
            n[k] += 1
            if value == 0:
                tight[k] += 1
    print('common_points families equality')
    for k in sorted(n):
        print(k, n[k], tight[k])
    print(f'Accepted {sum(n.values())} local families.')

if __name__ == '__main__':
    check()
