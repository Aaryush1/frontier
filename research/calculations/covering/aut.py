from itertools import combinations
B = list(map(int,open('blocks.txt').read().split()))
X = range(13)
counts = [sum(b&t==t for b in B) for t in range(8192)]
def extend(p):
    k = len(p)
    if k==13:
        print(*[B.index(sum(1<<p[i] for i in X if b>>i&1)) for b in B])
        return
    for x in X:
        if x in p:continue
        if all(counts[(1<<k)|sum(1<<i for i in T)]==counts[(1<<x)|sum(1<<p[i] for i in T)] for n in range(4) for T in combinations(range(k),n)):extend(p+[x])
extend([])
