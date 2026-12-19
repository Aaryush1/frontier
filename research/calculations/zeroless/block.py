f = [1]
for _ in range(8):
    g = [0] * (2*len(f))
    for j,v in enumerate(f):
        for d in range(1,10):
            g[(10*j+d)%len(g)] += v
    f = g
print(max(f))
assert max(f)==191918 and 2**40*max(f)**5 < 2*9**40
