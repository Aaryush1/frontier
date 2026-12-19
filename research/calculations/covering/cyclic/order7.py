from itertools import combinations, combinations_with_replacement
from math import comb
points=range(6)
cases=0
for F in combinations_with_replacement([frozenset(c) for k in range(7) for c in combinations(points,k)],4):
 if sum(map(len,F))>15: continue
 if any(sum(q.issubset(b) for b in F)<2 for q in map(frozenset,combinations(points,1))): continue
 if any(sum(comb(7-len(b),4-k) for b in F if set(q)<=b)<(comb(7,4-k)+6)//7 for k in range(4,0,-1) for q in combinations(points,k)): continue
 cases+=1
 if cases<=3: print(F)
print('feasible fixed footprints:',cases)
