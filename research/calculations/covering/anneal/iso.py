import itertools as it, json
b=json.load(open('closest.json'))['blocks']
t=[c for c in it.combinations(range(1,14),4) if not any(set(c)<=set(v) for v in b)]
print(t)
add=sorted(set().union(*t))
print('add',add)
a=json.load(open('../../../../test/fixtures/witness/covering-13-7-4-size30.json'))['blocks']
def counts(blocks):
 return {x:sum(set(x)<=set(h) for h in blocks) for k in [1,2,3] for x in it.combinations(range(1,14),k)}
A=counts(a)
B=counts(b+[add])
def rec(p):
 i=len(p)+1
 if i==14:
  if all(sorted(p[k-1] for k in h) in a for h in b+[add]):print('isomorphism',p)
  return
 for j in set(range(1,14))-set(p):
  if all(B[x+(i,)]==A[tuple(sorted([p[k-1] for k in x]+[j]))] for r in range(3) for x in it.combinations(range(1,i),r)):rec(p+[j])
rec([])
