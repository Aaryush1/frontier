from collections import Counter
from itertools import combinations
for file in ('blocks.txt','altblocks.txt'):
 b=list(map(int,open(file).read().split()))
 assert len(set(b))==len(b)==30 and all(t.bit_count()==7 for t in b)
 print(file,sorted(Counter((x&y).bit_count() for x,y in combinations(b,2)).items()))
fixed=[]
for g in open("group.txt"):
 p=list(map(int,g.split()))
 seen=set()
 z=[1]+[0]*8
 for i in range(30):
  if i in seen:continue
  n=0
  while i not in seen:
   seen.add(i);i=p[i];n+=1
  for j in range(8,n-1,-1):z[j]+=z[j-n]
 fixed.append(z[8])
print(fixed,sum(fixed)//len(fixed))
