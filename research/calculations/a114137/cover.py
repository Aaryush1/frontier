from math import gcd,lcm
K0=31578183342437226018483364220022071159573
D=2**360-1
ps=[3,5,7,11,13,17,19,31,37,41,61,73,109,151,241,331,631,1321,23311,61681]
def cover(k):
 pairs=[]
 for r in range(360):
  w=k+2**r
  p,q=min(((p,q) for i,p in enumerate(ps) if w%p==0 for q in ps[i:] if D%(p*q)==0 and w%(p*q)==0),key=lambda a:a[0]*a[1])
  pairs.append((p,q))
 return pairs
old=cover(K0)
P=lcm(*(p*q for p,q in old))
ks=[]
for r in range(360):
 a=(K0*2**r)%P
 if a%2==0:a+=P
 ks.append(a)
K=min(ks)
print('starting period',P,'starting K',K0)
print('new K', K,'r',ks.index(K))
pairs=cover(K)
period=lcm(*(p*q for p,q in pairs))
print('period',period,'max divisor',max(p*q for p,q in pairs),'is shift',K==K0*2**ks.index(K)%P)
print('distinct pairs',len(set(pairs)))
assert K%2 and P%period==0
packed=sum((p+(q<<16))<<(32*i) for i,(p,q) in enumerate(pairs))
with open('Data.part','w') as f:
 print('namespace Missed\n',file=f)
 print('def K : ℕ :=',K,file=f)
 print('def P : ℕ :=',period,file=f)
 print('def data : ℕ :=',hex(packed),file=f)
 print('\nend Missed',file=f)
