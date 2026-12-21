"""Pure-integer test of the candidate cell inequality. Input from family.cc.
No LP solver or model data are used. Run python3 verify.py from this folder.
"""
from collections import Counter
from itertools import combinations, product

SCALE=2040
BETA=1560 # 13/17
UW=1080 # 9/17
# key: cardinality, # subordinate points, # distinct assigned dominators
# entries for ordinary maximal, subordinate, maximal assigned dominator
ALPHA={
 (3,0,0):(1620,0,0),
 (4,0,0):(780,0,0),
 (5,0,0):(600,0,0),
 (4,1,1):(460,970,910),
 (5,1,1):(600,150,990),
 (5,2,1):(612,207,1314),
 (5,2,2):(0,0,1170),
}

def atoms(y):
 while y:
  yield y&-y
  y&=y-1

def verify(d,mask):
 top=(1<<d)-1
 X=list(atoms(top))
 Y={top-i for i in range(top+1) if mask>>i&1}
 assert 0 in Y and all(i&j in Y for i in Y for j in Y)
 O=Y-{0}
 lost=0
 for y in O:lost|=y
 R=top
 for y in O:R&=y
 V=sum(i for i in X if i in Y)
 nonemptyAtoms=[i for i in O if not any(j!=i and j&i==j for j in O)]
 groups=[]
 used=0
 for Z in nonemptyAtoms:
  shell=[y for y in O if Z&y==Z and not any(y&W==W and W!=Z for W in nonemptyAtoms)]
  inp=len(shell)-int(Z.bit_count()==1)
  if not inp:continue
  B=0
  for y in shell:B|=y
  assert B&used==0 and V&B==(Z if Z.bit_count()==1 else 0)
  used|=B
  groups.append((Z,B,inp))
 excess={p:2*sum(bool(p&y)for y in Y)-len(Y)for p in X}
 toggles={p:sum(not y&p and (y|p)in Y for y in Y)for p in X}
 # All assignments of subordinate points and a maximal dominator for each.
 for k in range(d-2):
  for sub in combinations(X,k):
   U=sum(sub)
   ds=[[p for p in X if not p&U and not any(y&p and not y&u for y in Y)]for u in sub]
   for H in product(*ds):
    for private in [0,*atoms(U&R)]:
     typ=(d,k,len(set(H)))
     alpha=(0,0,0) if private else ALPHA[typ]
     W={p:0 if p==private else UW if p&U else SCALE for p in X}
     score=0 # six times the scaled score
     for p in X:
      role=1 if p&U else 2 if p in H else 0
      score+=6*alpha[role]*excess[p]
      if not p&U:
       score-=6*BETA*toggles[p]
       if p&V and not p&used:
        score+=6*BETA*(4 if p&R else 2)
      if p&lost and not p&V and not p&used:
       score-=6*(W[p]//(3 if p&U else 4))
     for Z,B,m in groups:
      cnt=0
      for p in atoms(Z):
       if p&U:
        lim=m
        if B.bit_count()==5:
         r=Z.bit_count()
         lim=min(m,(1<<max(0,4-r))-int(r==1))
        cnt+=W[p]*(m+lim)//2
       else:
        cnt+=SCALE*m//2
        if p&V:cnt+=4*BETA
      cnt-=sum(W[p] for p in atoms(B&~V))
      cmin=1 if Z&R else 2
      cmax=1 if B.bit_count()==5 or private else 3
      assert cmin<=cmax
      score+=max(6*cnt//c for c in range(cmin,cmax+1))
     if score>0:raise AssertionError((d,mask,U,H,private,score))
     yield typ+(bool(private),),score

if __name__=='__main__':
 total=Counter();ties=Counter()
 for d in (3,4,5):
  for m in open('F%d'%d):
   for typ,z in verify(d,int(m)):
    total[typ]+=1
    ties[typ]+=int(z==0)
 for typ in sorted(total):
  print(typ,total[typ],ties[typ])
 print('Total marked cells checked up to symmetry:',sum(total.values()),'tight:',sum(ties.values()))
