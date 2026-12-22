"""Build rooted certificates for multiplicity five."""
from branches import Chart, profiles, bits
from make_free5 import tile,write
from collections import Counter

def rooted(pr):
 f=Chart(pr)
 X,U,S,D=f.x,f.U,f.S,f.D
 counts=Counter()
 leaves={}
 for R in f.live:
  if R&D != D:continue
  n=R.bit_count()
  a=int(n==1)
  for B in f.live:
   if R&B!=R:continue
   b=B.bit_count()
   full=b==5
   wt=0;sub=0;short=0;top=0;gift=0;tip=0;lock=0
   for p in f.pts:
    if B&p:
     if p==R:
      top+=120*f.T[p]*f.L[p]
      tip+=120*f.T[p]
     else:lock+=120*f.W[p]
     if R&p:
      if p&U:
       if p!=D:wt+=120;sub+=120
      elif p&S:wt+=1560;short+=960
      else:wt+=1620
     else:lock+=120*f.G[p]
    else:gift+=120*f.G[p]
   width=(B&f.allow&~S).bit_count()+min(3,(B&S).bit_count())
   sCap=(1<<max(0,width-n))-a if f.allowed[R] else 0
   labels=[y for y in f.live if y&R==R and y&B==y]
   incl=sum(1<<y for y in labels)
   adj={y: [(1<<(y^p),120*f.T[p],p)for p in f.pts if y^p and incl>>(y^p)&1]for y in labels}
   for c in ([1]if D or full else [1,2,3,4]):
    counts['cases']+=1
    bases=[]
    for j in [0,1]:
     # first bit narrow for U, second for S
     load=wt
     cost=top-lock-c*(tip+f.sm)+c*(gift if c>1 else 0)
     load+=sub
     if j:cost+=short*sCap
     else:load+=short
     bases.append((j,load,cost-a*load))
    def rec(l,u):
     counts['nodes']+=1
     if l&~u or any(not (u&f.axis[p])for p in bits(B)):return 0
     best=(-1,0);vals=[a for _,_,a in bases]
     for y in labels:
      if not (u>>y&1):continue
      known=l>>y&1
      net=c*(f.excess[y]-sum(t for mask,t,p in adj[y]if mask&l and (p&y or not known)))
      for idx,(_,w,_) in enumerate(bases):
       if known or net+w>0:vals[idx]+=net+w
      if not known:best=max(best,(max(1,net+bases[0][1]),y))
     for (j,_,_),val in zip(bases,vals):
      if val<=0:
       counts[j]+=1
       return 32*j
     if best[0]<0:
      print('fail',pr,(R,B,c),vals,[y for y in labels if l>>y&1])
      raise ValueError((pr,R,B,c))
     y=best[1];ll=l|1<<y
     for z in labels:
      if l>>z&1:ll|=1<<(y&z)
     p=rec(ll,u);q=rec(l,u^(1<<y))
     return y|(p.bit_length()<<5)|((p|(q<<p.bit_length()))<<23)
    tree=rec(1<<R,incl)
    if tree:leaves[R*128+B*4+(c-1)]=tree
 return counts,leaves

def plan(z):
 if not z:return '0'
 if len(z)==1:return '(if key = %d then %s else 0)'%(z[0][0],hex(z[0][1]))
 i=len(z)//2
 return '(if key < %d then %s else %s)'%(z[i][0],plan(z[:i]),plan(z[i:]))
if __name__=='__main__':
 ps=[*profiles(),*profiles(True)]
 groups=[[]];counts=Counter()
 for idx,pr in enumerate(ps):
  c,trees=rooted(pr);counts+=c
  if sum(item[0]for item in groups[-1])+c['nodes']>1800:groups.append([])
  groups[-1].append((c['nodes'],idx,pr,trees))
 print(counts)
 for j,g in enumerate(groups):
  name='SquareProof%02d'%j
  src='''import SquarePanel

/-! # Rooted certificates checked by kernel reduction -/
namespace FranklSquare.RootNum
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1000000
'''
  for n,idx,pr,trees in g:
   fun=('(key : ℕ)' if trees else '(_key : ℕ)')
   src+=f'''
def plan{idx} {fun} : ℕ :=
  {plan(sorted(trees.items()))}
theorem check{idx} : Tile.verify {tile(pr)} plan{idx} = true := by decide +kernel
#print axioms check{idx}
'''
  write(name,src+'end FranklSquare.RootNum\n')
  print(name,sum(a[0]for a in g),len(g))
