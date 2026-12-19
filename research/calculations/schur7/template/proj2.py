from lazyfullsat import *
from itertools import combinations
def make(u):
 X=[9]+[bases['8-lower-5845'][u*i%5846] for i in range(1,1780)]
 A=[0]*8
 for i in range(1,1780):A[X[i]]|=1<<i
 B=[a<<1780 for a in A]
 for i in range(1,1780):B[X[i]]|=1<<(1780-i)
 W=[[500]*8]+[[(A[c]&(B[c]>>(1780-i))).bit_count()+(2*i<1780 and X[i*2]==c) for c in range(8)]for i in range(1,1780)]
 return X,W
def proj(X,W,drop,threshold,alt=0):
 keep=[i for i in range(8)if i not in drop]
 spare=((1<<7)-1)^((1<<len(keep))-1)
 z=[0]*1780
 for i in range(1,1780):
  home=X[i]
  z[i]=sum(1<<j for j,c in enumerate(keep)if c==home or W[i][c]<=threshold)
  if home in drop or W[i][home]>0 or z[i].bit_count()>1:z[i]|=spare
  elif alt and min((W[i][c] for c in drop),default=500)<=alt:z[i]|=spare
 return z
def run(Us,sizes,thresholds,cap=2500,alt=0):
 C=Counter();start=time.time()
 for u in Us:
  X,W=make(u)
  for size in sizes:
   for drop in combinations(range(8),size):
    for t in thresholds:
     z=proj(X,W,drop,t,alt)
     r=solve(1780,z,('prj',u,drop,t,alt),cap)
     C[r]+=1
     if r in ('timeout','unsat'):break
  print(u,C,round(time.time()-start,2),flush=True)
if __name__=='__main__':
 run([1,5011,1617,4229,457,1169,1525,4321,4677,1595,4251],[2],[3,9,16],cap=2500)
