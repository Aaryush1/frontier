from math import prod,gcd,isqrt
from collections import Counter,defaultdict
def run(N):
 r,f=2,1
 used={1,2};prev={};fresh=2; n=2; a,b=1,2
 for i in range(2,N):
  m=prev.get(r,1)
  while m*r in used:m+=1
  prev[r]=m
  while gcd(m,f)!=1 or m*r in used:m+=1
  t=r*m;used.add(t)
  x=m;k=2;s=1
  while k*k<=x:
   if x%k==0 and r%k:s*=k
   while not x%k:x//=k
   k+=1
  if x>1 and r%x:s*=x
  yield i,a,b,r,f,t,m,s
  a,b=b,t;r,f=s,r
if __name__=='__main__':
 q=Counter()
 T=Counter()
 prev=0
 for i,a,b,r,f,t,m,s in run(40000):
  if r==1:
   if f%3: T[f]+=1
   else: q[f]+=1
  if r==1 and f%3 and f not in {2} and f>300 and i>39000:print(i,a,b,r,f,t,m,s)
 print(q.most_common(20))
 print(T.most_common(20))
