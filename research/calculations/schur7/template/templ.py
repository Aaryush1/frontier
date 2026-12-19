import ctypes as c,sys,time,random,math
from array import array
from inspect_bases import *
from collections import Counter
from pysat.solvers import Solver
lib=c.CDLL('./cut.so')
buf=(c.c_int*13_000_000)()
def output(S,info):
 n=len(S)
 for i in range(n):
  for j in range(i,n-1-i):assert S[i]!=S[j] or S[i]!=S[i+j+1],(i,j)
 print('FOUND',n,info,flush=True)
 import json
 json.dump({'colors':S},open('found'+str(n)+'.json','w'));sys.exit()
def solve(N,x,info,maxc=4000,sol='cd19',test=False):
 d=(c.c_uint8*len(x))(*x)
 k=lib.reduce(N,d,buf)
 if k<0:return 'prop'
 if test:return 'open'
 with Solver(name=sol) as solver:
  cnf=buf[:k]; j=0
  while j<k:
   t=cnf.index(0,j)
   solver.add_clause(cnf[j:t])
   j=t+1
  solver.conf_budget(maxc)
  ok=solver.solve_limited()
  if ok:
   m=set(solver.get_model())
   def col(i):
    if d[i].bit_count()==1:return d[i].bit_length()-1
    return next(x for x in range(7)if d[i]>>x&1 and 7*i+x in m)
   S=[col(min(i,N-i))for i in range(1,N)]
   if N%3==0:
    q=N//3
    S[2*q-1]=next(x for x in range(7) if x!=S[q-1] and d[q]>>x&1 and 7*q+x in m)
   output(S,info)
  if ok is None:
   print('unknown',info,len(cnf),solver.accum_stats(),flush=True)
   return 'timeout'
  return 'unsat'
def low(m):
 s=bases['6-lower-536']
 if m=='a':return [9]+[s[(i*269)%537] for i in range(1,161)]
 if m=='b':return [9]+[int(t)for t in ''.join(open('5-lower-160.txt').read().split())]
 if m=='c':
  a=low('a');b=[9]+[s[(i*268)%537]for i in range(1,161)]
  return [x if x==y else -1 for x,y in zip(a,b)]
def plan(n,m,u,L,margin=0,span=160):
 b=m-margin
 z=[0]+[127]*(n//2)
 p=n-2*b
 for i in range(1,n//2+1):
  if i>p: z[i]=64
  if i>=b:continue
  j=(u*i)%m
  t=min(j,m-j)
  if t==0: z[i]=63
  elif t<=span:
   x=L[t]
   z[i]=1<<x if x>=0 else 31
  else:z[i]=63
 return z
if __name__=='__main__':
 h=int(sys.argv[1]);e=int(sys.argv[2]); margin=int(sys.argv[3]);cap=int(sys.argv[4]);span=int(sys.argv[5]); C=Counter();start=time.time()
 for n in range(h,e+1):

  for m in range(531,556):
   for u in [2,1,pow(2,-1,m) if m%2 else 3]:
    if math.gcd(u,m)!=1:continue
    for k in ['c','b']:
     L=low(k)
     r=solve(n,plan(n,m,u,L,margin,span),(n,m,u,k,margin,span),cap,test=not cap)
     C[r]+=1
  print('n=',n,C,'time',round(time.time()-start,2),flush=True)
