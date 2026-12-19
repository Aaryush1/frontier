import ctypes as c,sys,time,random,math
from array import array
from inspect_bases import *
from collections import Counter
from pysat.solvers import Solver
lib=c.CDLL('./fullcut.so')
buf=(c.c_int*25_000_000)()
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
   S=[col(i) for i in range(1,N)]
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
from nested import nested
def addmirror(n,z,policy):
 d=[0]+[z[min(i,n-i)] for i in range(1,n)]
 if policy==1:
  for i in range(n//2+1,n):
   if d[i]==31:d[i]=63
   if d[i]==63:d[i]=127
 if policy==2:
  for i in range(n//2+1,n):
   if d[i] in (31,63):d[i]=127
   elif d[i]!=64:d[i]|=64
 return d
def runfull(ns,ms,us,ks,margin=0,span=160,cap=15000,policy=0):
 C=Counter();start=time.time()
 for n in ns:
  for m in ms:
   for u in us:
    for k in ks:
     L=low(k) if type(k)==str else nested(k,dense=1)
     z=addmirror(n,plan(n,m,u,L,margin,span),policy)
     C[solve(n,z,('full',n,m,u,k,margin,span,policy),cap)]+=1
  print(n,C,round(time.time()-start,2),flush=True)
if __name__=='__main__':runfull(range(1780,1792),range(531,546,2),[2],['c',39],0,160,5000,0)
