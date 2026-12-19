import ctypes as c,sys,time,random,math
from array import array
from inspect_bases import *
from collections import Counter
from pysat.solvers import Solver
lib=c.CDLL('./lazyfull.so')
buf=(c.c_int*12_000_000)()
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
  for _ in range(24):
   solver.conf_budget(maxc)
   ok=solver.solve_limited()
   if not ok:
    if ok is None:return 'timeout'
    return 'unsat'
   m=set(solver.get_model())
   def col(i):
    if d[i].bit_count()==1:return d[i].bit_length()-1
    return next(x for x in range(7)if d[i]>>x&1 and 7*i+x in m)
   S=[9]+[col(i) for i in range(1,N)]
   G=[0]*7; missed=0
   for i in range(1,N):G[S[i]]|=1<<i
   for i in range(1,N//2+1):
    x=S[i]
    bits=G[x]&(G[x]>>i)&(-1<<i)
    while bits:
     dp=bits&-bits
     j=dp.bit_length()-1;bits-=dp
     assert d[i].bit_count()>1 and d[j].bit_count()>1 and d[i+j].bit_count()>1
     solver.add_clause([-i*7-x,-j*7-x,-(i+j)*7-x])
     missed+=1
   if not missed:output(S[1:],info)
  return 'limit'
