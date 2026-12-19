import math
from collections import defaultdict
bases={k:[9]+list(map(int,''.join(open(k+'.txt').read().split()))) for k in ['7-lower-1778','8-lower-5845','6-lower-545','6-lower-538']}
bases['6-lower-536']=bases['7-lower-1778'][:537]
def conflicts(c,n):
 return [(i,j,i+j,c[i]) for i in range(1,n)for j in range(i,n-i) if c[i]==c[j]==c[i+j]]
def symmetry_bad(c,n):
 return [(i,j,n-i-j,c[i])for i in range(1,n)for j in range(i,(n-i)//2+1)if c[i]==c[j]==c[n-i-j]]
def asbit(c):
 A=[0]*6
 for i,col in enumerate(c[1:],1):A[col]|=1<<i
 return A
def bitops(c):
 A=asbit(c);B=[0]*6;W=[0]*6
 for i,col in enumerate(c[1:],1):
  B[col]|=A[col]<<i
  W[col]|= A[col]>>i
 return A,B,W
def forced(c,N):
 A,B,W=bitops(c);M=len(c)
 return [(i,[t for t in range(6)if not ((B[t]>>i)|(B[t]>>(N-i))|(A[t]>>(N-2*i)) if 2*i<=N else 1)&1])for i in range(M,N-2*M+1)]
def dead(L,N):
 d={x for x,C in L if not C}
 return [(x,y,N-x-y)for x in d for y in d if x<=y<=N-x-y and N-x-y in d]
if __name__=='__main__':
 for k,c in sorted(bases.items()):
  if k[0]>'6':continue
  print(k,'conf',len(conflicts(c,len(c))),symmetry_bad(c,len(c))[:10])
  L=forced(c,1780);print('forced',sum(not C for x,C in L),len(L),'dead',len(dead(L,1780)),dead(L,1780)[:8])
 print('545 asymmetric',[(i,bases['6-lower-545'][i],bases['6-lower-545'][-i]) for i in range(1,546)if bases['6-lower-545'][i]!=bases['6-lower-545'][-i]])
