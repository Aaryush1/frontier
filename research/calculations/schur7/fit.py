from functools import reduce
import collections
def bits(idx): return sum(1<<int(x) for x in idx)
def vals(U):
 while U:
  i=U&(-U);yield i.bit_length()-1;U-=i
def reflect(A,L):
 return bits(L-i for i in vals(A) if i<=L)
def sums(A):
 return reduce(int.__or__,(A<<i for i in vals(A)),0)
def mask(a,b):return (1<<(b+1))-(1<<a)
def inspect(data,m,L):
 A=[bits(i+1 for i,v in enumerate(data[:m-1])if v==c)for c in range(6)]
 S=list(map(sums,A))
 W=mask(m,L-2*m)
 F=[W&~(s|reflect(s,L)) for s in S]
 forced=W&~reduce(int.__or__,F)
 conflicts=0
 endpoints=set()
 for i in vals(forced):
  pairs=forced&reflect(forced,L-i)
  if pairs:
   conflicts+=pairs.bit_count()
   endpoints.add(i)
 print(m,L,'forced',forced.bit_count(),'eligible',[t.bit_count()for t in F],'bad',conflicts,len(endpoints))
 return A,S,W,F,forced
if __name__=='__main__':
 u=list(map(int,open('Ese545.txt').read().strip()))
 for m in [546,545,544,540,537,530]:
  for L in range(1780,1785):inspect(u,m,L)
