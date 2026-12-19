"""Check rerun coverage accounting. Exclusions are local computational results."""
from pathlib import Path
from collections import Counter
import hashlib,json,math
def rows(path):
 b={}
 for row in Path(path).read_text().splitlines()[1:]:
  p,k,e,r,n=map(int,row.split())
  assert (p,k)not in b
  b[p,k]=(e,r,n)
 return b
v=rows('vector-r44.tsv')
l=rows('vector-retry-r44.tsv')
assert set(l)=={x for x in v if v[x][1]<0}
v.update(l)
cnt=Counter();nb=0
for p in range(1787,1887):
 c=json.load(open('v%d.json'%p))['colors']
 assert len(c)==p-1
 assert ''.join(map(str,c))==Path('seeds/%d.txt'%p).read_text()
 for k in range(1,p):
  if c==c[::-1] and k*2>=p:break
  if math.gcd(k,p)!=1:continue
  nb+=1
  e,r,n=v[p,k]
  assert r>44 and n>0
  cnt[e]+=1
assert len(v)==nb
print('total',len(v),'retries',len(l),'conflicts',dict(cnt),'minimum bound',min(q[1]for q in v.values()))
