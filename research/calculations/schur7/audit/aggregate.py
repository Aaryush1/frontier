"""Summarize matched runs, guarding against missing or mismatched rows."""
from pathlib import Path
from math import gcd
import json,hashlib
def rows(name):
 for line in Path(name).read_text().splitlines()[1:]:
    yield tuple(map(int,line.split()))
def insert(r):
 metrics=dict(s.split('=')for s in Path(f'screen{r}.log').read_text().splitlines()[0].split())
 metrics={k:int(v)for k,v in metrics.items()}
 assert metrics['units']==1184 and metrics['slots']==1184*1779
 assert sum(metrics.get(k,0)for k in ['tail','matching','complementary','pending'])==metrics['slots']
 pending=list(rows(f'survivors-r{r}.tsv'))
 assert len(pending)==metrics['pending']==len(set((k,p)for k,p,*_ in pending))
 which="runs" if Path(f"runs-r{r}.tsv").exists() else "insert"
 results=list(rows(f"{which}-r{r}.tsv"))
 assert [a[:3]for a in results]==pending
 assert all(b<0 or b>r for k,p,g,bad,b,n in results)
 return {**metrics,'cutoffs':sum(b<0 for k,p,g,bad,b,n in results),'nodes':sum(v[-1]for v in results)}
def pal(r,extra=False):
 expected=set()
 for P in range(1780,1787):
    seed=Path(f'seeds/{P}.txt').read_text().strip()
    assert len(seed)==P-1
    expected.update((P,k)for k in range(1,P) if gcd(k,P)==1 and (seed!=seed[::-1] or 2*k<P))
 d={(P,k):b for P,k,bc,b,n in rows(f'vector-r{r}.tsv')}
 assert set(d)==expected and all(b<0 or b>r for b in d.values())
 if extra:
    dx={(P,k):b for P,k,bc,b,n in rows(f'overlap-r{r}.tsv')}
    assert set(dx)=={key for key in d if d[key]<0}
    d.update(dx)
 return {'radius':r,'cases':len(d),'cutoffs':sum(b<0 for b in d.values())}
if __name__=='__main__':
 import argparse
 p=argparse.ArgumentParser();p.add_argument('--pal56',action='store_true');p.add_argument('--insert',type=int,nargs='+',default=[48])
 a=p.parse_args()
 print(json.dumps({'pal':[pal(48),pal(56,a.pal56)],'insert':[insert(r) for r in a.insert]},indent=2))
