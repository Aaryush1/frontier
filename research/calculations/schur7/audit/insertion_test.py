"""Exhaustive small-instance validation of both interval filters and insertion branching."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
import math,sys
grouped="--runs" in sys.argv
engine="vector.cpp" if grouped else "overlap.cpp"
branch="runs" if grouped else "insertion"
result="runs" if grouped else "insert"
m=13
solutions=[];bases=[]
def gen(a):
 i=len(a)
 if i==m and all(a[x]!=a[y] or a[x]!=a[(x+y)%m]
     for x in range(1,m) for y in range(x,m)):bases.append(a)
 if i==m+1:solutions.append(a);return
 for c in range(3):
  if all(a[x]!=c or a[i-x]!=c for x in range(1,i//2+1)):gen(a+[c])
gen([-1])
def readrows(path):
 return [[int(n) for n in line.split()] for line in path.read_text().splitlines()[1:]]
with TemporaryDirectory(dir='.')as tmp:
 d=Path(tmp).resolve()
 s=Path(engine).read_text().replace('N=1779, C=7',f'N={m}, C=3')
 s=s[:s.index('  ofstream out(')]+'  throw true;\n }\n'+s[s.index(' int lower('):]
 (d/engine).write_text(s)
 for exe in ['screen','screen2',branch]:
  s=Path(exe+'.cpp').read_text()
  s=s.replace('constexpr int M=1779;',f'constexpr int M={m};').replace('array<int,7>','array<int,3>').replace('d<7','d<3')
  s=s.replace('Solver S;S.limit=limit;', '').replace('S.init(seed,1,bad);','Solver S;S.limit=limit;S.init(seed,1,bad);')
  s=s.replace('int b=S.bound(S.bad,R+1,true);','int b;try{b=S.bound(S.bad,R+1,true);}catch(bool){b=-1;}')
  (d/(exe+'.cpp')).write_text(s)
  run(['g++','-O2','-std=c++17',exe+'.cpp','-o',exe],cwd=d,check=True)
 checks=survivors=0
 for seed in bases:
  s=''.join(map(str,seed[1:]))+'\n'
  costs={}
  for k in range(1,m):
   if math.gcd(k,m)!=1: continue
   for p in range(1,m+1):
    anchor=seed[k*min(p,m-1)%m] if grouped else 0
    z=[-1]+[anchor if i==p else seed[k*(i-(i>p))%m]for i in range(1,m+1)]
    vals=[(sum(a!=b for a,b in zip(z,y)),int(y[p]!=anchor))for y in solutions]
    costs[k,p]=(min(a-b for a,b in vals),min(a for a,b in vals))
  for r in [0,1,2,3]:
   for screen in ['screen','screen2']:
    for exe in [screen,branch]:
      run(['./'+exe,str(r)],cwd=d,check=True,input=s,text=True,capture_output=True)
    got={(k,p):b for k,p,g,c,b,n in readrows(d/f'{result}-r{r}.tsv')}
    expected={(k,p) for k,p,g in readrows(d/f'survivors-r{r}.tsv')}
    assert set(got)==expected
    for kp,(free,anchored) in costs.items():
      checks+=1
      if kp not in got:
        assert free>r,(screen,seed,r,kp,free)
      else:
        survivors+=1
        assert (got[kp]<0)==(anchored<=r+1),(screen,seed,r,kp,anchored,got[kp])
 print('PASS',dict(checks=checks,survivors=survivors,cyclic_seeds=len(bases),legal_targets=len(solutions)))
