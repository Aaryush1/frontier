"""Emit the split rootless search certificates from branches.py."""
from branches import profiles, Chart
from pathlib import Path
def tile(prof):
 f=Chart(prof)
 dig=sum(f.alpha[p]<<(5*i)for i,p in enumerate(f.pts))
 d,k,j,s,h=prof
 return f'⟨⟨{d},{k},{j}⟩,{s},{h},{dig}⟩'
def parts(code):
 n=(code>>5)%262144
 return code%32,(code>>23)&((1<<n)-1),code>>(23+n)
def count(code):
 if code%32==0:return 1
 _,a,b=parts(code)
 return 1+count(a)+count(b)
pieces=[]
def emit(T,l,u,code,depth=0):
 pad='  '*(depth+1)
 n=count(code)
 if n>1100:
  x,a,b=parts(code);l1=l|1<<x
  for z in range(1,1<<T[0]):
   if l>>z&1 and x&z:l1|=1<<(x&z)
  lo=emit(T,l1,u,a,depth+1);hi=emit(T,l,u^(1<<x),b,depth+1)
  return f'''{pad}by_cases e : {x} ∈ H
{pad}· have v := View.grow c.board v e
{lo}
{pad}· have v := v.shrink e
{hi}'''
 idx=len(pieces)
 pieces.append((n,idx,T,l,u,code))
 return f'{pad}exact c.by_run 33 proof{idx} (show View H {l} {u} from v) check{idx}'
def write(name,s):
 file=Path('lean',name+'.lean')
 if not file.exists() or file.read_text()!=s:file.write_text(s)
if __name__=='__main__':
 tops=[]
 for idx,prof in enumerate(profiles()):
  f=Chart(prof);s=tile(prof)
  c,code=f.branch(1)
  z=emit(prof,0,f.all,code)
  tops.append(f'''theorem checked{idx} : RootlessChecked {s} := by
  intro H Q c
  have v := c.board.initial c.adm
{z}
''')
 groups=[[]]
 for z in pieces:
  if sum(a[0]for a in groups[-1])+z[0]>2200:groups.append([])
  groups[-1].append(z)
 names=[]
 for j,g in enumerate(groups):
  name='SquareNum%02d'%j;names.append(name)
  src='''import SquareRun

/-! # Rootless branch certificates checked by kernel reduction -/

namespace FranklSquare.Num
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1000000
'''
  for n,i,t,l,u,code in g:
   src+=f'''
/-- Branch certificate with {n} nodes. -/
def proof{i} : ℕ := {hex(code)}
theorem check{i} : Tile.run {tile(t)} 33 proof{i} {l} {u} = true := by decide +kernel
#print axioms check{i}
'''
  write(name,src+'end FranklSquare.Num\n')
  print(name,sum(z[0]for z in g),len(g))
 src='\n'.join('import '+n for n in ['SquareBoard']+names)+'''

/-! # Rootless certificates by profile -/

namespace FranklSquare.Num
open FranklFive.M
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1000000
'''+'\n'.join(tops)+'end FranklSquare.Num\n#print axioms FranklSquare.Num.checked22\n'
 write('SquareFreeCert',src)
 print(len(names),len(pieces))
