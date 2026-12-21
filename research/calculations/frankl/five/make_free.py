"""Generate branch certificates for the seven role profiles."""
from cert import ALPHA, setup, rootless
from pathlib import Path

def parts(code):
 n=(code>>5)%262144
 return code%32, (code>>23)&((1<<n)-1),code>>(23+n)
def count(code):
 if not code:return 1
 _,a,b=parts(code)
 return 1+count(a)+count(b)
limit=1050
pieces=[]
def emit(T,l,u,code,depth=0):
 pad='  '*(depth+1)
 n=count(code)
 if n>limit:
  x,a,b=parts(code)
  l1=l|1<<x
  for z in range(1,1<<T[0]):
   if l>>z&1 and x&z:l1|=1<<(x&z)
  lo=emit(T,l1,u,a,depth+1)
  hi=emit(T,l,u^(1<<x),b,depth+1)
  return f'''{pad}by_cases e : {x} ∈ H
{pad}· have v := View.grow b v e
{lo}
{pad}· have v := v.shrink e
{hi}'''
 idx=len(pieces)
 pieces.append((n,idx,T,l,u,code))
 return f'{pad}exact b.by_run nr ok 33 proof{idx} (show View H {l} {u} from v) check{idx}'
tops=[]
for t in ALPHA:
 X,U,G,H,a,ys=setup(t)
 full=sum(1<<y for y in ys)
 tag='%d%d%d'%t;s='⟨%d,%d,%d⟩'%t
 z=emit(t,0,full,rootless(t,verbose=False))
 tops.append(f'''lemma checked{tag} {{H : Finset ℕ}} {{Q : Prop}} (b : Board {s} H)
    (nr : EmptyCommon {s} H)
    (ok : ∀ l u, View H l u → Shape.test {s} l u = true → Q)
    (v : View H 0 (Shape.full {s})) : Q := by
{z}
''')
print('pieces',[(n,i)for n,i,*_ in pieces])
groups=[[]]
for z in pieces:
 if sum(a[0]for a in groups[-1])+z[0]>1550:groups.append([])
 groups[-1].append(z)
names=[]
for j,g in enumerate(groups):
 name='FiveFreeCert%d'%j
 names.append(name)
 s='''import FiveBoard

/-! # Rootless branch certificates checked by kernel reduction -/

namespace FranklFive.M.FreeCert
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1000000
'''
 for n,i,t,l,u,code in g:
  shape='⟨%d,%d,%d⟩'%t
  s+=f'''
/-- Branch certificate with {n} nodes. -/
def proof{i} : ℕ := {hex(code)}
theorem check{i} : Shape.run {shape} 33 proof{i} {l} {u} = true := by decide +kernel
#print axioms check{i}
'''
 s+='end FranklFive.M.FreeCert\n'
 file=Path('lean',name+'.lean')
 if not file.exists() or file.read_text()!=s:file.write_text(s)
s='\n'.join('import '+n for n in ['FiveLabels']+names)+'''

/-! # Rootless branch certificates by shape -/

namespace FranklFive.M.FreeCert
'''
for z in tops:s+='\n'+z+'\n'
s+='''
theorem checked {H : Finset ℕ} {Q : Prop} {s : Shape} (tested : s.tested) (b : Board s H)
    (nr : EmptyCommon s H) (ok : ∀ l u, View H l u → s.test l u = true → Q)
    (comp : ∀ y ∈ H, s.compat y = true) : Q := by
  have v := b.initial comp
  rcases tested with rfl|rfl|rfl|rfl|rfl|rfl|rfl
'''
for t in ALPHA:s+='  · exact checked%d%d%d b nr ok v\n'%t
s+='end FranklFive.M.FreeCert\n#print axioms FranklFive.M.FreeCert.checked\n'
Path('lean/FiveFreeCert.lean').write_text(s)
