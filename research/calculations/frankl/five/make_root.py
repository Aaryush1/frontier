"""Generate the rooted certificates for the seven role profiles."""
from cert import ALPHA, atoms, setup, Counter
from pathlib import Path

def rooted(typ,verbose=False,private=True):
 X,U,G,H,alpha,all=setup(typ)
 P=X^U
 bit=lambda y:1<<y
 among=lambda F,y:F>>y&1
 full=sum(map(bit,all))
 sm=sum(map(alpha,atoms(X)))
 vis={p:sum(bit(y)for y in all if p&y) for p in atoms(X)}
 count=Counter();leaves={}
 for D in ([0,*atoms(U)]if private else [0]):
  for R in all:
   if R&D!=D:continue
   for B in all:
    if B&R!=R:continue
    for c in ([1]if D or B.bit_count()==5 else [1,3]):
     stat=(D,R,B,c);count['cases']+=1
     n=R.bit_count();a=B.bit_count()
     h=int(n==1);hi=int(h and R&P==R)
     cap=(1<<max(0,4-n))-h if B.bit_count()==5 else 999
     unit=1560*c
     weight=1020*(R&P).bit_count()+540*(R&U&~D).bit_count()
     extra=540*(R&U&~D).bit_count()
     cost=6240*hi-2040*((B&P).bit_count()-hi)-1080*((B&U&~D).bit_count()-int(h and R&U and not D))
     base=cost-h*weight-(0 if D else c*sm)-unit*hi
     labels=[y for y in all if y&R==R and y&B==y]
     incl=sum(bit(y)for y in labels)
     money={y:weight+(0 if D else c*(2*sum(alpha(p)for p in atoms(y))-sm)) for y in labels}
     adj={y:sum(bit(y^p)for p in atoms(P)if y^p)&incl for y in labels}
     def rec(L,U0,depth):
      count['nodes']+=1;count['depth']=max(count['depth'],depth)
      if L&~U0:return 0
      if any(not (U0&vis[p]) for p in atoms(B)):return 0
      vals=[base+extra*cap,base-h*extra];best=(-1,0)
      for y in labels:
       if not among(U0,y):continue
       known=among(L,y)
       v=money[y]-unit*(adj[y]&L&((bit(y)-1)if known else full)).bit_count()
       for i in range(2):
        if known or v+i*extra>0:vals[i]+=v+i*extra
       if not known:best=max(best,(max(1,v),y))
      if vals[1]<=0:return 0
      if vals[0]<=0 and a==5:return 32
      if best[0]<0:
       print('fail',typ,stat,vals,[y for y in labels if among(L,y)]);raise ValueError
      x=best[1]
      L1=L|bit(x)
      for y in labels:
       if among(L,y):L1|=bit(x&y)
      left=rec(L1,U0,depth+1);right=rec(L,U0^bit(x),depth+1)
      shift=left.bit_length();assert shift<262144
      return x|(shift<<5)|((left|(right<<shift))<<23)
     tree=rec(bit(R),incl,0)
     if tree:
      key=D*2048+R*64+B*2+c//2
      assert key not in leaves
      leaves[key]=tree
 print(typ,count,len(leaves))
 return leaves
def plan(z):
 if not z:return '0'
 if len(z)==1:return '(if key = %d then %s else 0)'%(z[0][0],hex(z[0][1]))
 i=len(z)//2
 return '(if key < %d then %s else %s)'%(z[i][0],plan(z[:i]),plan(z[i:]))
names=[]
for typ in ALPHA:
 tag='%d%d%d'%typ
 module='FiveRootCert'+tag
 names.append(module)
 shape='⟨%d,%d,%d⟩'%typ
 certs=rooted(typ)
 lookup=plan(sorted(certs.items()))
 source=f"""import FiveRootMachine

/-! # Rooted certificates for shape {tag} -/
namespace FranklFive.M.RootCert
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1000000

def plan{tag} (key : ℕ) : ℕ :=
  {lookup}
theorem check{tag} : Shape.verify {shape} plan{tag} = true := by decide +kernel
#print axioms check{tag}
end FranklFive.M.RootCert
"""
 dest=Path('lean',module+'.lean')
 if not dest.exists() or dest.read_text()!=source:dest.write_text(source)
src='\n'.join('import '+m for m in ['FiveLabels']+names)+"""

/-! # Rooted checks across all shapes -/
namespace FranklFive.M.RootCert

theorem checked {s : Shape} (tested : s.tested) : ∃ plan, s.verify plan = true := by
  rcases tested with rfl|rfl|rfl|rfl|rfl|rfl|rfl
"""
for typ in ALPHA:
 tag='%d%d%d'%typ
 src+=f'  · exact ⟨_,check{tag}⟩\n'
src+='end FranklFive.M.RootCert\n#print axioms FranklFive.M.RootCert.checked\n'
Path('lean/FiveRootCert.lean').write_text(src)
