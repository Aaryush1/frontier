"""Cover all labeled generators and instantiate the finite certificates."""
from branches import profiles
from make_free5 import tile, write
from pathlib import Path
ps=[*profiles(),*profiles(True)]
shapes=[(3,0,0),(4,0,0),(5,0,0),(4,1,1),(5,1,1),(5,2,1),(5,2,2)]
pre='''import SquareChoices

/-! # Coverage of all sorted short flags and private flags -/

namespace FranklSquare
open FranklFive.M
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

inductive Listed : Tile → Prop
'''
for i,p in enumerate(ps):pre+=f'  | tile{i} : Listed {tile(p)}\n'

post='''
theorem covers (s : Shape) (b a : ℕ) (tested : s.tested)
    (hb : b < bit s.d) (ha : a ≤ s.k) (hf : flags s b = true) :
    ∃ u, Listed ⟨s,b,a,u⟩ := by
  rcases tested with rfl|rfl|rfl|rfl|rfl|rfl|rfl
'''
for t in shapes:
 d,k,j=t
 shape='⟨%d,%d,%d⟩'%t
 group=[(i,p) for i,p in enumerate(ps)if p[:3]==t]
 def rows(s):
  return ' ∨\n      '.join(f'(b{s} = {p[3]} ∧ a{s} = {p[4]})'for i,p in group)
 tag='%d%d%d'%t
 pre+=f'''
theorem cover{tag} : ∀ (b : Fin {2**d}) (a : Fin {k+1}), flags {shape} b.val = true →
      {rows('.val')} := by decide +kernel
'''
 post+=f'''  · have h := cover{tag} ⟨b,hb⟩ ⟨a,Nat.lt_succ_of_le ha⟩ hf
    change {rows('')} at h
    rcases h with {'|'.join(['⟨rfl,rfl⟩']*len(group))}
'''
 for i,p in group:post+=f'    · exact ⟨_,Listed.tile{i}⟩\n'
write('SquareCatalog',pre+post+'\nend FranklSquare\n#print axioms FranklSquare.covers\n')
src='import SquareCatalog\nimport SquareFreeCert\nimport SquareBridge\n'
src+=''.join('import '+f.stem+'\n' for f in sorted(Path('lean').glob('SquareProof*.lean')))
src+='''
/-!
# The union-closed sets conjecture for generator size and multiplicity at most five

No restrictions on the family size or the size of the union are made.
Both bounds are imposed only on a generating subfamily.
-/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklFive

theorem checked {v : Tile} (e : Listed v) : Good v := by
  cases e with
'''
for i,p in enumerate(ps):
 last=f'fun _ => Num.checked{i}' if not p[4] else 'by intro h; contradiction'
 src+=f'  | tile{i} => exact ⟨⟨_,RootNum.check{i}⟩,{last}⟩\n'
src+='''
theorem choices : Choices := by
  intro s b a hs hb ha hf
  obtain ⟨u,hu⟩ := covers s b a hs hb ha hf
  exact ⟨u,checked hu⟩

theorem five_five_half {n : Type*} [DecidableEq n] [Nonempty n]
    {A G : Finset (Finset n)} (hne : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (small : SizeBound G 5) (mult : Multiplicity G 5) :
    ∃ i, (1 / 2 : ℚ) * A.card ≤ (A.filter (i ∈ ·)).card :=
  by_choices choices hne uc gen small mult

end FranklSquare
#print axioms FranklSquare.five_five_half
'''
write('SquareFinal',src)
