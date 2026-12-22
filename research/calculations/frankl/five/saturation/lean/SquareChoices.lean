import SquareSort
import SquareRootBoard

/-! # The finite list of profiles covers every nonempty generator -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}


def flags (s : Shape) (b : ℕ) : Bool :=
  allIdx s.d fun i => decide (
    (b.testBit i = true → s.k ≤ i) ∧
    (s.k + 3 = s.d → s.k ≤ i → b.testBit i = true) ∧
    (s.k + s.j < i → b.testBit i = true → b.testBit (i - 1) = true))

def Good (v : Tile) : Prop :=
  RootedChecked v ∧ (v.own = 0 → RootlessChecked v)

def Choices : Prop :=
  ∀ (s : Shape) (b a : ℕ), s.tested → b < bit s.d → a ≤ s.k → flags s b = true →
    ∃ u, Good ⟨s,b,a,u⟩

lemma sorted_flags (gx : x ∈ G) (m : Match v G P x h f)
    (o : Ordered v.s x (shorts G P) f) : flags v.s v.short = true := by
  rw [flags,allIdx_iff]
  intro i hi
  obtain ⟨p,px,rfl⟩ := m.lab.onto (mem_range.mp hi)
  rw [decide_eq_true_eq]
  have iff' : v.s.k ≤ f p ↔ p ∈ P := by rw [←not_lt,m.low px,not_not]
  refine ⟨fun e => iff'.mpr ((m.fast px).mp e).1,?_,?_⟩
  · intro e ge
    have cp : (x ∩ P).card = 3 := by
      have hc := card_sdiff_add_card_inter x P
      rw [m.lab.d,m.lab.k] at hc
      omega
    exact (m.fast px).mpr ⟨iff'.mp ge,x,gx,px,cp⟩
  intro e hp
  obtain ⟨q,qx,hq⟩ := m.lab.onto (show f p - 1 < v.s.d by have := m.lab.lt _ px; omega)
  have qs := o _ qx _ px (by omega) (by omega) (mem_shorts.mpr ((m.fast px).mp hp))
  rw [←hq]
  exact (m.fast qx).mpr (mem_shorts.mp qs)

lemma Base.select (c : Base A G P h) (cert : Choices) (gx : x ∈ G) (ne : x.Nonempty) :
    ∃ v f, Match v G P x h f ∧ Good v := by
  have tx : x ∈ outputs A x := outputs_mem.mpr ⟨c.gen.1 gx,Subset.rfl⟩
  have ok := c.valid gx ne tx
  obtain ⟨f,lab,o⟩ := sorted_exists (shorts G P) ok
  let b := code f (x ∩ shorts G P)
  let a := code f (priv G x)
  let s := shape x (x \ P) h
  have e : Match ⟨s,b,a,0⟩ G P x h f := ⟨lab,rfl,rfl⟩
  obtain ⟨u,g⟩ := cert s b a (tested_of_valid ok) (lab.row_lt inter_subset_left)
    (lab.priv_le ok) (sorted_flags gx e o)
  exact ⟨⟨s,b,a,u⟩,f,⟨lab,rfl,rfl⟩,g⟩

end
end FranklSquare
#print axioms FranklSquare.Base.select

