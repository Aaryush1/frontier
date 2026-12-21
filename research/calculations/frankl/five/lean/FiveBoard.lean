import FiveBits

/-!
# Soundness of branching over nonempty deficits

A search state records mandatory rows and possible rows. A positive
branch propagates intersections with mandatory rows, the negative
branch rules out the chosen row. The certificate need not be trusted.
The induction below works for every natural number offered as a
certificate, including malformed ones.
-/

namespace FranklFive.M
open Finset

structure Board (s : Shape) (H : Finset ℕ) : Prop where
  limit : ∀ y ∈ H, y < bit s.d
  pos : ∀ y ∈ H, y ≠ 0
  meet : ∀ y ∈ H, ∀ z ∈ H, y &&& z ≠ 0 → y &&& z ∈ H

structure View (H : Finset ℕ) (l u : ℕ) : Prop where
  yes : ∀ y, l.testBit y = true → y ∈ H
  maybe : ∀ y ∈ H, u.testBit y = true

def EmptyCommon (s : Shape) (H : Finset ℕ) := ∀ i < s.d, ∃ y ∈ H, y.testBit i = false

variable {s : Shape} {H : Finset ℕ} {l u y z : ℕ} {Q : Prop}

lemma View.sub (v : View H l u) : subset l u = true :=
  sub_iff.mpr fun i h => v.maybe _ (v.yes i h)

lemma View.nop (b : Board s H) (v : View H l u) : l.testBit 0 = false := by
  rw [←Bool.not_eq_true]
  exact fun e => b.pos _ (v.yes _ e) rfl

lemma View.grow (b : Board s H) (v : View H l u) (hy : y ∈ H) :
    View H (s.meet l y) u := by
  refine ⟨?_,v.maybe⟩
  intro z hz
  rw [Shape.meet,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,
    bit_iff,stamp_iff] at hz
  rcases hz with (e|rfl)|⟨i,_,hi⟩
  · exact v.yes _ e
  · exact hy
  split at hi
  · rename_i h
    rw [Bool.and_eq_true,bne_iff_ne] at h
    rw [bit_iff] at hi
    rw [←hi]
    exact b.meet i (v.yes _ h.1) _ hy h.2
  simp at hi

lemma View.shrink (v : View H l u) (ny : y ∉ H) : View H l (u ^^^ bit y) := by
  refine ⟨v.yes,?_⟩
  intro z hz
  have ne : y ≠ z := fun e => ny (e ▸ hz)
  have h : (bit y).testBit z = false := by simp [←Bool.not_eq_true,bit_iff,ne]
  rw [Nat.testBit_xor,h,Bool.xor_false]
  exact v.maybe _ hz

lemma View.free (b : Board s H) (nr : EmptyCommon s H) (v : View H l u) :
    s.edgeCase l u = false := by
  rw [Shape.edgeCase,v.sub]
  simp only [Bool.not_true,Bool.false_or,←Bool.not_eq_true,someIdx_iff,beq_iff_eq]
  rintro ⟨i,hi,e⟩
  obtain ⟨z,hz,nz⟩ := nr i (mem_range.mp hi)
  have hz' := Shape.noneAt_iff.mpr ⟨b.limit _ hz,b.pos _ hz,nz⟩
  exact test_ne_zero (show (u &&& s.noneAt i).testBit z = true by
    rw [Nat.testBit_and,v.maybe _ hz,hz'];rfl) e

lemma Board.by_run (b : Board s H) (nr : EmptyCommon s H)
    (ok : ∀ l u, View H l u → s.test l u = true → Q)
    (fuel proof : ℕ) (v : View H l u) (pass : s.run fuel proof l u = true) : Q := by
  induction fuel generalizing l u proof with
  | zero => simp [Shape.run] at pass
  | succ fuel ih =>
    rw [Shape.run] at pass
    split at pass
    · rw [View.free b nr v,Bool.false_or] at pass
      exact ok _ _ v pass
    rw [Bool.and_eq_true] at pass
    by_cases h : splitY proof ∈ H
    · exact ih _ (View.grow b v h) pass.1
    exact ih _ (v.shrink h) pass.2

lemma Board.initial (b : Board s H) (comp : ∀ y ∈ H, s.compat y = true) :
    View H 0 s.full :=
  ⟨by simp,fun y hy => Shape.full_iff.mpr ⟨b.limit _ hy,b.pos _ hy,comp _ hy⟩⟩

end FranklFive.M
#print axioms FranklFive.M.Board.by_run
