import FiveRootMachine

/-! # Soundness of rooted branching and coverage -/

namespace FranklFive.M
open Finset

structure Framed (t : Frame) (H : Finset ℕ) : Prop where
  board : Board t.s H
  adm : ∀ y ∈ H, t.s.compat y = true
  common : t.r ∈ H
  root : ∀ y ∈ H, subset t.r y = true
  lost : ∀ y ∈ H, subset y t.b = true
  occurs : ∀ i < t.s.d, t.b.testBit i = true → ∃ y ∈ H, y.testBit i = true
  small : t.b < bit t.s.d
  possible : t.s.compat t.b = true
  priv : t.a ≤ t.s.k
  inside : subset t.a t.r = true
  divisor : t.c = 1 ∨ (t.c = 3 ∧ t.a = 0 ∧ t.s.count t.b ≠ 5)

namespace Framed
variable {t : Frame} {H : Finset ℕ} {l u : ℕ} {Q : Prop}

lemma viable (fr : Framed t H) (v : View H l u) : t.edgeCase l u = false := by
  rw [Frame.edgeCase,v.sub]
  simp only [Bool.not_true,Bool.false_or,←Bool.not_eq_true,someIdx_iff,Bool.and_eq_true,beq_iff_eq]
  rintro ⟨i,hi,hb,e⟩
  obtain ⟨y,hy,yi⟩ := fr.occurs i (mem_range.mp hi) hb
  have ax := Shape.axis_iff.mpr ⟨fr.board.limit _ hy,yi⟩
  exact test_ne_zero (show (u &&& t.s.axis i).testBit y = true by
    rw [Nat.testBit_and,v.maybe _ hy,ax];rfl) e

lemma initial (fr : Framed t H) : View H (bit t.r) t.domain := by
  refine ⟨?_,?_⟩
  · intro y e
    rw [bit_iff] at e
    exact e ▸ fr.common
  intro y hy
  rw [Frame.domain,stamp_iff]
  refine ⟨y,mem_range.mpr (fr.board.limit _ hy),?_⟩
  simp [fr.adm _ hy,fr.root _ hy,fr.lost _ hy,bit_iff]

lemma by_run (fr : Framed t H)
    (ok : ∀ narrow l u, View H l u → t.test narrow l u = true → Q)
    (fuel tree : ℕ) (v : View H l u) (pass : t.run fuel tree l u = true) : Q := by
  induction fuel generalizing l u tree with
  | zero => simp [Frame.run] at pass
  | succ fuel ih =>
    rw [Frame.run] at pass
    split at pass
    · rw [fr.viable v,Bool.false_or] at pass
      exact ok _ _ _ v pass
    rw [Bool.and_eq_true] at pass
    by_cases h : splitY tree ∈ H
    · exact ih _ (View.grow fr.board v h) pass.1
    exact ih _ (v.shrink h) pass.2

lemma certified (fr : Framed t H) {plan : ℕ → ℕ} (pass : t.s.verify plan = true) :
    t.go plan = true := by
  rw [Shape.verify,allIdx_iff] at pass
  have hv := pass _ (mem_range.mpr (fr.board.limit _ fr.common))
  have p : (t.r != 0 && t.s.compat t.r) = true :=
    by rw [Bool.and_eq_true,bne_iff_ne]; exact ⟨fr.board.pos _ fr.common,fr.adm _ fr.common⟩
  rw [if_pos p,allIdx_iff] at hv
  have hb := hv _ (mem_range.mpr fr.small)
  rw [fr.lost _ fr.common,fr.possible,Bool.true_and,if_pos rfl,allIdx_iff] at hb
  have ha := hb _ (mem_range.mpr (Nat.lt_succ_of_le fr.priv))
  rw [if_pos fr.inside,Bool.and_eq_true] at ha
  rcases fr.divisor with e|⟨e,na,nb⟩
  · have eq : (⟨t.s,t.a,t.r,t.b,1⟩ : Frame) = t := by rw [←e]
    exact eq ▸ ha.1
  have eq : (⟨t.s,t.a,t.r,t.b,3⟩ : Frame) = t := by rw [←e]
  have h := ha.2
  rw [eq,Bool.or_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at h
  exact h.resolve_left fun a => a.elim (fun x => x na) nb

theorem apply (fr : Framed t H) (cert : ∃ plan, t.s.verify plan = true)
    (ok : ∀ narrow l u, View H l u → t.test narrow l u = true → Q) : Q := by
  obtain ⟨plan,h⟩ := cert
  exact fr.by_run ok 33 (plan t.key) fr.initial (fr.certified h)

end Framed
end FranklFive.M
#print axioms FranklFive.M.Framed.apply
