import SquarePanel
import SquareRole

/-! # Coverage of all possible rooted panels and their search branches -/

namespace FranklSquare
open Finset FranklFive.M

structure Limits (t : Panel) : Prop where
  pos : 1 ≤ t.c
  high : t.c ≤ 4
  own : t.v.own ≠ 0 → t.c = 1
  full : t.v.s.count t.b = 5 → t.c = 1

namespace Panel
variable {t : Panel} {H : Finset ℕ} {l u : ℕ} {Q : Prop}

lemma by_run (fr : Framed t.frame H)
    (ok : ∀ narrow l u, View H l u → t.test narrow l u = true → Q)
    (fuel tree : ℕ) (v : View H l u) (pass : t.run fuel tree l u = true) : Q := by
  induction fuel generalizing l u tree with
  | zero => simp [Panel.run] at pass
  | succ fuel ih =>
    rw [Panel.run] at pass
    split at pass
    · rw [fr.viable v,Bool.false_or] at pass
      exact ok _ _ _ v pass
    rw [Bool.and_eq_true] at pass
    by_cases h : splitY tree ∈ H
    · exact ih _ (View.grow fr.board v h) pass.1
    exact ih _ (v.shrink h) pass.2

lemma certified (fr : Framed t.frame H) (limits : Limits t)
    {plan : ℕ → ℕ} (pass : t.v.verify plan = true) : t.go plan = true := by
  rw [Tile.verify,Bool.and_eq_true,allIdx_iff] at pass
  have hv := pass.2 t.r (mem_range.mpr (fr.board.limit _ fr.common))
  have p : (t.r != 0 && t.v.s.compat t.r && subset t.v.own t.r) = true := by
    rw [Bool.and_eq_true,Bool.and_eq_true,bne_iff_ne]
    exact ⟨⟨fr.board.pos _ fr.common,fr.adm _ fr.common⟩,fr.inside⟩
  rw [if_pos p,allIdx_iff] at hv
  have hb := hv t.b (mem_range.mpr fr.small)
  have b : (subset t.r t.b && t.v.s.compat t.b) = true := by
    rw [Bool.and_eq_true]
    exact ⟨fr.lost _ fr.common,fr.possible⟩
  rw [if_pos b,Bool.and_eq_true] at hb
  by_cases e : t.c = 1
  · have eq : (⟨t.v,t.r,t.b,1⟩ : Panel) = t := by rw [←e]
    exact eq ▸ hb.1
  have h := hb.2
  rw [Bool.or_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,Bool.and_eq_true,Bool.and_eq_true] at h
  have h' := h.resolve_left fun bad => bad.elim (fun ne => e (limits.own ne)) (fun he => e (limits.full he))
  have lo := limits.pos
  have hi := limits.high
  rcases (show t.c = 2 ∨ t.c = 3 ∨ t.c = 4 by omega) with e2|e3|e4
  · have eq : (⟨t.v,t.r,t.b,2⟩ : Panel) = t := by rw [←e2]
    exact eq ▸ h'.1.1
  · have eq : (⟨t.v,t.r,t.b,3⟩ : Panel) = t := by rw [←e3]
    exact eq ▸ h'.1.2
  have eq : (⟨t.v,t.r,t.b,4⟩ : Panel) = t := by rw [←e4]
  exact eq ▸ h'.2

theorem apply (fr : Framed t.frame H) (limits : Limits t) (cert : RootedChecked t.v)
    (ok : ∀ narrow l u, View H l u → t.test narrow l u = true → Q) : Q := by
  obtain ⟨plan,h⟩ := cert
  exact by_run fr ok 33 (plan t.key) fr.initial (certified fr limits h)

end Panel
end FranklSquare
#print axioms FranklSquare.Panel.apply
