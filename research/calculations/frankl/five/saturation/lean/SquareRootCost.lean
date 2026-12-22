import SquareRoots
import SquareRow

/-! # Fixed costs and credits in rooted cells -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

variable (d : Cell A G P h w x t v f)
include d
variable {k : ℕ}
variable (r : Rooted A G x t v f k)
include r

lemma Cell.unit (px : p ∈ x) :
    ((panel v f x (rows A x t) k).unitAt (f p) : ℚ) =
      toll G P p * vtop (rows A x t) p := by
  simp only [panel,Panel.unitAt,d.m.lab.bit_row px FranklFive.M.roots_sub,
    ←root_top_iff d.valid r.ny r.nr,Nat.cast_ite,d.m.toll_eq px,vtop]
  split <;> simp

lemma Cell.gift_paid (px : p ∈ x) :
    gift A G P x t p ≤ ((panel v f x (rows A x t) k).giftAt (f p) : ℚ) := by
  rw [gift]
  split
  · rename_i h
    have hi : 1 < k := r.marked h.1
    have he : (code f (lost x (rows A x t))).testBit (f p) = false := by
      simp only [←Bool.not_eq_true,d.m.lab.inj.at_point lost_sub px,d.lost_iff px,h.2,
        not_false_eq_true]
    simp only [panel,Panel.giftAt,hi,he,and_self,if_true,d.m.mark_eq px,le_refl]
  exact Nat.cast_nonneg _

lemma Cell.deductions (px : p ∈ x) :
    ((panel v f x (rows A x t) k).deductAt (f p) : ℚ) =
      (if Seen A x t p ∧ Locked A p t then price G P p else 0) +
      if Seen A x t p ∧ p ∉ roots x (rows A x t) then bonus G P p else 0 := by
  simp only [panel,Panel.deductAt,Bool.and_eq_true,d.m.lab.inj.at_point lost_sub px,
    bne_iff_ne,ne_eq,d.m.lab.bit_row px FranklFive.M.roots_sub,←root_top_iff d.valid r.ny r.nr,
    Bool.not_eq_true',←Bool.not_eq_true,d.m.lab.inj.at_point FranklFive.M.roots_sub px,
    d.lost_iff px,row_top px d.ht,Locked,d.xt px,true_and,
    Nat.cast_ite,Nat.cast_add,Nat.cast_zero,d.m.mark_eq px,d.m.price_eq px]

lemma Cell.raw_bound (px : p ∈ x) (seen : Seen A x t p) :
    raw A G P w t p - rebate A G P t p ≤
      charge A w t p + (limit P p : ℚ) * ((panel v f x (rows A x t) k).unitAt (f p) : ℚ) -
        (panel v f x (rows A x t) k).deductAt (f p) := by
  have e : (if p ∉ roots x (rows A x t) then bonus G P p else 0) ≤ rebate A G P t p := by
    split
    · rename_i pr
      rw [rebate,if_pos (d.optional r ((d.lost_iff px).mpr seen) pr)]
    exact rebate_nonneg _ _ _ _ _
  rw [raw,d.unit r px,d.deductions r px,point_top px d.ht]
  simp only [seen,true_and]
  linarith only [e]

lemma Cell.root_share (px : p ∈ x) :
    (k : ℚ) * share A G P w x t p ≤
      charge A w t p + (limit P p : ℚ) * ((panel v f x (rows A x t) k).unitAt (f p) : ℚ) -
        (panel v f x (rows A x t) k).deductAt (f p) := by
  by_cases seen : Seen A x t p
  · have low : (k : ℚ) ≤ (fans A G t p).card := by exact_mod_cast r.lower _ px seen
    have pos : (0 : ℚ) < (fans A G t p).card := by exact_mod_cast fan_pos d.gx px d.xt seen
    have h := d.raw_bound r px seen
    rw [share,if_pos seen]
    by_cases np : (Proper (rows A x t) x).Nonempty
    · rw [r.exact np _ px seen,mul_div_cancel₀ _ pos.ne']
      exact h
    have pl := (d.lost_iff px).mpr seen
    have top := bare_root_top d.valid r.ny r.nr np pl
    have he := (root_top_iff d.valid r.ny r.nr).mp top
    have nd : ¬Locked A p t := fun e => e.2 ((row_top px d.ht).mp top)
    have none : Inputs A p t = ∅ := by
      rw [←card_eq_zero,←row_degree d.base d.gx px d.ht,root_count d.valid r.ny r.nr]
      simp [not_nonempty_iff_eq_empty.mp np]
    have nn : 0 ≤ charge A w t p + (limit P p : ℚ) *
        ((panel v f x (rows A x t) k).unitAt (f p) : ℚ) -
        (panel v f x (rows A x t) k).deductAt (f p) := by
      rw [charge,none,sum_empty,d.deductions r px]
      simp [nd,he]
      positivity
    rw [←mul_div_assoc,div_le_iff₀ pos,mul_comm (k : ℚ)]
    exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_left low nn)
  have emp : Inputs A p t = ∅ := eq_empty_of_forall_notMem fun _ hs =>
    seen (sees_input d.base.uc (d.base.gen.1 d.gx) d.xt px hs)
  rw [share,if_neg seen,mul_zero,d.deductions r px,charge,emp,sum_empty]
  simp [seen]
  positivity

end
end FranklSquare
#print axioms FranklSquare.Cell.root_share

