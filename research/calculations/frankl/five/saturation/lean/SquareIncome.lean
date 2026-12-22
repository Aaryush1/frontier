import SquareFixed

/-! # Exact pointwise receipts and deductions -/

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

lemma Cell.fees (a : View (codes f (rows A x t)) l l) (px : p ∈ x) :
    charge A w t p ≤ (v.fees l (f p) : ℚ) := by
  have h := full_rows (d.m.lab.board d.valid) a
    (fun y => if eligible l y (f p) then 2 * v.offer y (f p) else 0)
  rw [d.m.lab.sum_rows d.valid] at h
  rw [Tile.fees]
  refine (d.paid px a).trans_eq ?_
  convert h.symm using 1
  · rw [mul_sum]
    exact sum_congr rfl fun y _ => by
      by_cases j : eligible l (code f y) (f p) = true <;> simp [bid,j]
  simp [ite_and]

lemma Cell.receive (a : View (codes f (rows A x t)) l l) (px : p ∈ x) :
    charge A w t p + (limit P p : ℚ) * toll G P p * cellCost A p t ≤
      (v.receive l (f p) : ℚ) := by
  rw [Tile.receive,Nat.cast_add]
  refine add_le_add (d.fees a px) ?_
  simp only [Nat.cast_ite,d.exact_top a px,d.m.top_eq px,Nat.cast_zero,cellCost,d.xt px,true_and]
  split <;> simp

lemma Cell.debit (a : View (codes f (rows A x t)) l l) (px : p ∈ x)
    (seen : Seen A x t p) :
    (v.lock l (f p) : ℚ) ≤
      (if Locked A p t then price G P p else 0) + rebate A G P t p := by
  rw [Tile.lock,Nat.cast_add]
  refine add_le_add ?_ ?_
  · have ne := (d.exact_seen a px).mpr seen
    simp only [Nat.cast_ite,Nat.cast_zero,Bool.and_eq_true,bne_iff_ne,true_and,d.m.price_eq px,
      ←Bool.not_eq_true,Bool.not_eq_true',d.exact_top a px,Locked,d.xt px]
    by_cases e : t.erase p ∈ A <;> simp [ne,e]
  split
  · rename_i e
    rw [d.m.mark_eq px,rebate,if_pos (d.exact_optional a px e)]
  rw [Nat.cast_zero]
  exact rebate_nonneg _ _ _ _ _

lemma Cell.income (a : View (codes f (rows A x t)) l l)
    (px : p ∈ x) (seen : Seen A x t p) :
    raw A G P w t p - rebate A G P t p ≤
      (v.receive l (f p) : ℚ) - v.lock l (f p) := by
  rw [raw]
  linarith only [d.receive a px,d.debit a px seen]

lemma Cell.force_zero (a : View (codes f (rows A x t)) l l)
    (px : p ∈ x) (ns : ¬Seen A x t p) : v.lock l (f p) = 0 := by
  have eq : l &&& v.s.axis (f p) = 0 :=
    by_contra fun ne => ns ((d.exact_seen a px).mp ne)
  have no : v.touched l (f p) ≠ true := by
    intro e
    obtain ⟨_,_,hi⟩ := d.exact_touch a px e
    exact ns ((row_seen (d.xt px)).mpr (hit_seen hi))
  simp [Tile.lock,eq,Tile.optional,no]

omit d in
lemma income_source (pos : 0 < raw A G P w t p - rebate A G P t p) :
    Source A t p := by
  by_contra h
  have emp : Inputs A p t = ∅ := not_nonempty_iff_eq_empty.mp fun e => h (.inl e)
  have no : t.erase p ∉ A := fun e => h (.inr e)
  rw [raw,charge,emp,sum_empty,cellCost,if_neg (show ¬(p ∈ t ∧ t.erase p ∈ A) from fun e => no e.2),mul_zero,add_zero] at pos
  split at pos <;> linarith only [pos,price_nonneg G P p,rebate_nonneg A G P t p]

end
end FranklSquare
#print axioms FranklSquare.Cell.income
#print axioms FranklSquare.Cell.force_zero

