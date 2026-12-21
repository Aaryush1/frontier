import FiveBoard

/-!
# Upper bound at a leaf

A mandatory row contributes exactly its signed gain. An optional row
contributes at most its positive part. Rows ruled out contribute zero.
The same bound is used for both classes of certificates.
-/

namespace FranklFive.M
open Finset

def addRow (l u : ℕ) (G B : ℕ → ℕ) (y : ℕ) :=
  if l.testBit y then G y else if u.testBit y then G y - B y else 0

def subRow (l : ℕ) (B : ℕ → ℕ) (y : ℕ) :=
  if l.testBit y then B y else 0

lemma budget_max {s : Shape} {H : Finset ℕ} {l u : ℕ} (b : Board s H) (a : View H l u)
    (G B : ℕ → ℕ) :
    (∑ y ∈ H, ((G y : ℚ) - B y)) ≤ (plus (bit s.d) (addRow l u G B) : ℚ) -
      plus (bit s.d) (subRow l B) := by
  rw [plus_rat,plus_rat,←sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (s:=H) (by exact fun y hy => mem_range.mpr (b.limit y hy)) ?_)
  · refine sum_le_sum ?_
    intro i hi
    unfold addRow subRow
    by_cases e : l.testBit i = true
    · simp [e]
    rw [if_neg e,if_neg e,if_pos (a.maybe _ hi),Nat.cast_zero,sub_zero]
    rw [sub_le_iff_le_add]
    exact_mod_cast (by omega : G i ≤ G i - B i + B i)
  intro i _ hi
  have e : ¬ l.testBit i = true := fun e => hi (a.yes _ e)
  rw [subRow,if_neg e,Nat.cast_zero,sub_zero]
  exact Nat.cast_nonneg _

lemma budget_free {s : Shape} {H : Finset ℕ} {l u : ℕ} (b : Board s H) (a : View H l u) :
    (∑ y ∈ H, ((s.gain l y : ℚ) - s.pay l u y)) ≤
      (plus (bit s.d) (s.act l u) : ℚ) - plus (bit s.d) (s.due l u) :=
  budget_max b a (s.gain l) (s.pay l u)

end FranklFive.M
