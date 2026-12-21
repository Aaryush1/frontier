import MaskDecimal

/-!
# Concrete consequences of a masked entropy bound at 4003 / 10000

Each threshold uses the general criterion in MaskDecimal.lean with an exactly
checked rational upper bound on log((t+1)/t). To keep that upper bound close,
split the ratio into three copies of u and a smaller residual r. Apply
y ≤ sinh y with y = log u and y = log r.
-/

open Finset Real FranklTrace UnionClosed

namespace FranklMask

private lemma log_cap {x : ℝ} (hx : 1 ≤ x) :
    log x ≤ (x - x⁻¹)/2 := by
  have h := self_le_sinh_iff.mpr (log_nonneg hx)
  rwa [sinh_eq, exp_neg, exp_log (lt_of_lt_of_le zero_lt_one hx)] at h

private lemma log_split {x U : ℝ} (u : ℝ) (hu : 1 ≤ u) (hr : 1 ≤ x/u^3)
    (hnum : (3*(u - u⁻¹) + (x/u^3 - (x/u^3)⁻¹))/2 ≤ U) :
    log x ≤ U := by
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hx : 0 < x := lt_of_lt_of_le (by positivity : 0 < u^3)
    ((one_le_div (by positivity)).mp hr)
  have h := log_cap hr
  rw [log_div hx.ne' (by positivity), log_pow, Nat.cast_ofNat] at h
  linarith [log_cap hu]

variable {α : Type*} [DecidableEq α] [Nonempty α] {A : Finset (Finset α)}

/-- Write m for the row count after inserting the empty row, and d for the
number of distinct nonzero columns. Each branch gives a sufficient pair of
thresholds for m and (m−1)/d, conditional only on the given mask bound. -/
theorem half_4003 (hc : MaskBound (4003/10000))
    (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (condition :
      let m := (insert ∅ A).card
      let d := (columns A).card
      (10^6 ≤ m ∧ m ≤ 5*d + 1) ∨
      (10^8 ≤ m ∧ 4*m ≤ 21*d + 4) ∨
      (10^11 ≤ m ∧ 2*m ≤ 11*d + 2) ∨
      (10^22 ≤ m ∧ 4*m ≤ 23*d + 4) ∨
      (10^49 ≤ m ∧ 10*m ≤ 59*d + 10) ∨
      (10^86 ≤ m ∧ 20*m ≤ 119*d + 20) ∨
      (10^223 ≤ m ∧ 100*m ≤ 599*d + 100) ∨
      (10^370 ≤ m ∧ m ≤ 6*d + 1) ∨
      (10^554 ≤ m ∧ 200*m ≤ 1201*d + 200)) :
    ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  dsimp only at condition
  rcases condition with
    ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩
  · apply decimal_4003 hc uc hne 4 (22327/100000) 6 (by norm_num) (by norm_num)
      (by norm_num) (log_split (17/16) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) hs
    have h' : (1:ℝ) * (insert ∅ A).card ≤ 5 * (columns A).card + 1 := by
      rw [one_mul]; exact_mod_cast hb
    linarith
  · apply decimal_4003 hc uc hne (17/4) (21142/100000) 8 (by norm_num) (by norm_num)
      (by norm_num) (log_split (18/17) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) hs
    have h' : (4:ℝ) * (insert ∅ A).card ≤ 21 * (columns A).card + 4 := by
      exact_mod_cast hb
    linarith
  · apply decimal_4003 hc uc hne (9/2) (20076/100000) 11 (by norm_num) (by norm_num)
      (by norm_num) (log_split (19/18) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) hs
    have h' : (2:ℝ) * (insert ∅ A).card ≤ 11 * (columns A).card + 2 := by
      exact_mod_cast hb
    linarith
  · apply decimal_4003 hc uc hne (19/4) (19114/100000) 22 (by norm_num) (by norm_num)
      (by norm_num) (log_split (20/19) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) hs
    have h' : (4:ℝ) * (insert ∅ A).card ≤ 23 * (columns A).card + 4 := by
      exact_mod_cast hb
    linarith
  · apply decimal_4003 hc uc hne (49/10) (18579/100000) 49 (by norm_num) (by norm_num)
      (by norm_num) (log_split (103/98) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) hs
    have h' : (10:ℝ) * (insert ∅ A).card ≤ 59 * (columns A).card + 10 := by
      exact_mod_cast hb
    linarith
  · apply decimal_4003 hc uc hne (99/20) (18408/100000) 86 (by norm_num) (by norm_num)
      (by norm_num) (log_split (104/99) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) hs
    have h' : (20:ℝ) * (insert ∅ A).card ≤ 119 * (columns A).card + 20 := by
      exact_mod_cast hb
    linarith
  · apply decimal_4003 hc uc hne (499/100) (18273/100000) 223 (by norm_num) (by norm_num)
      (by norm_num) (log_split (524/499) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) hs
    have h' : (100:ℝ) * (insert ∅ A).card ≤ 599 * (columns A).card + 100 := by
      exact_mod_cast hb
    linarith
  · apply decimal_4003 hc uc hne 5 (18239/100000) 370 (by norm_num) (by norm_num)
      (by norm_num) (log_split (21/20) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) hs
    have h' : (1:ℝ) * (insert ∅ A).card ≤ 6 * (columns A).card + 1 := by
      rw [one_mul]; exact_mod_cast hb
    linarith
  · apply decimal_4003 hc uc hne (1001/200) (18223/100000) 554 (by norm_num) (by norm_num)
      (by norm_num) (log_split (1051/1001) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) hs
    have h' : (200:ℝ) * (insert ∅ A).card ≤ 1201 * (columns A).card + 200 := by
      exact_mod_cast hb
    linarith

end FranklMask

#print axioms FranklMask.half_4003
