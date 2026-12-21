import MaskCanonical

/-!
# Explicit column thresholds for the conditional implication

The argument leaves the threshold t variable. This makes arithmetical
consequences easy to specialize without further entropy estimates.
-/

open Finset Real UnionClosed FranklTrace

namespace FranklMask

variable {α : Type*} [DecidableEq α] [Nonempty α] {A B : Finset (Finset α)} {d : ℕ}

private lemma compare_deficit {t b d : ℝ} (ht : 2 ≤ t) (hb : 0 < b)
    (_hd : 0 < d) (hdb : d ≤ b) (hbt : b ≤ t*d) :
    t * (2500 - 499*t) * (2*d + d^2/b) ≤ (2*t+1) * (2500*d - 499*b) := by
  have hh : 0 ≤ 499*(2*t+1)*b - (2500-499*t)*d := by
    nlinarith [mul_le_mul_of_nonneg_right ht hb.le, mul_le_mul_of_nonneg_right ht _hd.le]
  rw [mul_add, ← mul_div_assoc, add_comm, ← le_sub_iff_add_le, div_le_iff₀ hb]
  linarith [mul_nonneg (sub_nonneg.mpr hbt) hh]

/-- Under the proposed column condition, this upper bound on the logarithm
must hold in any counterexample. -/
theorem Deleted.ratio_test (h : Deleted A B d) (hc : MaskBound (2001/5000))
    {t : ℝ} (ht : 2 ≤ t) (hk : 0 < 2500 - 499*t)
    (hs : (A.card : ℝ) ≤ (t+1)*d + 1) :
    (6*t*(2500-499*t)*log A.card - 17500*(2*t+1)) * ((A.card:ℝ)-1) ≤
      35000*t*(t+1) := by
  let K := 2500-499*t
  let D := 2500*(d:ℝ)-499*B.card
  let E := 6*t*K*log A.card - 17500*(2*t+1)
  change E * ((A.card:ℝ)-1) ≤ 35000*t*(t+1)
  have ht' : 0 < t := by linarith
  have hk' : 0 < K := hk
  by_cases hE : 0 ≤ E
  · have hbt : (B.card : ℝ) ≤ t*d := by linarith [h.size]
    have hdb : (d : ℝ) ≤ B.card := by exact_mod_cast h.lower
    have hg := compare_deficit ht h.bpos h.dpos hdb hbt
    have hm := mul_le_mul_of_nonneg_left (h.finite_bound hc) (mul_pos ht' hk').le
    have hD : E * D ≤ 35000*t*K := by
      unfold E D K
      unfold K at hm
      linarith
    have hkd : K * (d:ℝ) ≤ D := by unfold K D; linarith
    have hle : E * (d:ℝ) ≤ 35000*t := by
      apply le_of_mul_le_mul_right _ hk'
      linarith [mul_le_mul_of_nonneg_left hkd hE]
    calc
      _ ≤ E * ((t+1)*d) := mul_le_mul_of_nonneg_left (by linarith) hE
      _ = E * d * (t+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (by linarith)
  · have hn : 0 ≤ (A.card:ℝ) - 1 := by linarith [h.size, h.bpos, h.dpos]
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hE) hn).trans (by positivity)

/-- Decimal-size certificate for a sufficient condition, with row count m
including the empty row and d distinct nonzero columns. -/
theorem decimal_certificate (hc : MaskBound (2001/5000))
    (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (t : ℝ) (k : ℕ) (ht : 2 ≤ t) (hk : 0 < 2500 - 499*t) (hk' : 4 ≤ k)
    (hn : 35000*t*(t+1) <
      (6*t*(2500-499*t)*((230258:ℝ)/100000*k) - 17500*(2*t+1))*9999)
    (hsize : 10^k ≤ (insert ∅ A).card)
    (hcols : ((insert ∅ A).card : ℝ) ≤ (t+1)*(columns A).card + 1) :
    ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra bad
  obtain ⟨F, C, h, hm⟩ := deleted_rows uc hne bad
  rw [← hm] at hsize hcols
  have hl : (230258:ℝ)/100000 ≤ log 10 := by
    rw [log_ten_eq]
    linarith [log_two_gt_d9, log_five_gt_d9]
  have hm' : (10:ℝ)^k ≤ F.card := by exact_mod_cast hsize
  have hlog : (230258:ℝ)/100000*k ≤ log F.card := by
    have hh := log_le_log (by positivity) hm'
    rw [log_pow] at hh
    linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) k)]
  have hmin : 9999 ≤ (F.card:ℝ)-1 := by
    have hh : (10:ℝ)^4 ≤ (10:ℝ)^k := pow_le_pow_right₀ (by norm_num) hk'
    linarith
  have ht' : 0 < t := by linarith
  have hn' : 0 ≤ 6*t*(2500-499*t)*((230258:ℝ)/100000*k) - 17500*(2*t+1) := by
    have hp : 0 < 35000*t*(t+1) := by positivity
    linarith
  apply hn.not_ge
  refine le_trans ?_ (h.ratio_test hc ht hk hcols)
  have htlog := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ 6*t*(2500-499*t) from mul_nonneg (by positivity) hk.le)
  exact mul_le_mul (sub_le_sub htlog le_rfl) hmin (by norm_num)
    (hn'.trans (sub_le_sub htlog le_rfl))

/-- Several concrete instances of the decimal criterion. In row counts m
and distinct nonzero columns d, each branch is a condition on m and (m−1)/d. -/
theorem decimal_half (hc : MaskBound (2001/5000))
    (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (condition :
      let m := (insert ∅ A).card
      let d := (columns A).card
      (10^6 ≤ m ∧ m ≤ 5*d + 1) ∨
      (10^8 ≤ m ∧ 4*m ≤ 21*d + 4) ∨
      (10^12 ≤ m ∧ 2*m ≤ 11*d + 2) ∨
      (10^22 ≤ m ∧ 4*m ≤ 23*d + 4) ∨
      (10^51 ≤ m ∧ 10*m ≤ 59*d + 10) ∨
      (10^94 ≤ m ∧ 20*m ≤ 119*d + 20) ∨
      (10^558 ≤ m ∧ m ≤ 6*d + 1)) :
    ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  dsimp only at condition
  rcases condition with
    ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩ | ⟨hs, hb⟩
  · apply decimal_certificate hc uc hne 4 6 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hs
    have h' : (1:ℝ) * (insert ∅ A).card ≤ 5 * (columns A).card + 1 := by
      rw [one_mul]; exact_mod_cast hb
    linarith
  · apply decimal_certificate hc uc hne (17/4) 8 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hs
    have h' : (4:ℝ) * (insert ∅ A).card ≤ 21 * (columns A).card + 4 := by
      exact_mod_cast hb
    linarith
  · apply decimal_certificate hc uc hne (9/2) 12 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hs
    have h' : (2:ℝ) * (insert ∅ A).card ≤ 11 * (columns A).card + 2 := by
      exact_mod_cast hb
    linarith
  · apply decimal_certificate hc uc hne (19/4) 22 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hs
    have h' : (4:ℝ) * (insert ∅ A).card ≤ 23 * (columns A).card + 4 := by
      exact_mod_cast hb
    linarith
  · apply decimal_certificate hc uc hne (49/10) 51 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hs
    have h' : (10:ℝ) * (insert ∅ A).card ≤ 59 * (columns A).card + 10 := by
      exact_mod_cast hb
    linarith
  · apply decimal_certificate hc uc hne (99/20) 94 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hs
    have h' : (20:ℝ) * (insert ∅ A).card ≤ 119 * (columns A).card + 20 := by
      exact_mod_cast hb
    linarith
  · apply decimal_certificate hc uc hne 5 558 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hs
    have h' : (1:ℝ) * (insert ∅ A).card ≤ 6 * (columns A).card + 1 := by
      rw [one_mul]; exact_mod_cast hb
    linarith

end FranklMask

#print axioms FranklMask.decimal_certificate
#print axioms FranklMask.decimal_half
