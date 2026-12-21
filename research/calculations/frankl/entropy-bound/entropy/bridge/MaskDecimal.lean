import MaskStrong

/-!
# Exact logarithmic comparison for a prescribed ratio

The logarithmic residual loss decreases with b. The tangent inequality
for log bounds the extra cost of replacing b by its proposed upper bound td.
The extra cost is absorbed by the entropy coefficient when the row count
is large enough. This gives explicit decimal thresholds with no numerical
approximations taken on trust.
-/

open Finset Real FranklTrace UnionClosed

namespace FranklMask

variable {α : Type*} [DecidableEq α] [Nonempty α] {A B : Finset (Finset α)} {d : ℕ}
variable {c s t L U : ℝ}

private lemma log_tangent {b d m : ℝ} (hb : 0 < b) (hd : 0 < d) (ht : 0 < t)
    (hm : m = b+d+1) (hdb : d ≤ b) (hbt : b ≤ t*d)
    (hu : log ((t+1)/t) ≤ U) :
    (b+d)*(log m - log b) ≤ (t+1)*d*U + 2/(t+1)*(t*d-b) + 1 := by
  have hr : 0 < b+d := by positivity
  have hq : 0 < (t+1)/t := by positivity
  have hmx : 0 < m := by linarith
  have hl := log_le_sub_one_of_pos (div_pos hmx hr)
  rw [log_div hmx.ne' hr.ne'] at hl
  have h₁ := mul_le_mul_of_nonneg_left hl hr.le
  rw [mul_sub (b+d) (m/(b+d)), mul_div_cancel₀ _ hr.ne'] at h₁
  have h₀ := log_le_sub_one_of_pos (div_pos (div_pos hr hb) hq)
  rw [log_div (div_pos hr hb).ne' hq.ne', log_div hr.ne' hb.ne'] at h₀
  have h₂ : (b+d) * (log (b+d) - log b - log ((t+1)/t)) ≤ 2/(t+1)*(t*d-b) := by
    calc
      _ ≤ (b+d) * ((b+d)/b/((t+1)/t)-1) := mul_le_mul_of_nonneg_left h₀ hr.le
      _ = (b+d)/b * ((t*d-b)/(t+1)) := by field_simp; ring
      _ ≤ 2 * ((t*d-b)/(t+1)) := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hb).mpr (by linarith)) (div_nonneg (sub_nonneg.mpr hbt) (by positivity))
      _ = _ := by ring
  have hnu := log_nonneg ((one_le_div ht).mpr (by linarith : t ≤ t+1))
  have h₃ := mul_le_mul (show b+d ≤ (t+1)*d by linarith) hu hnu (by positivity)
  linarith

theorem Deleted.exact_ratio (h : Deleted A B d) (hc : MaskBound c)
    (hs : s = 1-2*c) (hsp : 0 < s) (ht : 0 < t) (hk : 0 < 1 - s*t)
    (hl : L ≤ log A.card) (hu : log ((t+1)/t) ≤ U) (he : 14/(t+1) ≤ 3*s*L)
    (hcol : (A.card:ℝ) ≤ (t+1)*d + 1) :
    (3*(1-s*t)*L - 7*(t+1)*U) * (d:ℝ) ≤ 7 := by
  have hdb : (d:ℝ) ≤ B.card := by exact_mod_cast h.lower
  have hbt : (B.card:ℝ) ≤ t*d := by linarith [h.size]
  have hlog := log_tangent h.bpos h.dpos ht h.size hdb hbt hu
  have hD : 0 < (d:ℝ) - s*B.card := by
    linarith [mul_pos hk h.dpos, mul_le_mul_of_nonneg_left hbt hsp.le]
  have h₁ := mul_le_mul_of_nonneg_left hl hD.le
  have h₂ := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hbt)
  rw [show 14/(t+1) = 7*(2/(t+1)) by ring] at h₂
  linarith [h.general_log hc hs hsp]

/-- A flexible sufficient condition. L is a lower bound on the log of the
number of rows, U an upper bound on log((t+1)/t), and M bounds m−1 below. -/
theorem exact_ratio_half (hc : MaskBound c) (hs : s = 1-2*c) (hsp : 0 < s)
    (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (ht : 0 < t) (hk : 0 < 1-s*t)
    (hl : L ≤ log (insert ∅ A).card) (hu : log ((t+1)/t) ≤ U)
    (he : 14/(t+1) ≤ 3*s*L)
    {M : ℝ} (hp : 0 < M) (hm : M ≤ ((insert ∅ A).card:ℝ)-1)
    (hb : 7*(t+1) < (3*(1-s*t)*L - 7*(t+1)*U)*M)
    (hcol : ((insert ∅ A).card:ℝ) ≤ (t+1)*(columns A).card+1) :
    ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra bad
  obtain ⟨F, C, h, hF⟩ := deleted_rows uc hne bad
  rw [← hF] at hcol hl hm
  have hh := h.exact_ratio hc hs hsp ht hk hl hu he hcol
  have hE : 0 < 3*(1-s*t)*L - 7*(t+1)*U :=
    pos_of_mul_pos_left (lt_trans (by positivity) hb) hp.le
  have hx := mul_le_mul_of_nonneg_left
    (show M ≤ (t+1)*(columns A).card by linarith) hE.le
  linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ t+1 by positivity)]

/-- Specialization to the cap 4003/10000 and row counts at least 10^k. -/
theorem decimal_4003 (hc : MaskBound (4003/10000)) (uc : IsUnionClosed A)
    (hne : A ≠ {∅}) (t U : ℝ) (k : ℕ) (ht : 0 < t)
    (hk : 0 < 1 - 997/5000*t) (hk' : 4 ≤ k)
    (hu : log ((t+1)/t) ≤ U)
    (he : 14/(t+1) ≤ 3*(997/5000)*((230258:ℝ)/100000*k))
    (hb : 7*(t+1) <
      (3*(1-997/5000*t)*((230258:ℝ)/100000*k) - 7*(t+1)*U)*9999)
    (hsize : 10^k ≤ (insert ∅ A).card)
    (hcols : ((insert ∅ A).card : ℝ) ≤ (t+1)*(columns A).card + 1) :
    ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  have hl : (230258:ℝ)/100000 ≤ log 10 := by
    rw [log_ten_eq]
    linarith [log_two_gt_d9, log_five_gt_d9]
  have hm : (10:ℝ)^k ≤ (insert ∅ A).card := by exact_mod_cast hsize
  have hlog : (230258:ℝ)/100000*k ≤ log (insert ∅ A).card := by
    have hh := log_le_log (by positivity) hm
    rw [log_pow] at hh
    linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) k)]
  have hmin : 9999 ≤ ((insert ∅ A).card:ℝ)-1 := by
    have hh : (10:ℝ)^4 ≤ (10:ℝ)^k := pow_le_pow_right₀ (by norm_num) hk'
    linarith
  exact exact_ratio_half hc (s := 997/5000) (by norm_num) (by norm_num)
    uc hne ht hk hlog hu he (by norm_num) hmin hb hcols

end FranklMask

#print axioms FranklMask.decimal_4003
