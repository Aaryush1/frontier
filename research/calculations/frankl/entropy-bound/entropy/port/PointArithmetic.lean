import PointLoss
import PointPost
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An explicit arithmetic test for a certified frequency on bounded families

The log tangent may be placed at any power of two. The test is rational
when the frequency parameter and family bound are rational.
-/
open Real Finset FranklEntropy
namespace FranklPoint

theorem saving_lower (d : ℝ) : 2.438547 - 4.92*d ≤ saving d (5995/10000) := by
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  unfold saving
  rw [log_div (by norm_num : (8:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
      log_div (by norm_num : (8:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
      log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
      log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0), h8, h4]
  linarith only [log_two_gt_d9,log_three_gt_d9,log_five_lt_d9]

def test (d M : ℝ) (k : ℕ) : Prop :=
  let a := 4005/10000 / d
  let L := k * 0.69314719 + peak M a / 2^k - 1
  7*((a-a/M)*(a-1) + (1-a+a/M)*L) < 2.438547 - 4.92*d

theorem test_sound {d M : ℝ} (hd : 4005/10000 ≤ d) (hM : 1 ≤ M) (k : ℕ)
    (htest : test d M k) :
    7 * loss M (4005/10000 / d) < saving d (5995/10000) := by
  let a := 4005/10000 / d
  have hd0 : 0 < d := by linarith
  have hM0 : 0 < M := by linarith
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := (div_le_one hd0).mpr hd
  have hp := peak_pos hM0 ha ha1
  have hl : log (peak M a) ≤ k * 0.69314719 + peak M a / 2^k - 1 := by
    have hk : 0 < (2:ℝ)^k := by positivity
    have hg := log_le_sub_one_of_pos (div_pos hp hk)
    rw [log_div hp.ne' hk.ne', log_pow] at hg
    have hb : log 2 ≤ 0.69314719 := by linarith [log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k)]
  exact lt_of_lt_of_le ((mul_le_mul_of_nonneg_left (loss_upper hM ha ha1 hl)
    (by norm_num : (0:ℝ) ≤ 7)).trans_lt htest) (saving_lower d)

end FranklPoint
#print axioms FranklPoint.test_sound
