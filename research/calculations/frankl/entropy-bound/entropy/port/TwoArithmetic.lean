import PointArithmetic
import TwoPost

/-!
# The joint saving is bounded below uniformly in the second frequency

The gain is concave and vanishes at zero. On the interval from zero to
0.4005 its chord has slope above 7.150058. The normalization costs decrease
even faster when the second frequency falls.
-/
open Real Finset FranklEntropy
namespace FranklPoint

private theorem gain_bound (p : ℝ) (hp : 0 ≤ p) (hpc : p ≤ 0.4005) :
    7.150058 * p ≤ gain p := by
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
  have h1 : 0.470003627 ≤ log (8/5) := by
    rw [log_div (by norm_num) (by norm_num), h8]
    linarith [log_two_gt_d9,log_five_lt_d9]
  have h2 : 0.980829252 ≤ log (8/3) := by
    rw [log_div (by norm_num) (by norm_num), h8]
    linarith [log_two_gt_d9,log_three_lt_d9]
  have hg : p^2 ≤ 0.4005*p := by linarith [mul_le_mul_of_nonneg_right hpc hp]
  have hu : 0 ≤ 6*p-2*p^2 := by linarith
  have hv : 0 ≤ 3*(2*p-p^2) := by linarith
  unfold gain
  linarith [mul_le_mul_of_nonneg_left h1 hu,mul_le_mul_of_nonneg_left h2 hv]

theorem two_saving_lower (d p : ℝ) (hp : 0 ≤ p) (hpc : p ≤ 0.4005) :
    5.807694 - 12.1642008*d ≤ two_saving d p := by
  have h25 : log 25 = 2 * log 5 := by
    rw [show (25:ℝ) = 5^2 by norm_num, log_pow]; norm_num
  have h16 : log 16 = 4 * log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow]; norm_num
  have h9 : log 9 = 2 * log 3 := by
    rw [show (9:ℝ) = 3^2 by norm_num, log_pow]; norm_num
  unfold two_saving cap
  rw [log_div (by norm_num : (25:ℝ) ≠ 0) (by norm_num : (16:ℝ) ≠ 0),
      log_div (by norm_num : (25:ℝ) ≠ 0) (by norm_num : (9:ℝ) ≠ 0), h25, h16, h9]
  linarith only [gain_bound 0.4005 (by norm_num) le_rfl, gain_bound p hp hpc,
    hpc, log_two_gt_d9, log_three_gt_d9, log_five_lt_d9]

def two_test (d M : ℝ) (k : ℕ) : Prop :=
  let a := 4005/10000 / d
  let L := k * 0.69314719 + peak M a / 2^k - 1
  7*((a-a/M)*(a-1) + (1-a+a/M)*L) < 5.807694 - 12.1642008*d

theorem two_test_sound {d M : ℝ} (hd : 4005/10000 ≤ d) (hM : 1 ≤ M) (k : ℕ)
    (htest : two_test d M k) :
    7 * loss M (4005/10000 / d) < 5.807694 - 12.1642008*d := by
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
  exact (mul_le_mul_of_nonneg_left (loss_upper hM ha ha1 hl)
    (by norm_num : (0:ℝ) ≤ 7)).trans_lt htest

end FranklPoint
#print axioms FranklPoint.two_test_sound
