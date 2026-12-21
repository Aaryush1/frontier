import PointArithmetic
import Output

/-!
# Scalar inequalities for the clipped posterior test
-/
open Real Finset FranklEntropy
namespace FranklPoint

theorem lift_slope {p : ℝ} (hp : 0 ≤ p) (hpc : p ≤ 0.4005) :
    liftProb 0.4005 ≤ liftProb p + 2 * (0.4005-p) := by
  unfold liftProb
  nlinarith

theorem clip_combine {p f d t u q H D : ℝ}
    (ht : 1 < t) (hd : d ≤ 1) (hf : f ≤ d)
    (hp : 0 ≤ p) (hpc : p ≤ 0.4005) (hpf : 0.4005-p ≤ d-f)
    (hq : 0 ≤ q) (hl : liftProb p ≤ u)
    (hc : log t * u ≤ H + f*q + (t-1)*(f-0.4005)*(50/11))
    (hH : H + q = log t) (hD : H ≤ D) :
    log t * (liftProb 0.4005-d) - (t-1)*(d-0.4005)*(50/11) ≤ (1-d)*D := by
  have hlog := log_pos ht
  have hv : 2 * log t ≤ (t-1)*(50/11) := by
    linarith [log_le_sub_one_of_pos (lt_trans zero_lt_one ht)]
  have hs : liftProb 0.4005 ≤ u + 2*(d-f) := by linarith [lift_slope hp hpc]
  have he := mul_le_mul_of_nonneg_left hs hlog.le
  have hpv := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hf)
  have hqf := mul_le_mul_of_nonneg_right hf hq
  have hdh := mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hd)
  have heu := congrArg (fun z => d*z) hH
  linarith only [hc,he,hpv,hqf,hdh,heu]

def clip_test (d M : ℝ) (j k : ℕ) : Prop :=
  let a := 4005/10000 / d
  let L := k * 0.69314719 + peak M a / 2^k - 1
  (1-d)*((a-a/M)*(a-1) + (1-a+a/M)*L) <
    j*0.69314718 * (liftProb 0.4005-d) - (2^j-1)*(d-0.4005)*(50/11)

theorem clip_test_sound {d M : ℝ} (hd : 4005/10000 ≤ d) (hd1 : d ≤ 0.41) (hM : 1 ≤ M)
    (j k : ℕ) (htest : clip_test d M j k) :
    (1-d)*loss M (4005/10000 / d) <
    log ((2:ℝ)^j) * (liftProb 0.4005-d) - (2^j-1)*(d-0.4005)*(50/11) := by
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
  have hu := (mul_le_mul_of_nonneg_left (loss_upper hM ha ha1 hl)
    (by linarith : (0:ℝ) ≤ 1-d)).trans_lt htest
  apply lt_of_lt_of_le hu
  apply sub_le_sub_right
  rw [log_pow]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) j))
    (by unfold liftProb; linarith)

end FranklPoint
#print axioms FranklPoint.clip_combine
#print axioms FranklPoint.clip_test_sound
