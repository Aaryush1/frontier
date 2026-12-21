import DeleteBound

/-!
# Rational criteria for fractional deletion

The outer clipping parameter is 2^i 3^j 5^h. For the smaller clipping
comparison the parameter is either 3 or 4.
-/
open Real Finset FranklEntropy
namespace FranklPoint

def delete_condition (d M : ℝ) : Prop :=
  ∃ t U r : ℝ, 1 < t ∧ 2*log t ≤ t-1 ∧ log t ≤ (t-1)*U ∧ U ≤ 0.4005 ∧
    1 < r ∧ thin_test d U r ∧
    (1-0.4005)*loss M (4005/10000 / d) <
      log t * (liftProb 0.4005-0.4005) - (t-1)*(d-0.4005)

def scale (i j h : ℕ) := (2:ℝ)^i * 3^j * 5^h
def scaleLo (i j h : ℕ) : ℝ := i*0.69314718+j*1.09861228+h*1.60943791
def scaleHi (i j h : ℕ) : ℝ := i*0.69314719+j*1.09861229+h*1.60943792

private theorem log_scale (i j h : ℕ) :
    scaleLo i j h ≤ log (scale i j h) ∧ log (scale i j h) ≤ scaleHi i j h := by
  unfold scale scaleLo scaleHi
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow]
  constructor
  · exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity))
      (mul_le_mul_of_nonneg_left (by linarith [log_three_gt_d9]) (by positivity)))
      (mul_le_mul_of_nonneg_left (by linarith [log_five_gt_d9]) (by positivity))
  · exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (by positivity))
      (mul_le_mul_of_nonneg_left (by linarith [log_three_lt_d9]) (by positivity)))
      (mul_le_mul_of_nonneg_left (by linarith [log_five_lt_d9]) (by positivity))

def delete_test (d M : ℝ) (i j h : ℕ) (small : Bool) (k : ℕ) : Prop :=
  let t := scale i j h
  let U := scaleHi i j h / (t-1)
  let r : ℝ := if small then 3 else 4
  let lr : ℝ := if small then 1.09861228 else 1.38629436
  let x₀ := (0.4005-U)/(1-U)
  let a := 4005/10000 / d
  let L := k * 0.69314719 + peak M a / 2^k - 1
  1 < t ∧ 2*scaleHi i j h ≤ t-1 ∧ U ≤ 0.4005 ∧ d ≤ liftProb x₀ ∧
  (1-d)*(U/(1-U)) < lr * (liftProb x₀-d) - (r-1)*(d-0.4005)*(50/11) ∧
  (1-0.4005)*((a-a/M)*(a-1) + (1-a+a/M)*L) <
    scaleLo i j h * (liftProb 0.4005-0.4005) - (t-1)*(d-0.4005)

theorem delete_test_sound {d M : ℝ} (hd : 4005/10000 ≤ d) (hM : 1 ≤ M)
    (i j h : ℕ) (small : Bool) (k : ℕ) (htest : delete_test d M i j h small k) :
    delete_condition d M := by
  let t := scale i j h
  let U := scaleHi i j h / (t-1)
  let r : ℝ := if small then 3 else 4
  let lr : ℝ := if small then 1.09861228 else 1.38629436
  let a := 4005/10000 / d
  obtain ⟨ht, ht2, hu, hbase, hthin, hfinal⟩ := htest
  obtain ⟨hlo,hhi⟩ := log_scale i j h
  have hr : 1 < r := by unfold r; split <;> norm_num
  have hlr : lr ≤ log r := by
    unfold lr r
    split
    · linarith [log_three_gt_d9]
    · rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
      norm_num
      linarith [log_two_gt_d9]
  have he : (t-1)*U = scaleHi i j h := mul_div_cancel₀ _ (sub_pos.mpr ht).ne'
  refine ⟨t,U,r,ht,?_,?_,hu,hr,?_,?_⟩
  · unfold t; linarith only [hhi,ht2]
  · rw [he]; exact hhi
  · exact hthin.trans_le (sub_le_sub_right
      (mul_le_mul_of_nonneg_right hlr (sub_nonneg.mpr hbase)) _)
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
  have hv := (mul_le_mul_of_nonneg_left (loss_upper hM ha ha1 hl)
    (by norm_num : (0:ℝ) ≤ 1-0.4005)).trans_lt hfinal
  exact hv.trans_le (sub_le_sub_right
    (mul_le_mul_of_nonneg_right hlo (by norm_num [liftProb])) _)

end FranklPoint
#print axioms FranklPoint.delete_test_sound
