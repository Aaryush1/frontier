import Compression
import EscapeTests

/-!
# The critical weight for the transfer from distinct-state counting

It is convenient to keep 2/R exact. The rational comparison is included
to distinguish this endpoint from the earlier range r < 88/85.
-/

open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

def base := 2 / R

lemma trial {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a+b=1) :
    log R ≤ -log b-p*log (a/b) := by
  have hh := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos ha p_pos)) p_pos.le
  have hk := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos hb other_pos)) other_pos.le
  rw [log_div ha.ne' p_pos.ne',mul_sub p (a/p),mul_div_cancel₀ _ p_pos.ne'] at hh
  rw [log_div hb.ne' other_pos.ne',mul_sub (1-p) (b/(1-p)),mul_div_cancel₀ _ other_pos.ne'] at hk
  rw [log_div ha.ne' hb.ne', R,log_div (exp_pos _).ne' other_pos.ne', log_exp,
    theta,log_div p_pos.ne' other_pos.ne']
  linarith

set_option exponentiation.threshold 1024 in
lemma lower_p : 306 < 485*p := by
  have h2 := log_lt_log (by positivity : (0:ℝ) < 3^306)
    (by exact_mod_cast (by decide +kernel : (3:ℕ)^306 < 2^485) : (3:ℝ)^306 < 2^485)
  rw [log_pow,log_pow] at h2
  push_cast at h2
  rw [p,←mul_div_assoc,lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<3))]
  exact h2

lemma entropy_improvement : R < 85/44 := by
  have ht : ((19/7)/(85/44):ℝ)^485 ≤ (12/7:ℝ)^306 := by
    have hh := Rat.cast_le (K:=ℝ) |>.mpr tilt_upper
    unfold tilt CollatzVisits.rate at hh
    push_cast at hh
    exact hh
  have hv := log_le_log (by positivity) ht
  rw [log_pow,log_pow,log_div (by norm_num : (19:ℝ)/7 ≠ 0)
    (by norm_num : (85:ℝ)/44 ≠ 0)] at hv
  push_cast at hv
  have hu := trial (by norm_num : (0:ℝ) < 12/19)
    (by norm_num : (0:ℝ) < 7/19) (by norm_num)
  rw [show (12/19:ℝ)/(7/19) = 12/7 by norm_num,←log_inv,
    show (7/19:ℝ)⁻¹=19/7 by norm_num] at hu
  have hh := mul_lt_mul_of_pos_right lower_p (log_pos (by norm_num : (1:ℝ)<12/7))
  apply (log_lt_log_iff R_pos (by positivity)).mp
  linarith

lemma base_lower : 88/85 < base := by
  rw [base,lt_div_iff₀ R_pos]
  linarith [entropy_improvement]

lemma base_gt : 1 < base := by linarith [base_lower]
lemma base_lt : base < 4/3 := by
  rw [base,div_lt_iff₀ R_pos]
  linarith [R_gt]

lemma base_pos : 0 < base := by linarith [base_gt]

lemma base_exp : base = (2:ℝ)^(1-exponent) := by
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),rpow_one,entropy_power,base]

end
end CollatzVisits.Critical.Edge.Synchronous

#print axioms CollatzVisits.Critical.Edge.Synchronous.base_lower
