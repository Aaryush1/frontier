import GraphUniform

/-!
# Estimates for the two activation-probability ranges

All logarithms are natural. The use of square roots keeps the source
selection probabilities small at generators which occur very rarely.
-/
namespace FranklSource
open Finset Real UnionClosed FranklGraph FranklLinear FranklQuartic
noncomputable section
open scoped Classical

lemma concave_log_term {a : ℝ} (ha : 0 < a) (hi : a ≤ 1/2) :
    a * log 2 ≤ -((1-a)*log (1-a)) := by
  have h := concaveOn_negMulLog.2
    (show (1/2:ℝ) ∈ Set.Ici 0 by norm_num)
    (show (1:ℝ) ∈ Set.Ici 0 by norm_num)
    (show 0 ≤ 2*a by positivity) (show 0 ≤ 1-2*a by linarith) (by ring)
  simp only [smul_eq_mul,mul_zero,negMulLog_eq_neg,
    log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),log_one] at h
  rw [show 2*a*(1/2)+(1-2*a)*1 = 1-a by ring] at h
  linarith

lemma sqrt_entropy {a : ℝ} (ha : 0 < a) (hi : a ≤ 1/2) :
    bits (a^2) < (6/5)*a := by
  have z : 0 < 1-a^2 := by nlinarith
  have e := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos z) z.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ z.ne'] at e
  have k := log_le_sub_one_of_pos (show 0 < (1/2)/a by positivity)
  rw [log_div (by norm_num) ha.ne',log_div one_ne_zero (by norm_num),log_one] at k
  have b := mul_le_mul_of_nonneg_left k ha.le
  rw [mul_sub a (1/2/a),mul_div_cancel₀ _ ha.ne'] at b
  have l := mul_le_mul_of_nonneg_left log_two_lt_d9.le ha.le
  have c : a*(1-2*log a) < 6/5 := by linarith only [hi,b,l]
  rw [bits,log_pow]
  norm_num
  linarith only [e,mul_lt_mul_of_pos_left c ha]

lemma rare_source {a e : ℝ} (ha : 0 < a) (hi : a ≤ 1/2) (err : e ≤ 1/600) :
    bits (a^2) < sourceRate a (7/4*a) e := by
  have z : 0 < 1-7/4*a := by linarith
  have c := one_sub_inv_le_log_of_pos z
  have ce : -(14*a) ≤ 1-(1-7/4*a)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ z]
    nlinarith
  have k := log_nonpos z.le (show 1-7/4*a ≤ 1 by linarith)
  have e1 := mul_le_mul_of_nonpos_right err k
  have e2 := mul_le_mul_of_nonneg_left (ce.trans c) (by norm_num : (0:ℝ) ≤ 1/600)
  have h := upperLog (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 7/4)
  have b : (123:ℝ)/100 ≤ log (7/4) + log 2 := by linarith only [h,log_two_gt_d9]
  have m := mul_le_mul_of_nonneg_left b ha.le
  rw [sourceRate,log_mul (by norm_num) ha.ne']
  linarith only [concave_log_term ha hi,sqrt_entropy ha hi,e1,e2,m,ha]

lemma coverage_cap {t : ℝ} (hi : t ≤ 1/2) : 1-(1-t)^3 ≤ (7:ℝ)/8 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (show 1/2 ≤ 1-t by linarith) 3
  linarith

lemma coverage_pos {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1/2) : 0 ≤ 1-(1-t)^3 :=
  sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))

lemma short_block {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1/2) :
    (1-(1-t)^3)^3 ≤ (7/8)^3 * (2*t) := by
  let z := 1-2*t
  have zp : 0 ≤ z := by unfold z;linarith
  have zl : z ≤ 1 := by unfold z;linarith
  have bound (k : ℕ) (h : 1 ≤ k) : z^k ≤ z := by
    simpa using pow_le_pow_of_le_one zp zl h
  have pos : 0 ≤ 98+350*z+146*z^2-88*z^3-106*z^4-46*z^5-10*z^6-z^7 := by
    linarith only [zp,sq_nonneg z,bound 3 (by decide),bound 4 (by decide),
      bound 5 (by decide),bound 6 (by decide),bound 7 (by decide)]
  have h := mul_nonneg (mul_nonneg lo zp) pos
  unfold z at h
  linarith only [h]

lemma block48 {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1/2) :
    (1-(1-t)^3)^48 ≤ (7/8)^48 * (2*t)^8 := by
  have b := pow_le_pow_left₀ (coverage_pos lo hi) (coverage_cap hi) 24
  have k := pow_le_pow_left₀ (pow_nonneg (coverage_pos lo hi) 3) (short_block lo hi) 8
  rw [mul_pow,← pow_mul,← pow_mul,show 3*8=24 by decide] at k
  have f := mul_le_mul b k (pow_nonneg (coverage_pos lo hi) _) (by norm_num)
  rw [← mul_assoc,← pow_add,← pow_add] at f
  exact f

lemma small_risk {a e t : ℝ} (ha : 0 < a)
    (lo : 0 ≤ t) (le : t ≤ 1/2)
    (h : e ≤ (1-a)*(1-(1-t)^3)^48) : e ≤ 1/600 := by
  have b := pow_le_pow_left₀ (coverage_pos lo le) (coverage_cap le) 48
  have k := mul_le_mul (show 1-a ≤ 1 by linarith) b
    (pow_nonneg (coverage_pos lo le) _) zero_le_one
  exact (h.trans k).trans (by norm_num)

lemma fine_risk {t e : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1/2)
    (h : e ≤ (1-1/2)*(1-(1-t)^3)^48) :
    e ≤ 0.22 * (t^2)^4 := by
  have k := mul_le_mul_of_nonneg_left (block48 lo hi) (by norm_num : (0:ℝ) ≤ 1-1/2)
  refine (h.trans k).trans ?_
  have b : (1-(1:ℝ)/2) * (7/8)^48 * 2^8 ≤ 0.22 := by norm_num
  linarith only [mul_le_mul_of_nonneg_right b (pow_nonneg lo 8)]

lemma fine_log {v : ℝ} (lo : 0 < v) (hi : v ≤ 1/4) :
    -(6/(16*v^2)) ≤ log (v^2/16) := by
  have h := upperLog (show 0 < (v^2/16)⁻¹ by positivity) (by norm_num : (0:ℝ) < 2^8)
  rw [log_inv,log_pow] at h
  have e : (1:ℝ) ≤ 1/(16*v^2) := by
    rw [le_div_iff₀ (by positivity : 0 < 16*v^2)]
    nlinarith
  have g : (v^2/16)⁻¹ / 2^8 = 1/(16*v^2) := by field_simp;ring
  rw [g] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [show 6/(16*v^2)=6*(1/(16*v^2)) by ring]
  linarith only [h,e,log_two_lt_d9]

lemma likely_source {v e : ℝ} (lo : 0 < v) (hi : v ≤ 1/4)
    (err : e ≤ 0.22*v^4) :
    log 2 - v^2 / 8 < sourceRate (1/2) (1-v^2/16) e := by
  have a : 0 < 1-v^2/16 := by nlinarith
  have b : -(v^2/15) ≤ 1 - (1-v^2/16)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ a]
    have e' := mul_nonneg (sq_nonneg v) (show 0 ≤ 1-v^2 by nlinarith)
    linarith only [e']
  have c := b.trans (one_sub_inv_le_log_of_pos a)
  have t := mul_le_mul_of_nonpos_right err (log_nonpos (by positivity) (by nlinarith : v^2/16 ≤ 1))
  have e' := mul_le_mul_of_nonneg_left (fine_log lo hi) (by positivity : 0 ≤ 0.22*v^4)
  have w : (0.22*v^4)*(-(6/(16*v^2))) = -0.0825*v^2 := by field_simp;ring
  rw [w] at e'
  rw [sourceRate,sub_sub_cancel,show (1:ℝ)-1/2 = 1/2 by norm_num,
    log_div one_ne_zero (by norm_num),log_one]
  linarith only [c,e',t,sq_pos_of_pos lo]

def discount (v : ℝ) := (v/2)/(1+v/2)
def surcharge (v : ℝ) := (v/2)/(1-v/2)

lemma adjustment_rules {v : ℝ} (lo : 0 < v) (hi : v ≤ 1/4) :
    0 ≤ discount v ∧ 0 ≤ surcharge v ∧ discount v ≤ log (1+v/2) ∧
    -surcharge v ≤ log (1-v/2) ∧ v^2/4 ≤ discount v/2 + surcharge v * (v-1/2) := by
  have pp : 0 < 1+v/2 := by positivity
  have pm : 0 < 1-v/2 := by linarith
  have hp : 0 < 2-v := by linarith
  unfold discount surcharge
  refine ⟨by positivity,by positivity,?_,?_,?_⟩
  · rw [show v/2/(1+v/2) = 1-(1+v/2)⁻¹ by field_simp;ring]
    exact one_sub_inv_le_log_of_pos pp
  · rw [show -(v/2/(1-v/2)) = 1-(1-v/2)⁻¹ by field_simp;ring]
    exact one_sub_inv_le_log_of_pos pm
  field_simp
  linarith only [sq_nonneg v,pow_pos lo 3]
end
end FranklSource
#print axioms FranklSource.likely_source
#print axioms FranklSource.adjustment_rules
