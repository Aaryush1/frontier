import IntegerMag

/-!
# Two-place costs of the terms in a parity word

The difference between the real and 2-adic logarithms charges two units
for every power of 2 and log base 2 of 3 for every power of 3.
-/

namespace Vocabulary

private lemma logb_two : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)

private lemma twos_cost (t : ℕ) {x : ℚ} (hx : x ≠ 0) :
    Real.logb 2 (localMag 0 (2^t*x)) - Real.logb 2 (localMag 1 (2^t*x)) =
      2*(t:ℝ) + (Real.logb 2 (localMag 0 x) - Real.logb 2 (localMag 1 x)) := by
  have h₀ : localMag 0 2 = 2 := by norm_num
  have h₁ : localMag 1 2 = 2⁻¹ := by
    have h₂ : padicNorm 2 2 = (2:ℚ)⁻¹ := by
      simpa only [Nat.cast_ofNat] using padicNorm.padicNorm_p (by decide : 1 < 2)
    rw [localMag_two,h₂]
    norm_num
  rw [mag_mul,mag_mul,mag_pow,mag_pow,h₀,h₁,
    Real.logb_mul (by positivity : (2:ℝ)^t ≠ 0) (mag_pos 0 hx).ne',
    Real.logb_mul (by positivity : ((2:ℝ)⁻¹)^t ≠ 0) (mag_pos 1 hx).ne',
    Real.logb_pow,Real.logb_pow,Real.logb_inv,logb_two]
  ring

lemma power_mag_exact (a b : ℕ) :
    Real.logb 2 (localMag 0 (2^a*3^b)) - Real.logb 2 (localMag 1 (2^a*3^b)) =
      2*(a:ℝ) + (b:ℝ) * Real.logb 2 3 := by
  have h₀ : localMag 0 3 = 3 := by norm_num
  have h₁ : localMag 1 3 = 1 := by
    have h₂ : padicNorm 2 3 = 1 := by
      simpa only [Nat.cast_ofNat] using padicNorm.padicNorm_of_prime_of_ne (by decide : 2 ≠ 3)
    rw [localMag_two,h₂,Rat.cast_one]
  rw [twos_cost a (by positivity : (3:ℚ)^b ≠ 0),mag_pow,mag_pow,h₀,h₁,one_pow,Real.logb_one,sub_zero,
    Real.logb_pow]

theorem power_mag_upper (a b t : ℕ) (hab : a+b ≤ t) :
    Real.logb 2 (localMag 0 (2^a*3^b)) - Real.logb 2 (localMag 1 (2^a*3^b)) ≤ 2*(t:ℝ) := by
  have hl : Real.logb 2 3 ≤ 2 := by
    have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
      (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [Real.logb_pow,logb_two,mul_one] at he
    norm_num at he
    exact he
  rw [power_mag_exact]
  have ht : (a:ℝ) + b ≤ t := by exact_mod_cast hab
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) b)]

theorem power_mag_lower_strict (t y z : ℕ) (hy : 2^z < y) :
    2*(t:ℝ)+z <
      Real.logb 2 (localMag 0 (2^t*(y:ℚ))) - Real.logb 2 (localMag 1 (2^t*(y:ℚ))) := by
  have hy' : 0 < y := lt_trans (by positivity) hy
  have hn : (y:ℚ) ≠ 0 := by positivity
  have hh : (1:ℝ) < 2 := by norm_num
  have hr : (z:ℝ) < Real.logb 2 (localMag 0 (y:ℚ)) := by
    have he : localMag 0 (y:ℚ) = (y:ℝ) := by simp
    rw [he]
    have h := Real.logb_lt_logb hh (by positivity)
      (by exact_mod_cast hy : (2:ℝ)^z < y)
    rwa [Real.logb_pow,logb_two,mul_one] at h
  have hp : Real.logb 2 (localMag 1 (y:ℚ)) ≤ 0 := by
    have he : localMag 1 (y:ℚ) ≤ 1 := by
      rw [localMag_two]
      exact_mod_cast padicNorm.of_nat (p:=2) y
    simpa using Real.logb_le_logb_of_le hh (mag_pos 1 hn) he
  rw [twos_cost t hn]
  linarith

theorem power_mag_lower (t y z : ℕ) (hy : 2^z < y) :
    2*(t:ℝ)+z ≤
      Real.logb 2 (localMag 0 (2^t*(y:ℚ))) - Real.logb 2 (localMag 1 (2^t*(y:ℚ))) :=
  (power_mag_lower_strict t y z hy).le

end Vocabulary
