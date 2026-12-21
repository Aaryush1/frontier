import IntegerMag

/-! # The 2-adic separation between powers of 3 and powers of 2 -/

namespace Vocabulary

theorem clock_gap (k t : ℕ) :
    Real.logb 2 (localMag 1 ((3:ℚ)^k)) - Real.logb 2 (localMag 1 ((2:ℚ)^t)) = (t:ℝ) := by
  have h₃ : localMag 1 3 = 1 := by
    have h : padicNorm 2 3 = 1 := by
      simpa only [Nat.cast_ofNat] using padicNorm.padicNorm_of_prime_of_ne (by decide : 2 ≠ 3)
    rw [localMag_two,h,Rat.cast_one]
  have h₂ : localMag 1 2 = 2⁻¹ := by
    have h : padicNorm 2 2 = (2:ℚ)⁻¹ := by
      simpa only [Nat.cast_ofNat] using padicNorm.padicNorm_p (by decide : 1 < 2)
    rw [localMag_two,h]
    norm_num
  rw [mag_pow,mag_pow,h₃,h₂,one_pow,Real.logb_one,Real.logb_pow,Real.logb_inv,
    Real.logb_self_eq_one (by norm_num)]
  ring

end Vocabulary
