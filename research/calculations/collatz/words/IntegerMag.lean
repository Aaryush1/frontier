import GrowthDefs

/-!
# Bounds on the three magnitudes of an integer

The integers 2 and 3 are coprime, so the product of their full prime-power
parts of a nonzero integer divides its absolute value. This gives the
three-place product bound without needing all finite places.
-/

namespace Vocabulary
open Finset

lemma mag_nonneg (v : Fin 3) (x : ℚ) : 0 ≤ localMag v x := by
  fin_cases v
  · exact abs_nonneg _
  · change 0 ≤ (padicNorm 2 x : ℝ)
    exact_mod_cast padicNorm.nonneg (p:=2) x
  · change 0 ≤ (padicNorm 3 x : ℝ)
    exact_mod_cast padicNorm.nonneg (p:=3) x

lemma mag_pos (v : Fin 3) {x : ℚ} (hx : x ≠ 0) : 0 < localMag v x := by
  fin_cases v
  · change 0 < |(x:ℝ)|
    exact abs_pos.mpr (by exact_mod_cast hx)
  · change 0 < (padicNorm 2 x : ℝ)
    rw [padicNorm.eq_zpow_of_nonzero hx]
    positivity
  · change 0 < (padicNorm 3 x : ℝ)
    rw [padicNorm.eq_zpow_of_nonzero hx]
    positivity

lemma mag_mul (v : Fin 3) (x y : ℚ) :
    localMag v (x*y) = localMag v x * localMag v y := by
  fin_cases v <;> simp [abs_mul]

lemma mag_pow (v : Fin 3) (x : ℚ) (k : ℕ) :
    localMag v (x^k) = (localMag v x)^k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    fin_cases v
    · change |((1:ℚ):ℝ)| = 1
      norm_num
    · change (padicNorm 2 1 : ℝ) = 1
      rw [padicNorm.one,Rat.cast_one]
    · change (padicNorm 3 1 : ℝ) = 1
      rw [padicNorm.one,Rat.cast_one]
  | succ k ih => rw [pow_succ,mag_mul,ih,pow_succ]

lemma mag_add (v : Fin 3) (x y : ℚ) :
    localMag v (x+y) ≤ 2 * max (localMag v x) (localMag v y) := by
  rw [two_mul]
  refine le_trans (b := localMag v x + localMag v y) ?_
    (add_le_add (le_max_left _ _) (le_max_right _ _))
  fin_cases v
  · change |((x+y:ℚ):ℝ)| ≤ |(x:ℝ)| + |(y:ℝ)|
    rw [Rat.cast_add]
    exact abs_add_le _ _
  · change (padicNorm 2 (x+y) : ℝ) ≤ (padicNorm 2 x:ℝ) + (padicNorm 2 y:ℝ)
    exact_mod_cast padicNorm.triangle_ineq (p:=2) x y
  · change (padicNorm 3 (x+y) : ℝ) ≤ (padicNorm 3 x:ℝ) + (padicNorm 3 y:ℝ)
    exact_mod_cast padicNorm.triangle_ineq (p:=3) x y

lemma local_upper_padic (x : ℤ) {v : Fin 3} (hv : v ≠ 0) :
    localMag v (x:ℚ) ≤ 1 := by
  rw [localMag,if_neg hv]
  split
  · exact_mod_cast padicNorm.of_int (p:=2) x
  · exact_mod_cast padicNorm.of_int (p:=3) x

lemma local_upper {x : ℤ} {R : ℕ} (hb : x.natAbs ≤ 2^R) (v : Fin 3) :
    localMag v (x:ℚ) ≤ (2:ℝ)^R := by
  by_cases hv : v = 0
  · have he : localMag 0 (x:ℚ) = (x.natAbs:ℝ) := by simp
    rw [hv,he]
    exact_mod_cast hb
  exact (local_upper_padic x hv).trans (one_le_pow₀ (by norm_num))

private lemma mag_int_expr {x : ℤ} (hx : x ≠ 0) (p : ℕ) :
    (padicNorm p (x:ℚ) : ℝ) = ((p:ℝ)^(padicValNat p x.natAbs))⁻¹ := by
  rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hx : (x:ℚ) ≠ 0),padicValRat.of_int,
    padicValInt,zpow_neg,zpow_natCast,Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast]

/-- Every other prime has nonpositive log norm on the integers. -/
theorem local_product {x : ℤ} (hx : x ≠ 0) : 1 ≤ ∏ v, localMag v (x:ℚ) := by
  let a := padicValNat 2 x.natAbs
  let b := padicValNat 3 x.natAbs
  have hcop : Nat.Coprime (2^a) (3^b) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hdiv : 2^a * 3^b ∣ x.natAbs := hcop.mul_dvd_of_dvd_of_dvd
    pow_padicValNat_dvd pow_padicValNat_dvd
  have hl := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hdiv
  have he : localMag 0 (x:ℚ) = (x.natAbs:ℝ) := by simp
  rw [Fin.prod_univ_three,he,localMag_two,localMag_three,mag_int_expr hx,mag_int_expr hx,
    mul_assoc,←mul_inv,←div_eq_mul_inv,one_le_div (by positivity)]
  exact_mod_cast hl

lemma local_common {D : ℕ} (hD : 0 < D) (v : Fin 3) (k : ℕ) :
    Real.logb 2 (localMag v ((D:ℚ)*6^k)) =
      Real.logb 2 (localMag v (D:ℚ)) + k * Real.logb 2 (localMag v 6) := by
  rw [mag_mul,mag_pow,Real.logb_mul (mag_pos v (by positivity : (D:ℚ) ≠ 0)).ne'
    (pow_ne_zero _ (mag_pos v (by norm_num : (6:ℚ) ≠ 0)).ne'),Real.logb_pow]

lemma mag_six_product : ∏ v, localMag v 6 = 1 := by
  have h₂ : padicNorm 2 2 = (2:ℚ)⁻¹ := by
    simpa only [Nat.cast_ofNat] using padicNorm.padicNorm_p (by decide : 1 < 2)
  have h₃ : padicNorm 3 3 = (3:ℚ)⁻¹ := by
    simpa only [Nat.cast_ofNat] using padicNorm.padicNorm_p (by decide : 1 < 3)
  have h₂₃ : padicNorm 2 3 = 1 := by
    simpa only [Nat.cast_ofNat] using padicNorm.padicNorm_of_prime_of_ne (by decide : 2 ≠ 3)
  have h₃₂ : padicNorm 3 2 = 1 := by
    simpa only [Nat.cast_ofNat] using padicNorm.padicNorm_of_prime_of_ne (by decide : 3 ≠ 2)
  rw [Fin.prod_univ_three,localMag_inf,localMag_two,localMag_three,
    show (6:ℚ) = 2*3 by norm_num,padicNorm.mul,padicNorm.mul,h₂,h₃,h₂₃,h₃₂]
  norm_num

lemma local_six : ∑ v, Real.logb 2 (localMag v 6) = 0 := by
  rw [←Real.logb_prod univ (fun v ↦ localMag v 6)
    (fun v _ ↦ (mag_pos v (by norm_num : (6:ℚ) ≠ 0)).ne'),mag_six_product,Real.logb_one]

end Vocabulary
