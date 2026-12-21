import GrowthLimits
import IntegerMag

/-!
# Logarithmic growth of integers and denominators
-/
noncomputable section
namespace Vocabulary
open Filter Topology Finset

variable {N : ℕ → ℕ} {y : ℕ → ℤ}

lemma growth_nonneg (x : ℤ) (m : ℕ) :
    0 ≤ ∑ v, Real.logb 2 (localMag v (x:ℚ)) / (m:ℝ) := by
  by_cases hx : x = 0
  · simp [hx,localMag]
  have hp : (x:ℚ) ≠ 0 := by exact_mod_cast hx
  have h := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) (local_product hx)
  rw [Fin.prod_univ_three,Real.logb_mul
      (mul_pos (mag_pos 0 hp) (mag_pos 1 hp)).ne' (mag_pos 2 hp).ne',
    Real.logb_mul (mag_pos 0 hp).ne' (mag_pos 1 hp).ne'] at h
  rw [← sum_div,Fin.sum_univ_three]
  exact div_nonneg h (by positivity)

lemma growth_int_upper {x : ℤ} {m R : ℕ} (hm : 0 < m)
    (hb : x.natAbs ≤ 2^(R*m)) (v : Fin 3) :
    Real.logb 2 (localMag v (x:ℚ)) / (m:ℝ) ≤ R := by
  by_cases hx : x = 0
  · simp [hx,localMag]
  have hp : (x:ℚ) ≠ 0 := by exact_mod_cast hx
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m)]
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (mag_pos v hp) (local_upper hb v)
  simpa only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),
    mul_one,Nat.cast_mul] using h

lemma tendsto_integer (hN : Tendsto N horizon atTop) (v : Fin 3) {R : ℕ}
    (hb : ∀ᶠ n in horizon, (y n).natAbs ≤ 2^(R*N n)) :
    Tendsto (growth N v (fun n => (y n:ℚ))) horizon (𝓝 (speed N v (integral y))) := by
  apply tendsto_nhds_limUnder
  apply compact_tendsto (a:=-(2:ℝ)*R) (b:=R)
  filter_upwards [hb,hN.eventually (eventually_gt_atTop 0)] with n hn hp
  have lower := growth_nonneg (y n) (N n)
  have upper := growth_int_upper hp hn
  rw [Fin.sum_univ_three] at lower
  refine ⟨?_,upper v⟩
  unfold growth
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl|rfl|rfl <;>
    linarith only [lower,upper 0,upper 1,upper 2]

lemma integer_total (hN : Tendsto N horizon atTop) {R : ℕ}
    (hb : ∀ᶠ n in horizon, (y n).natAbs ≤ 2^(R*N n)) :
    0 ≤ ∑ v, speed N v (integral y) := by
  apply ge_of_tendsto (tendsto_finsetSum _ (fun v _ => tendsto_integer hN v hb))
  exact .of_forall fun n => growth_nonneg (y n) (N n)

lemma tendsto_common (hN : Tendsto N horizon atTop) (v : Fin 3) (D C : ℕ) (hD : 0 < D) :
    Tendsto (growth N v (fun n => (D:ℚ)*6^(C*N n))) horizon
      (𝓝 ((C:ℝ) * Real.logb 2 (localMag v 6))) := by
  have ht := (small_const hN (Real.logb 2 (localMag v D))).add
    (tendsto_const_nhds (x:=((C:ℝ) * Real.logb 2 (localMag v 6))))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  unfold growth
  rw [local_common hD,Nat.cast_mul]
  have h : (N n:ℝ) ≠ 0 := by positivity
  field_simp

lemma common_balance (hN : Tendsto N horizon atTop) (D C : ℕ) (hD : 0 < D) :
    ∑ v, speed N v (common N D C) = 0 := by
  have h (v : Fin 3) : speed N v (common N D C) = (C:ℝ)*Real.logb 2 (localMag v 6) :=
    speed_eq v (tendsto_common hN v D C hD)
  simp only [h,← mul_sum,local_six,mul_zero]

end Vocabulary
