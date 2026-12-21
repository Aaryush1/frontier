import GrowthRates
import HeightTerms
import IndependentHeight
import PowerMag

/-!
# Uniform height bound for sums with few distinct coefficients

Compare the two local logarithms before taking the limit. This avoids
the need to take a separate limit of the moving exponent t/N.
-/
noncomputable section
namespace Vocabulary
open Filter Topology

namespace LargeHeight

variable {q H L : ℕ}

lemma coefficient_bound (h : LargeHeight q H L) (v : Fin 3) (i : Fin h.r)
    (hi : integral (h.c i) ≠ 0) :
    speed h.N v (integral (h.c i)) ≤ allowance H v := by
  apply le_of_tendsto (speed_tendsto h.tendsto v (fun n => (h.c i n:ℚ)) (h.moderate_coeff i))
  filter_upwards [germ_nz (f:=fun n => (h.c i n:ℚ)) hi] with n hn
  by_cases hv : v = 0
  · rw [allowance,if_pos hv]
    exact growth_int_upper (h.hN n) (h.hc i n) v
  rw [allowance,if_neg hv]
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  have hu := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (mag_pos v hn) (local_upper_padic (h.c i n) hv)
  simpa only [Real.logb_one] using hu

lemma relative_bound (h : LargeHeight q H L) (i : Fin h.r) :
    speed h.N 0 (movingPower (h.a i) (h.b i)) - speed h.N 1 (movingPower (h.a i) (h.b i)) ≤
      speed h.N 0 h.total - speed h.N 1 h.total - L := by
  let f := fun n => (2:ℚ)^(h.a i n) * 3^(h.b i n)
  let z := fun n => (2:ℚ)^(h.t n) * (h.y n:ℚ)
  have hm : Moderate h.N (↑z) := by
    change Moderate h.N (↑(fun n => (2:ℚ)^(h.t n) * (h.y n:ℚ)))
    rw [← h.total_eq]
    exact (moderateAlgebra h.tendsto).sum_mem fun i _ =>
      (h.moderate_moving i).mul (h.moderate_coeff i)
  have hf := fun v => speed_tendsto h.tendsto v f (h.moderate_moving i)
  have hz := fun v => speed_tendsto h.tendsto v z hm
  rw [h.total_eq]
  apply le_of_tendsto_of_tendsto ((hf 0).sub (hf 1)) (((hz 0).sub (hz 1)).sub_const (L:ℝ))
  filter_upwards with n
  have hp : (0:ℝ) < h.N n := by exact_mod_cast (show 0 < h.N n from h.hN n)
  have hu := power_mag_upper _ _ _ (h.hab i n)
  have hl := power_mag_lower (h.t n) _ _ (h.hy n)
  rw [Nat.cast_mul] at hl
  simp only [growth,f,z,← sub_div]
  rw [le_sub_iff_add_le,le_div_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  exact (add_le_add hu le_rfl).trans hl

end LargeHeight
end Vocabulary
