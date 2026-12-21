import GrowthRates

/-!
# The ordinary triangle inequality becomes a maximum in the limit
-/
noncomputable section
namespace Vocabulary
open Filter Topology

private lemma growth_sum (v : Fin 3) (f g : ℕ → ℚ) (N : ℕ → ℕ) (n : ℕ)
    (hf : f n ≠ 0) (_hg : g n ≠ 0) (hz : f n + g n ≠ 0) :
    growth N v (fun n => f n+g n) n ≤ (1:ℝ)/(N n:ℝ) +
      max (growth N v f n) (growth N v g n) := by
  have ht := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (mag_pos v hz) (mag_add v (f n) (g n))
  rw [Real.logb_mul (by norm_num : (2:ℝ) ≠ 0)
      (lt_of_lt_of_le (mag_pos v hf) (le_max_left _ _)).ne',
    Real.logb_self_eq_one (by norm_num)] at ht
  unfold growth
  have hn : (0:ℝ) ≤ N n := by positivity
  rcases le_total (localMag v (f n)) (localMag v (g n)) with h|h
  · rw [max_eq_right h] at ht
    apply le_trans (div_le_div_of_nonneg_right ht hn)
    rw [add_div]
    exact add_le_add le_rfl (le_max_right _ _)
  · rw [max_eq_left h] at ht
    apply le_trans (div_le_div_of_nonneg_right ht hn)
    rw [add_div]
    exact add_le_add le_rfl (le_max_left _ _)

lemma speed_add {N : ℕ → ℕ} (hN : Tendsto N horizon atTop) (v : Fin 3)
    (x y : BoundaryField) (hm : Moderate N x) (hm' : Moderate N y)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : x+y ≠ 0) :
    speed N v (x+y) ≤ max (speed N v x) (speed N v y) := by
  induction x, y using Germ.inductionOn₂ with
  | _ f g =>
    have ht := (small_const hN 1).add
      ((speed_tendsto hN v f hm).max (speed_tendsto hN v g hm'))
    rw [zero_add] at ht
    have hu := speed_tendsto hN v (fun n => f n+g n) (hm.add hm' hN)
    apply le_of_tendsto_of_tendsto hu ht
    filter_upwards [germ_nz hx,germ_nz hy,germ_nz (f:=fun n => f n+g n) hz] with n hf hg h
    exact growth_sum v f g N n hf hg h

end Vocabulary
