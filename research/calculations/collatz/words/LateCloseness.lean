import ActualScale

/-!
# Exponential accuracy of a shared real approximation

An exponentially small relative error with a linear prefactor leaves
a fixed positive gap between the two normalized logarithms.
-/
noncomputable section
namespace Vocabulary
open Filter Topology

lemma linear_prefactor (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, (2:ℝ)*Real.logb 2 ((R:ℝ)*n + 1) ≤ n := by
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ)<2)).const_mul
    ((R+1:ℝ)^2)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 1] with n h hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : ((R:ℝ)*n+1)^2 ≤ (2:ℝ)^n := by
    have ha : ((R:ℝ)+1)^2 * ((n:ℝ)^2 / 2^n) < 1 := h
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,← mul_pow] at ha
    exact (pow_le_pow_left₀ (by positivity) (by linarith only [h1] :
      (R:ℝ)*n+1 ≤ ((R:ℝ)+1)*n) 2).trans ha.le
  have he := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) h2
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at he
  norm_num at he
  exact he

variable {N : ℕ → ℕ}

theorem exponential_error (hN : Tendsto N horizon atTop) (R : ℕ)
    (f g : ℕ → ℚ) (hf : Moderate N (↑f)) (hg : Moderate N (↑g))
    (hfp : ∀ n, 0 < f n)
    (h : ∀ n, (2:ℚ)^(N n) * |f n - g n| ≤ (R:ℚ)*N n*f n) :
    AtMost (actualScale hN) 0 (speed N 0 (↑f) - 1/2) ((↑f : BoundaryField) - ↑g) := by
  have hm : Moderate N (↑(fun n => f n - g n)) := hf.sub hg hN
  refine ⟨hm,or_iff_not_imp_left.mpr ?_⟩
  intro hn
  apply le_of_tendsto_of_tendsto (speed_tendsto hN 0 (fun n => f n-g n) hm)
    ((speed_tendsto hN 0 f hf).sub_const (1/2:ℝ))
  filter_upwards [hN.eventually (linear_prefactor R),hN.eventually (eventually_gt_atTop 0),
    germ_nz (f:=fun n => f n-g n) hn] with n hl hp hz
  have hfp' := hfp n
  have hr : (2:ℝ)^(N n) * localMag 0 (f n - g n) ≤
      ((R:ℝ)*N n+1)*localMag 0 (f n) := by
    have hq : (2:ℚ)^(N n) * |f n - g n| ≤ ((R:ℚ)*N n+1)*|f n| := by
      rw [abs_of_pos hfp']
      exact (h n).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hfp'.le)
    rw [localMag_inf,localMag_inf]
    exact_mod_cast hq
  have h1 := mag_pos 0 hz
  have hs := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (mul_pos (by positivity) h1) hr
  rw [Real.logb_mul (by positivity) h1.ne',
    Real.logb_mul (by positivity) (mag_pos 0 hfp'.ne').ne',
    Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hs
  change Real.logb 2 (localMag 0 (f n - g n)) / (N n:ℝ) ≤
    Real.logb 2 (localMag 0 (f n)) / (N n:ℝ) - 1/2
  have hpos : (0:ℝ) < N n := by positivity
  field_simp
  linarith only [hl,hs]

end Vocabulary
