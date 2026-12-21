import Damped

/-!
# A summable majorant for the persistent part of the frequency
-/

open Finset Real Filter
open scoped Classical Topology
namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

lemma density_residual (h : ℕ) : gainDensity true h ≤ residual h := by
  have hh := (gainDensity_bound true h).2
  have hu : (2:ℝ)^h ≤ 4^h := pow_le_pow_left₀ (by norm_num) (by norm_num) h
  rw [residual, le_div_iff₀ (by positivity),mul_comm]
  apply (mul_le_mul_of_nonneg_right hu (gainDensity_nonneg _ _)).trans
  linarith [sq_nonneg (h:ℝ)]

def capped (N h : ℕ) := min (frequency (amplified h) N) (residual h)

lemma capped_nonneg (N h : ℕ) : 0 ≤ capped N h :=
  le_min (by unfold frequency; positivity) (residual_pos _).le

lemma capped_limit (h : ℕ) :
    Tendsto (fun N ↦ capped N h) atTop (𝓝 (gainDensity true h)) := by
  have h1 := gainDensity_spec true h
  rw [access_ordinary] at h1
  have hx := h1.min (tendsto_const_nhds (x:=residual h))
  rw [min_eq_left (density_residual h)] at hx
  exact hx

variable {w : ℕ → ℝ}

lemma limit_polynomial {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) :
    Tendsto (fun h : ℕ ↦ ((h:ℝ)+8)^2 * r^h) atTop (𝓝 0) := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2 h0 hr
  have hu := tendsto_pow_const_mul_const_pow_of_lt_one 1 h0 hr
  have hv := tendsto_pow_atTop_nhds_zero_of_lt_one h0 hr
  have hw := (ht.add (hu.const_mul 16)).add (hv.const_mul 64)
  simp only [mul_zero,add_zero] at hw
  exact hw.congr' (Eventually.of_forall fun h ↦ by dsimp only; ring)

lemma majorized (hw : Tendsto (relative w) atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, ‖w h‖ ≤ C * (3/2:ℝ)^h := by
  have hb := base_pos
  have hh := limit_polynomial (by positivity : 0 ≤ base/(3/2)) (by
    rw [div_lt_iff₀ (by norm_num : (0:ℝ)<3/2)]
    linarith [base_lt])
  have hu := hw.mul hh
  rw [mul_zero] at hu
  obtain ⟨C,hC,hc⟩ := finite_bound hu
  refine ⟨C,hC,fun h ↦ ?_⟩
  rw [←div_le_iff₀ (by positivity)]
  apply le_trans _ (hc h)
  rw [relative,div_pow base]
  have hv := weight_pos (3/2) h
  field_simp
  exact mul_le_mul_of_nonneg_left (weight_sq h) (norm_nonneg (w h))

lemma majorant (hw : Tendsto (relative w) atTop (𝓝 0)) :
    Summable (fun h ↦ ‖w h‖ * residual h) := by
  obtain ⟨C,hC,hc⟩ := majorized hw
  apply (residual_geometric.mul_left C).of_nonneg_of_le
  · intro h
    exact mul_nonneg (norm_nonneg _) (residual_pos _).le
  intro h
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc h) (residual_pos _).le

lemma dominated (hw : Tendsto (relative w) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑' h, ‖w h‖ * |capped N h - gainDensity true h|) atTop (𝓝 0) := by
  let f (N h : ℕ) := ‖w h‖ * |capped N h - gainDensity true h|
  have hl (h : ℕ) : Tendsto (fun N ↦ f N h) atTop (𝓝 0) := by
    have hh := ((capped_limit h).sub_const (gainDensity true h)).abs.const_mul ‖w h‖
    rw [sub_self,abs_zero,mul_zero] at hh
    exact hh
  have hb (N h : ℕ) : ‖f N h‖ ≤ ‖w h‖ * residual h := by
    unfold f
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    rw [abs_le]
    have hc : capped N h ≤ residual h := min_le_right _ _
    constructor
    · linarith [capped_nonneg N h,density_residual h]
    linarith [gainDensity_nonneg true h]
  have hs := tendsto_tsum_of_dominated_convergence (f:=f) (g:=fun _ ↦ 0)
    (majorant hw) hl (Eventually.of_forall hb)
  rw [tsum_zero] at hs
  exact hs

end
end CollatzVisits.Critical.Edge.Synchronous
