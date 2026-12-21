import Exchange

/-!
# Exchange at the critical ratio, with powers of the threshold index
-/
open Real Filter
open scoped Classical Topology

namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

lemma damped {s r : ℝ} (hs : s < 3/2) (hr : |r| ≤ base) :
    Tendsto (relative (fun h ↦ r^h * ((h:ℝ)+8)^s)) atTop (𝓝 0) := by
  have ht : Tendsto (fun h : ℕ ↦ (h:ℝ)+8) atTop atTop :=
    tendsto_atTop_mono (f:=fun h : ℕ ↦ (h:ℝ)) (fun h ↦ le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hh := ((tendsto_rpow_atTop (sub_pos.mpr hs)).comp ht).inv_tendsto_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (relative_nonneg _)
  intro h
  dsimp only [Pi.inv_apply,Function.comp_apply]
  rw [relative,weight,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (by positivity :
    0 < ((h:ℝ)+8)^s),← Real.rpow_neg (by positivity : 0 ≤ (h:ℝ)+8),neg_sub,
    Real.rpow_sub (by positivity)]
  have hb := base_pos
  field_simp
  exact pow_le_pow_left₀ (abs_nonneg _) hr h

/-- Convergence holds for all real weights with absolute value at most
2^(1−exponent), including equality, with a power correction of any order s < 3/2. -/
theorem corrected {s r : ℝ} (hs : s < 3/2) (hr : |r| ≤ base) :
    Tendsto (fun N ↦ ∑' h : ℕ, r^h * ((h:ℝ)+8)^s * frequency (amplified h) N)
      atTop (𝓝 (∑' h : ℕ, r^h * ((h:ℝ)+8)^s * gainDensity true h)) :=
  interchange (damped hs hr)

theorem empirical {r : ℝ} (hr : |r| ≤ base) :
    Tendsto (gainMoment r) atTop (𝓝 (expectedGain r)) := by
  have hh := corrected (by norm_num : (0:ℝ) < 3/2) hr
  simp only [Real.rpow_zero,mul_one] at hh
  exact hh.congr' (Eventually.of_forall (finite_tsum r))

theorem critical :
    Tendsto (gainMoment (2^(1-exponent))) atTop (𝓝 (expectedGain (2^(1-exponent)))) := by
  rw [←base_exp]
  exact empirical (le_of_eq (abs_of_pos base_pos))

end
end CollatzVisits.Critical.Edge.Synchronous

#print axioms CollatzVisits.Critical.Edge.Synchronous.corrected
#print axioms CollatzVisits.Critical.Edge.Synchronous.empirical
#print axioms CollatzVisits.Critical.Edge.Synchronous.critical
