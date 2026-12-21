import Envelope

/-!
# The error term shared by all thresholds

Reverse the sum over h below bit length k. The distance j from the
largest possible threshold then provides a summable geometric majorant.
-/
open Finset Real Filter
open scoped Classical Topology
namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

def relative (w : ℕ → ℝ) (h : ℕ) := ‖w h‖ / (base^h * weight (3/2) h)

lemma relative_nonneg (w : ℕ → ℝ) (h : ℕ) : 0 ≤ relative w h :=
  div_nonneg (norm_nonneg _) (mul_pos (pow_pos base_pos _) (weight_pos _ _)).le

lemma band_large : Tendsto band atTop atTop := by
  apply tendsto_atTop.2
  intro d
  filter_upwards [eventually_ge_atTop (2^d)] with N hN
  exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hN.trans (band_upper N).le))

lemma finite_bound {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, w h ≤ C := by
  obtain ⟨C,hC⟩ := hw.isBoundedUnder_le.bddAbove_range
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun h ↦ le_trans (hC (Set.mem_range_self h)) (le_max_right _ _)⟩

def reverseTerm (w : ℕ → ℝ) (k j : ℕ) :=
  if j < k then ‖w (k-1-j)‖ * transient k else 0

lemma reverse_bound (w : ℕ → ℝ) (k j : ℕ) :
    reverseTerm w k j ≤ 4*localAllowance*(base⁻¹)^j * relative w (k-1-j) := by
  have hb := base_pos
  have ha := localAllowance_pos
  have hn := relative_nonneg w (k-1-j)
  by_cases hj : j < k
  · let h := k-1-j
    have he : k=h+1+j := by unfold h;omega
    have hh : weight (3/2) h ≤ weight (3/2) k := by
      unfold weight
      gcongr
      omega
    have hu := weight_pos (3/2) h
    have hv := weight_pos (3/2) k
    rw [reverseTerm,if_pos hj,transient,relative,inv_pow]
    change ‖w h‖ * _ ≤ _ * (‖w h‖ / (base^h*weight (3/2) h))
    rw [show base^k = base^h*base*base^j by rw [he,pow_add,pow_succ]]
    field_simp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hh.trans (le_mul_of_one_le_right hv.le base_gt.le)) (norm_nonneg _)
  rw [reverseTerm,if_neg hj]
  positivity

variable {w : ℕ → ℝ}

lemma reverse_limit (hw : Tendsto (relative w) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun k ↦ reverseTerm w k j) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ ↦ k-1-j) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop (a+1+j)] with k hk using by omega
  have hu := (hw.comp ht).const_mul (4*localAllowance*(base⁻¹)^j)
  rw [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu _
    (fun k ↦ reverse_bound w k j)
  intro k
  dsimp only
  unfold reverseTerm
  split
  · exact mul_nonneg (norm_nonneg _) (transient_pos _).le
  exact le_rfl

lemma disappearing (hw : Tendsto (relative w) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ h ∈ range k, ‖w h‖ * transient k) atTop (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := finite_bound hw
  have hb := base_pos
  have ha := localAllowance_pos
  have hh := summable_geometric_of_lt_one (inv_nonneg.mpr hb.le) (inv_lt_one_of_one_lt₀ base_gt)
  have hlim := tendsto_tsum_of_dominated_convergence (f:=reverseTerm w) (g:=fun _ ↦ 0)
    ((hh.mul_left (4*localAllowance)).mul_right C) (reverse_limit hw)
    (Eventually.of_forall (fun k j ↦ by
      rw [norm_of_nonneg (show 0 ≤ reverseTerm w k j by
        unfold reverseTerm
        split
        · exact mul_nonneg (norm_nonneg _) (transient_pos _).le
        exact le_rfl)]
      exact (reverse_bound w k j).trans (mul_le_mul_of_nonneg_left (hc _) (by positivity))))
  rw [tsum_zero] at hlim
  apply hlim.congr'
  apply Eventually.of_forall
  intro k
  dsimp only
  rw [tsum_eq_sum (s:=range k) (fun j hj ↦ by
    rw [reverseTerm,if_neg (mt mem_range.mpr hj)])]
  rw [←sum_range_reflect (fun h ↦ ‖w h‖ * transient k) k]
  exact sum_congr rfl fun j hj ↦ if_pos (mem_range.mp hj)

end
end CollatzVisits.Critical.Edge.Synchronous
