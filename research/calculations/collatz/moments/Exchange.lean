import MainTerm

/-!
# Interchanging the threshold sum and the height limit

The theorem controls the weighted sum of absolute errors and therefore
also bounds arbitrary changes of sign in the summands.
-/

open Finset Real Filter
open scoped Classical Topology
namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

variable {w : ℕ → ℝ}

def err (w : ℕ → ℝ) (N h : ℕ) :=
  ‖w h‖ * |frequency (amplified h) N - gainDensity true h|

def lowErr (w : ℕ → ℝ) (N h : ℕ) :=
  ‖w h‖ * |capped N h - gainDensity true h|

def excess (w : ℕ → ℝ) (N h : ℕ) :=
  if h < band N then ‖w h‖ * transient (band N) else 0

lemma lowErr_summable (hw : Tendsto (relative w) atTop (𝓝 0)) (N : ℕ) :
    Summable (lowErr w N) := by
  apply (majorant hw).of_nonneg_of_le
  · intro h
    unfold lowErr
    positivity
  intro h
  unfold lowErr
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hc : capped N h ≤ residual h := min_le_right _ _
  rw [abs_le]
  constructor
  · linarith [capped_nonneg N h,density_residual h]
  linarith [gainDensity_nonneg true h]

lemma excess_summable (w : ℕ → ℝ) (N : ℕ) : Summable (excess w N) :=
  summable_of_ne_finset_zero (s:=range (band N)) (fun _ hh ↦ if_neg (mt mem_range.mpr hh))

lemma err_le (w : ℕ → ℝ) (N h : ℕ) :
    err w N h ≤ lowErr w N h + excess w N h := by
  rw [err,lowErr,excess]
  by_cases hh : h < band N
  · rw [if_pos hh,←mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hhi := access_bound N h
    have ht := transient_pos (band N)
    have hb : capped N h ≤ frequency (amplified h) N := min_le_left _ _
    have ha : frequency (amplified h) N ≤ capped N h + transient (band N) := by
      unfold capped
      rcases le_total (frequency (amplified h) N) (residual h) with he|he
      · rw [min_eq_left he]
        linarith
      rw [min_eq_right he]
      linarith
    rw [abs_le]
    constructor
    · linarith [neg_le_abs (capped N h - gainDensity true h)]
    linarith [le_abs_self (capped N h - gainDensity true h)]
  rw [if_neg hh,capped,support N h (le_of_not_gt hh),min_eq_left (residual_pos _).le,add_zero]

lemma err_summable (hw : Tendsto (relative w) atTop (𝓝 0)) (N : ℕ) :
    Summable (err w N) := by
  apply ((lowErr_summable hw N).add (excess_summable w N)).of_nonneg_of_le _ (err_le w N)
  intro h
  unfold err
  positivity

theorem variation (hw : Tendsto (relative w) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑' h, ‖w h‖ * |frequency (amplified h) N - gainDensity true h|)
      atTop (𝓝 0) := by
  have hex : Tendsto (fun N ↦ ∑' h, excess w N h) atTop (𝓝 0) := by
    apply ((disappearing hw).comp band_large).congr'
    apply Eventually.of_forall
    intro N
    dsimp only [Function.comp_apply]
    rw [tsum_eq_sum (s:=range (band N)) (fun h hh ↦ by
      rw [excess,if_neg (mt mem_range.mpr hh)])]
    exact sum_congr rfl fun h hh ↦ (if_pos (mem_range.mp hh)).symm
  have ht := (dominated hw).add hex
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro N
    exact tsum_nonneg fun h ↦ by positivity
  intro N
  change ∑' h, err w N h ≤ (∑' h, lowErr w N h) + ∑' h, excess w N h
  rw [←(lowErr_summable hw N).tsum_add (excess_summable w N)]
  exact (err_summable hw N).tsum_le_tsum (err_le w N)
    ((lowErr_summable hw N).add (excess_summable w N))

theorem interchange (hw : Tendsto (relative w) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∑' h, w h * frequency (amplified h) N)
      atTop (𝓝 (∑' h, w h * gainDensity true h)) := by
  have hs : Summable (fun h ↦ w h * gainDensity true h) := by
    apply (majorant hw).of_norm_bounded
    intro h
    rw [norm_mul, norm_of_nonneg (gainDensity_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (density_residual h) (norm_nonneg _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (variation hw)
    (fun _ ↦ norm_nonneg _)
  intro N
  have hf : Summable (fun h ↦ w h * frequency (amplified h) N) := by
    apply summable_of_ne_finset_zero (s:=range (band N))
    intro h hh
    rw [support N h (le_of_not_gt (mt mem_range.mpr hh)),mul_zero]
  dsimp only
  rw [←hf.tsum_sub hs]
  refine (norm_tsum_le_tsum_norm ((hf.sub hs).norm)).trans_eq ?_
  apply tsum_congr
  intro h
  rw [←mul_sub,norm_mul,Real.norm_eq_abs (frequency _ _ - _)]

end
end CollatzVisits.Critical.Edge.Synchronous

#print axioms CollatzVisits.Critical.Edge.Synchronous.variation
#print axioms CollatzVisits.Critical.Edge.Synchronous.interchange
