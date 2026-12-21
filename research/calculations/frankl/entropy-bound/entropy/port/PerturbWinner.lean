import Perturb
import PointCover
import PointArithmetic
import Improved

/-!
# Every bounded perturbation retains a high marginal

Under a putative frequency cap of 0.41 the excess at a point of
uniform frequency above 0.4005 already pays for the perturbation.
-/
open Real Finset FranklEntropy YZCertificate4005
namespace FranklPoint

private theorem saving_perturb (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 0.6545) :
    7*0.0121 < saving 0.41 q := by
  have hq2 : q^2 ≤ 0.6545^2 := by nlinarith
  have hs : saving 0.41 0.6545 ≤ saving 0.41 q := by
    have h1 : 0 ≤ log (8/5) := log_nonneg (by norm_num)
    have h2 : 0 ≤ log (8/3) := log_nonneg (by norm_num)
    unfold saving
    linarith only [mul_le_mul_of_nonneg_right hq' h1, mul_le_mul_of_nonneg_right hq2 h1,
      mul_le_mul_of_nonneg_right hq2 h2]
  refine lt_of_lt_of_le ?_ hs
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  unfold saving
  rw [log_div (by norm_num : (8:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
      log_div (by norm_num : (8:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
      log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0),
      log_div (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0), h8, h4]
  linarith only [log_two_gt_d9,log_three_gt_d9,log_five_lt_d9]

theorem perturb_winner {n : ℕ} (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) (hf : ∀ i, elementFreq F i ≤ 0.41)
    (w : Finset (Fin n) → ℝ) (hw : ∀ x ∈ F, w x ∈ Set.Icc (0:ℝ) 1) :
    ∃ i : Fin n, 0.4005 < ∑ x ∈ F.filter (i ∈ ·), perturb F w x := by
  have hF := card_pos.mp (card_pos_of_hasNonemptySet hne)
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  obtain ⟨i, hi⟩ := Frankl4005.frequency F huc hne
  by_contra! h
  have hno (j) : (∑ x ∈ F.filter (j ∈ ·), perturb F w x) ≤ 4005/10000 := by
    linarith [h j]
  have hp := perturb_prob F w hF hw
  have hh := point_of_cover cert4005 F (perturb F w) hp hno huc hF i 0.41
    ((div_le_iff₀ hm).mp (hf i))
  let q := 1 - ∑ x ∈ F.filter (i ∈ ·), perturb F w x
  have hq0 : 0 ≤ q := by unfold q; linarith [h i]
  have hq : q ≤ 0.6545 := by
    have he := perturb_event F w hF hw _ (filter_subset (i ∈ ·) F)
    unfold elementFreq at hi
    unfold q
    linarith
  linarith only [hh, perturb_entropy F w hF hw, saving_perturb q hq0 hq]

end FranklPoint
#print axioms FranklPoint.perturb_winner
