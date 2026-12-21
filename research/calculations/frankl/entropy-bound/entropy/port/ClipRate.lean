import ClipFinite

/-!
# An explicit lower bound as a function of family size

Taking the clip parameter to be the square root of the log of the row
count gives a correction proportional to log log(m) / log(m). Both logs
use base e.
-/
open Real Finset FranklEntropy
namespace FranklPoint

private theorem crude_loss {M a : ℝ} (hM : 1 ≤ M) (ha : 0 < a) (ha1 : a ≤ 1) :
    loss M a ≤ (1-a)*log M := by
  have hm : 0 < M := by linarith
  have hp := peak_pos hm ha ha1
  have hpm : peak M a ≤ M := by
    unfold peak
    linarith [mul_le_mul_of_nonneg_right hM ha.le]
  have hl := mul_le_mul_of_nonneg_left (log_le_log hp hpm) (sub_nonneg.mpr ha1)
  have hu : (M-1)*log a + log (peak M a) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ha) (sub_nonneg.mpr hM)
    have h2 := log_le_sub_one_of_pos hp
    unfold peak at *
    linarith only [h1,h2]
  have he : loss M a = (1-a)*log (peak M a) + a/M*((M-1)*log a + log (peak M a)) := by
    unfold loss
    field_simp
    ring
  rw [he]
  exact le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (div_pos ha hm).le hu)) hl

private theorem large_condition (M : ℝ) (hm : 1 ≤ M) (hM : 100 ≤ log M) :
    let d := 0.4005 + 0.04 * log (log M) / log M
    4005/10000 ≤ d ∧ d ≤ 0.41 ∧ clip_condition d M := by
  let L := log M
  have hL : 100 ≤ L := hM
  have hL0 : 0 < L := by linarith
  have hL1 : 1 < L := by linarith
  have hlog := log_pos hL1
  let ε := 0.04 * log L / L
  have hε : 0 < ε := div_pos (by positivity) hL0
  have hel : ε*L = 0.04*log L := div_mul_cancel₀ _ hL0.ne'
  have ht : log L ≤ 0.2*L := by
    have ht := log_le_sub_one_of_pos (div_pos hL0 (by norm_num : (0:ℝ) < 10))
    rw [log_div hL0.ne' (by norm_num), log_ten_eq] at ht
    linarith [log_two_lt_d9,log_five_lt_d9]
  have he1 : ε ≤ 0.008 := by
    apply le_of_mul_le_mul_right _ hL0
    linarith
  let d := 0.4005 + ε
  have hd0 : 0 < d := by unfold d; linarith
  have hdc : 4005/10000 ≤ d := by unfold d; linarith
  have hd1 : d ≤ 0.41 := by unfold d; linarith
  let a := 4005/10000 / d
  have ha : 0 < a := div_pos (by norm_num) hd0
  have ha1 : a ≤ 1 := (div_le_one hd0).mpr hdc
  have hdε : d-0.4005 = ε := by unfold d; ring
  have hcoef : (1-d)*(1-a) ≤ 1.5*ε := by
    have he : 1-a = ε/d := by unfold a; field_simp; linarith
    rw [he, ← mul_div_assoc, div_le_iff₀ hd0]
    linarith only [mul_le_mul_of_nonneg_left (by linarith : 1-d ≤ 1.5*d) hε.le]
  have hcost : (1-d)*loss M a ≤ 0.06*log L := by
    have hv := mul_le_mul_of_nonneg_left (crude_loss hm ha ha1) (by linarith : 0 ≤ 1-d)
    change _ ≤ (1-d)*((1-a)*L) at hv
    linarith only [hv, mul_le_mul_of_nonneg_right hcoef hL0.le,hel]
  have hs : 10 ≤ √L := by nlinarith [sqrt_nonneg L, sq_sqrt hL0.le]
  have hs' : √L-1 ≤ L/10 := by nlinarith [sq_sqrt hL0.le]
  refine ⟨hdc, hd1, √L, by linarith, ?_⟩
  change (1-d)*loss M a < log (√L)*(liftProb 0.4005-d) - (√L-1)*(d-0.4005)*(50/11)
  rw [log_sqrt hL0.le, hdε]
  unfold liftProb
  linarith only [hcost, mul_le_mul_of_nonneg_right hs' hε.le,
    mul_le_mul_of_nonneg_left hd1 hlog.le, hel, hlog]

theorem frequency_rate {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (huc : IsUnionClosed F) (hne : HasNonemptySet F)
    (hm : 100 ≤ log (insert ∅ F).card) :
    ∃ i, 0.4005 + 0.04 * log (log (insert ∅ F).card) / log (insert ∅ F).card <
      elementFreq F i := by
  have h1 : (1:ℝ) ≤ (insert ∅ F).card := by
    exact_mod_cast card_pos.mpr (show (insert ∅ F).Nonempty from ⟨∅, mem_insert_self _ _⟩)
  obtain ⟨hd,hd1,hc⟩ := large_condition _ h1 hm
  exact clip_frequency F huc hne hd hd1 le_rfl hc

end FranklPoint
#print axioms FranklPoint.frequency_rate
