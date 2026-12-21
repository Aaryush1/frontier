import Balance

/-!
# Second clipping bound

If the average clipped weight is small, the first clipping bound certifies
a high frequency after removing this weight from every row. This permits
the full removal in place of the small initial perturbation.
-/
open Real Finset FranklEntropy YZCertificate4005
namespace FranklPoint

theorem delete_bound {n : ℕ} (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) (h0 : ∅ ∈ F) {d M : ℝ} (hd : 4005/10000 ≤ d)
    (hd1 : d ≤ 0.41) (hM : (F.card : ℝ) ≤ M) (hmax : ∀ i, elementFreq F i ≤ d)
    (t U r : ℝ) (ht : 1 < t) (ht2 : 2*log t ≤ t-1)
    (hU : log t ≤ (t-1)*U) (hU1 : U ≤ 0.4005)
    (hr : 1 < r) (htest : thin_test d U r) :
    log t * (liftProb 0.4005-0.4005) - (t-1)*(d-0.4005) ≤
      (1-0.4005)*loss M (4005/10000 / d) := by
  obtain ⟨j, hj⟩ := Frankl4005.frequency F huc hne
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset (Fin n)) (elementFreq F)
    (show (univ : Finset (Fin n)).Nonempty from ⟨j, mem_univ _⟩)
  have hF : F.Nonempty := ⟨∅, h0⟩
  have hm : (1:ℝ) ≤ F.card := by exact_mod_cast card_pos.mpr hF
  have hm0 : (0:ℝ) < F.card := by linarith
  have hi' := hj.trans_le (hi j (mem_univ j))
  have hi0 : 0 < elementFreq F i := by linarith
  have hd0 : 0 < d := by linarith
  let a := 4005/10000 / elementFreq F i
  have ha : 0 < a := div_pos (by norm_num) hi0
  have ha1 : a ≤ 1 := (div_le_one hi0).mpr hi'.le
  have hp := dilute_prob F a h0 ha ha1
  have haeq : a * elementFreq F i = 4005/10000 := div_mul_cancel₀ _ hi0.ne'
  have hno (x) : (∑ y ∈ F.filter (x ∈ ·), dilute F a y) ≤ 4005/10000 := by
    rw [dilute_mass]
    exact (mul_le_mul_of_nonneg_left (hi x (mem_univ x)) ha.le).trans haeq.le
  obtain ⟨Q,ho⟩ := output_of_cover cert4005 F (dilute F a) hp hno huc hF
  let w := clipTest F Q t
  have hw := clip_range F Q t ht ho.prob
  have hspill := clip_event F Q t hF ht ho.prob ∅ (empty_subset _)
  simp only [sum_empty, zero_div, mul_zero, sub_zero] at hspill
  have hu : av F w ≤ U := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
    unfold w
    unfold spill at hspill
    linarith only [hspill,hU]
  have hu1 : av F w < 1 := by linarith
  obtain ⟨k, hk⟩ := thin_winner F huc hne (by linarith : 0.4005 ≤ d) hd1
    hmax w hw U r hu hU1 hr htest
  let B := F.filter (k ∈ ·)
  let f := elementFreq F k
  let u := ∑ x ∈ B, Q x
  let q := (t-1)*av F w
  let H := spill F Q t
  have hs : (∑ x ∈ B, w x)/F.card ≤ f - 0.4005 + 0.4005*av F w := by
    rw [thin_event] at hk
    have hz := (lt_div_iff₀ (sub_pos.mpr hu1)).mp hk
    unfold f B elementFreq
    linarith only [hz]
  have he : log t * u ≤ H + (t-1)*(f-0.4005) + 0.4005*q := by
    have hh : log t * u - (t-1)*((∑ x ∈ B, w x)/F.card) ≤ H :=
      clip_event F Q t hF ht ho.prob B (filter_subset _ _)
    unfold q
    linarith only [hh, mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ht.le)]
  have hl : liftProb (a*f) ≤ u := by
    have h := ho.marginal k
    rw [dilute_mass] at h
    exact h
  have hf : f ≤ elementFreq F i := hi k (mem_univ _)
  have hpc : a*f ≤ 0.4005 := by linarith [mul_le_mul_of_nonneg_left hf ha.le]
  have hpf : 0.4005-a*f ≤ d-f := by
    linarith only [haeq, hmax i, mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hf)]
  have halo : 4005/10000 / d ≤ a := div_le_div_of_nonneg_left (by norm_num) hi0 (hmax i)
  have hlt := (loss_mono hm0 hM ha ha1).trans
    (loss_antitone (hm.trans hM) (div_pos (by norm_num) hd0) halo ha1)
  rw [← dilute_loss F a h0 ha ha1] at hlt
  have hdef : H ≤ loss M (4005/10000 / d) := (clip_cost t F _ Q hF ht ho).trans hlt
  have hH : H + q = log t := by unfold H spill q w; ring
  have hslope : liftProb 0.4005 ≤ u + 2*(d-f) := by
    linarith only [hl,hpf,lift_slope (mul_nonneg ha.le (elementFreq_nonneg F k)) hpc]
  have hf' : f ≤ d := hmax k
  linarith only [hdef, he, hH, mul_le_mul_of_nonneg_left hslope (log_pos ht).le,
    mul_le_mul_of_nonneg_right ht2 (sub_nonneg.mpr hf')]

end FranklPoint
#print axioms FranklPoint.delete_bound
