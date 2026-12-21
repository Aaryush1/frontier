import ClipScalar
import Clipping
import OutputCover
import PerturbWinner

/-!
# A finite bound from clipping the mean posterior output

After dilution to the certified threshold, form one average output
distribution. Clip the scaled output density and slightly reduce the input
weight on rows where it is high. The guaranteed high marginal under this
perturbation forces a positive entropy deficit in the original dilution.
-/
open Real Finset FranklEntropy YZCertificate4005
namespace FranklPoint

theorem clip_bound {n : ℕ} (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) (h0 : ∅ ∈ F) {d M : ℝ} (hd : 4005/10000 ≤ d)
    (hd1 : d ≤ 0.41) (hM : (F.card : ℝ) ≤ M) (hmax : ∀ i, elementFreq F i ≤ d)
    (t : ℝ) (ht : 1 < t) :
    log t * (liftProb 0.4005-d) - (t-1)*(d-0.4005)*(50/11) ≤
      (1-d)*loss M (4005/10000 / d) := by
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
  obtain ⟨k, hk⟩ := perturb_winner F huc hne (fun x => (hmax x).trans hd1) w hw
  let B := F.filter (k ∈ ·)
  let f := elementFreq F k
  let u := ∑ x ∈ B, Q x
  let q := (t-1)*av F w
  let H := spill F Q t
  have hq : 0 ≤ q := mul_nonneg (sub_nonneg.mpr ht.le)
    (div_nonneg (sum_nonneg fun x hx => (hw x hx).1) hm0.le)
  have hs : (∑ x ∈ B, w x)/F.card ≤ av F w * f + (f-0.4005)*(50/11) := by
    rw [perturb_sum] at hk
    unfold f B elementFreq
    linarith only [hk]
  have he : log t * u ≤ H + f*q + (t-1)*(f-0.4005)*(50/11) := by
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
  exact clip_combine ht (by linarith) (hmax k) (mul_nonneg ha.le (elementFreq_nonneg F k))
    hpc hpf hq hl he (by unfold H spill q w; ring)
    ((clip_cost t F _ Q hF ht ho).trans hlt)

def clip_condition (d M : ℝ) : Prop :=
  ∃ t : ℝ, 1 < t ∧ (1-d)*loss M (4005/10000 / d) <
    log t * (liftProb 0.4005-d) - (t-1)*(d-0.4005)*(50/11)

theorem clip_at_fin {n : ℕ} (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) (h0 : ∅ ∈ F) {d M : ℝ} (hd : 4005/10000 ≤ d)
    (hd1 : d ≤ 0.41) (hM : (F.card : ℝ) ≤ M) (hc : clip_condition d M) :
    ∃ i, d < elementFreq F i := by
  by_contra! h
  obtain ⟨t, ht, hev⟩ := hc
  exact hev.not_ge (clip_bound F huc hne h0 hd hd1 hM h t ht)

variable {α : Type*} [DecidableEq α]

theorem clip_finite_with_empty (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) (h0 : ∅ ∈ F) {d M : ℝ} (hd : 4005/10000 ≤ d) (hd1 : d ≤ 0.41)
    (hM : (F.card : ℝ) ≤ M) (hc : clip_condition d M) :
    ∃ i, d < elementFreq F i := by
  let U := F.biUnion id
  let n := Fintype.card ↥U
  let e : Fin n ≃ ↥U := (Fintype.equivFin ↥U).symm
  let code (s : Finset α) := univ.filter (fun j : Fin n => (e j).val ∈ s)
  have hmem (s : Finset α) (x : ↥U) : e.symm x ∈ code s ↔ x.val ∈ s := by
    simp [code]
  have hinj : Set.InjOn code F := by
    intro s hs t ht hst
    ext x
    by_cases hx : x ∈ U
    · exact (hmem s ⟨x, hx⟩).symm.trans (hst ▸ hmem t ⟨x, hx⟩)
    · exact ⟨fun hy => False.elim (hx (mem_biUnion.mpr ⟨s, hs, hy⟩)),
          fun hy => False.elim (hx (mem_biUnion.mpr ⟨t, ht, hy⟩))⟩
  have hcard := card_image_of_injOn hinj
  have huc' : IsUnionClosed (F.image code) := by
    intro s hs t ht
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hs
    obtain ⟨y, hy, rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨_, huc _ hx _ hy, by ext; simp [code]⟩
  have hne' : HasNonemptySet (F.image code) := by
    obtain ⟨s, hs, x, hx⟩ := hne
    have hu : x ∈ U := mem_biUnion.mpr ⟨s, hs, hx⟩
    exact ⟨_, mem_image_of_mem code hs, _, (hmem s ⟨x, hu⟩).mpr hx⟩
  have h0' : ∅ ∈ F.image code := mem_image.mpr ⟨_,h0,by simp [code]⟩
  obtain ⟨j, hj⟩ := clip_at_fin (F.image code) huc' hne' h0' hd hd1 (by rwa [hcard]) hc
  refine ⟨(e j).val, hj.trans_le ?_⟩
  have hsub : (F.image code).filter (j ∈ ·) ⊆ (F.filter ((e j).val ∈ ·)).image code := by
    intro s hs
    obtain ⟨h, hj'⟩ := mem_filter.mp hs
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,(mem_filter.mp hj').2⟩,rfl⟩
  unfold elementFreq
  rw [hcard]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_le_card hsub).trans card_image_le)
    (by positivity)

theorem clip_frequency (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) {d M : ℝ} (hd : 4005/10000 ≤ d) (hd1 : d ≤ 0.41)
    (hM : ((insert ∅ F).card : ℝ) ≤ M) (hc : clip_condition d M) :
    ∃ i, d < elementFreq F i := by
  have hu : IsUnionClosed (insert ∅ F) := by
    intro s hs t ht
    rcases mem_insert.mp hs with rfl|hs
    · simpa using ht
    rcases mem_insert.mp ht with rfl|ht
    · rw [union_empty]; exact mem_insert_of_mem hs
    exact mem_insert_of_mem (huc _ hs _ ht)
  have hn : HasNonemptySet (insert ∅ F) := by
    obtain ⟨s,hs,h⟩ := hne
    exact ⟨s,mem_insert_of_mem hs,h⟩
  obtain ⟨i,hi⟩ := clip_finite_with_empty _ hu hn (mem_insert_self _ _) hd hd1 hM hc
  refine ⟨i, hi.trans_le ?_⟩
  unfold elementFreq
  rw [show (insert ∅ F).filter (i ∈ ·) = F.filter (i ∈ ·) by
        ext t
        simp only [mem_filter,mem_insert]
        exact ⟨fun ⟨ht,hi⟩ => ⟨ht.resolve_left (nonempty_iff_ne_empty.mp ⟨i,hi⟩),hi⟩,
          fun ⟨ht,hi⟩ => ⟨Or.inr ht,hi⟩⟩]
  exact div_le_div_of_nonneg_left (by positivity)
    (by exact_mod_cast card_pos_of_hasNonemptySet hne)
    (by exact_mod_cast card_le_card (subset_insert (∅ : Finset α) F))

theorem clip_finite_frequency (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) {d M : ℝ} (hd : 4005/10000 ≤ d) (hd1 : d ≤ 0.41)
    (hM : ((insert ∅ F).card : ℝ) ≤ M) (u k : ℕ) (hu0 : 0 < u) (htest : clip_test d M u k) :
    ∃ i, d < elementFreq F i := by
  have hm : (1:ℝ) ≤ (insert ∅ F).card :=
    by exact_mod_cast card_pos.mpr (show (insert ∅ F).Nonempty from ⟨∅, mem_insert_self _ _⟩)
  exact clip_frequency F huc hne hd hd1 hM ⟨2^u, one_lt_pow₀ (by norm_num) hu0.ne',
    clip_test_sound hd hd1 (hm.trans hM) u k htest⟩

end FranklPoint
#print axioms FranklPoint.clip_bound
#print axioms FranklPoint.clip_finite_frequency
