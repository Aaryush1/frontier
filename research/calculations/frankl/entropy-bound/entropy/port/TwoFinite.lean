import TwoSelection
import TwoArithmetic
import TwoCover

/-!
# Two-point finite-family theorem

The reduction to finite ordinals follows PointFinite.lean, with a second
point selected inside a closed subfamily before applying the entropy bound.
-/
open Real Finset FranklEntropy YZCertificate4005
namespace FranklPoint

theorem two_point_bound {n : ℕ} (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) (h0 : ∅ ∈ F) {d M : ℝ} (hd : 4005/10000 ≤ d) (hd1 : d < 1/2)
    (hM : (F.card : ℝ) ≤ M) (hmax : ∀ i, elementFreq F i ≤ d) :
    5.807694 - 12.1642008*d ≤ 7 * loss M (4005/10000 / d) := by
  obtain ⟨j, hj⟩ := Frankl4005.frequency F huc hne
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset (Fin n)) (elementFreq F)
    (show (univ : Finset (Fin n)).Nonempty from ⟨j, mem_univ _⟩)
  have hF : F.Nonempty := ⟨∅, h0⟩
  have hm : (1:ℝ) ≤ F.card := by exact_mod_cast (card_pos.mpr hF)
  have hm0 : (0:ℝ) < F.card := by linarith
  have hi' := hj.trans_le (hi j (mem_univ j))
  have hi0 : 0 < elementFreq F i := by linarith
  have hd0 : 0 < d := by linarith
  let a := 4005/10000 / elementFreq F i
  have ha : 0 < a := div_pos (by norm_num) hi0
  have ha1 : a ≤ 1 := (div_le_one hi0).mpr hi'.le
  have hp := dilute_prob F a h0 ha ha1
  have haeq : a * elementFreq F i = 4005/10000 := div_mul_cancel₀ _ hi0.ne'
  have hno (x) : (∑ t ∈ F.filter (x ∈ ·), dilute F a t) ≤ 4005/10000 := by
    rw [dilute_mass]
    exact (mul_le_mul_of_nonneg_left (hi x (mem_univ x)) ha.le).trans haeq.le
  have haeq' : a * elementFreq F i = 0.4005 := by linarith
  obtain ⟨k, hk⟩ := exists_second F huc hne h0 i d a hd1 (hmax i)
    (fun x => hi x (mem_univ x)) ha1 haeq'
  have hh := two_point_of_cover cert4005 F (dilute F a) hp hno huc hF i k d _ hk
    ((dilute_mass F a i).trans haeq') (dilute_mass F a k)
  have hs := two_saving_lower d (a * elementFreq F k) (mul_nonneg ha.le (elementFreq_nonneg F k))
    ((mul_le_mul_of_nonneg_left (hi k (mem_univ k)) ha.le).trans haeq'.le)
  have halo : 4005/10000 / d ≤ a := div_le_div_of_nonneg_left (by norm_num) hi0 (hmax i)
  have hlt := (loss_mono hm0 hM ha ha1).trans
    (loss_antitone (hm.trans hM) (div_pos (by norm_num) hd0) halo ha1)
  rw [← dilute_loss F a h0 ha ha1] at hlt
  linarith only [hh, hlt, hs]

theorem two_finite_at_fin {n : ℕ} (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) (h0 : ∅ ∈ F) {d M : ℝ} (hd : 4005/10000 ≤ d) (hd1 : d < 1/2)
    (hM : (F.card : ℝ) ≤ M) (k : ℕ) (htest : two_test d M k) :
    ∃ i, d < elementFreq F i := by
  by_contra! h
  have hM1 : 1 ≤ M := le_trans (by exact_mod_cast card_pos.mpr (show F.Nonempty from ⟨∅,h0⟩)) hM
  exact (two_test_sound hd hM1 k htest).not_ge (two_point_bound F huc hne h0 hd hd1 hM h)

variable {α : Type*} [DecidableEq α]

theorem two_finite_with_empty (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) (h0 : ∅ ∈ F) {d M : ℝ} (hd : 4005/10000 ≤ d) (hd1 : d < 1/2)
    (hM : (F.card : ℝ) ≤ M) (k : ℕ) (htest : two_test d M k) :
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
  obtain ⟨j, hj⟩ := two_finite_at_fin (F.image code) huc' hne' h0' hd hd1 (by rwa [hcard]) k htest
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

theorem two_finite_frequency (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) {d M : ℝ} (hd : 4005/10000 ≤ d) (hd1 : d < 1/2)
    (hM : ((insert ∅ F).card : ℝ) ≤ M) (k : ℕ) (htest : two_test d M k) :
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
  obtain ⟨i,hi⟩ := two_finite_with_empty _ hu hn (mem_insert_self _ _) hd hd1 hM k htest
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

end FranklPoint
#print axioms FranklPoint.two_point_bound
#print axioms FranklPoint.two_finite_frequency
