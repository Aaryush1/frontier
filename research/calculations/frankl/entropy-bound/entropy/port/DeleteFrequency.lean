import DeleteTests

/-!
# Transfer of the second clipping bound to arbitrary ground types

Any numerical threshold proved on Fin n with the empty row present
extends to arbitrary types. The size bound still counts the empty set.
-/
open Real Finset FranklEntropy
namespace FranklPoint

variable {α : Type*} [DecidableEq α]

theorem lift_with_empty (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) (h0 : ∅ ∈ F) {d M : ℝ}
    (hM : (F.card : ℝ) ≤ M) (hc : ∀ {n : ℕ} (G : Finset (Finset (Fin n))), IsUnionClosed G →
      HasNonemptySet G → ∅ ∈ G → (G.card : ℝ) ≤ M → ∃ i, d < elementFreq G i) :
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
  obtain ⟨j, hj⟩ := hc (F.image code) huc' hne' h0' (by rwa [hcard])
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

theorem lift_frequency (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) {d M : ℝ}
    (hM : ((insert ∅ F).card : ℝ) ≤ M) (hc : ∀ {n : ℕ} (G : Finset (Finset (Fin n))), IsUnionClosed G →
      HasNonemptySet G → ∅ ∈ G → (G.card : ℝ) ≤ M → ∃ i, d < elementFreq G i) :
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
  obtain ⟨i,hi⟩ := lift_with_empty _ hu hn (mem_insert_self _ _) hM hc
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

theorem delete_frequency (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) {d M : ℝ} (hd : 4005/10000 ≤ d) (hd1 : d ≤ 0.41)
    (hM : ((insert ∅ F).card : ℝ) ≤ M) (hc : delete_condition d M) :
    ∃ i, d < elementFreq F i := by
  apply lift_frequency F huc hne hM
  intro n G hu hn h0 hm
  by_contra! h
  obtain ⟨t, U, r, ht, ht2, hU, hU1, hr, htest, hfinal⟩ := hc
  exact hfinal.not_ge (delete_bound G hu hn h0 hd hd1 hm h t U r ht ht2 hU hU1 hr htest)

theorem deletion_test_frequency (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) {d M : ℝ} (hd : 4005/10000 ≤ d) (hd1 : d ≤ 0.41)
    (hM : ((insert ∅ F).card : ℝ) ≤ M) (i j h : ℕ) (small : Bool) (k : ℕ)
    (htest : delete_test d M i j h small k) :
    ∃ x, d < elementFreq F x := by
  have hm : (1:ℝ) ≤ (insert ∅ F).card :=
    by exact_mod_cast card_pos.mpr (show (insert ∅ F).Nonempty from ⟨∅, mem_insert_self _ _⟩)
  exact delete_frequency F huc hne hd hd1 hM
    (delete_test_sound hd (hm.trans hM) i j h small k htest)

end FranklPoint
#print axioms FranklPoint.delete_frequency
#print axioms FranklPoint.deletion_test_frequency
