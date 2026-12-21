import BalanceThree

/-!
# Two parts at a large overlap
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}


structure Arms (G : Finset (Finset n)) (u v X Y : Finset n) : Prop where
  huv : v ≠ u
  large : X ⊆ u ∩ v
  other : Y = u \ v
  size : Y.card ≤ X.card
  active : ∀ z ∈ G, (u ∩ z).Nonempty → (X ∩ z).Nonempty ∨ (Y ∩ z).Nonempty
  missing : ∀ z ∈ G, z ≠ u → z ≠ v → Y ⊆ z → X ∩ z = ∅

variable {X Y z : Finset n}

lemma arms_of_heavy (rank : RankThree G) (thin : Thin G)
    (hu : u ∈ G) (hv : v ∈ G) (ne : v ≠ u)
    (hh : (u \ v).card < (u ∩ v).card)
    (unique : ∀ z ∈ G, z ≠ u → z ≠ v → u \ v ⊆ z →
      ∀ w ∈ G, w ≠ u → w ≠ v → u \ v ⊆ w → w = z)
    (hpos : 0 < (u \ v).card) :
    ∃ X, Arms G u v X (u \ v) := by
  by_cases ho : ∃ z ∈ G, z ≠ u ∧ z ≠ v ∧ u \ v ⊆ z
  · obtain ⟨z,hz,zu,zv,hs⟩ := ho
    let B := (u ∩ v) \ z
    have hk : (u \ v).card ≤ B.card := by
      have ht := thin u hu v hv z hz (Ne.symm ne) (Ne.symm zu) (Ne.symm zv)
      have hc := card_sdiff_add_card_inter (u ∩ v) z
      unfold B;omega
    refine ⟨B,ne,sdiff_subset,rfl,hk,?_,?_⟩
    · intro w hw h
      obtain ⟨i,hi⟩ := h
      obtain ⟨iu,iw⟩ := mem_inter.mp hi
      by_cases iv : i ∈ v
      · by_cases iz : i ∈ z
        · have sub : {u,v,z,w} ⊆ G.filter (i ∈ ·) :=
            insert_subset (mem_filter.mpr ⟨hu,iu⟩)
             (insert_subset (mem_filter.mpr ⟨hv,iv⟩)
              (insert_subset (mem_filter.mpr ⟨hz,iz⟩)
               (singleton_subset_iff.mpr (mem_filter.mpr ⟨hw,iw⟩))))
          have ht := (card_le_card sub).trans (rank i)
          have hne : B.Nonempty := card_pos.mp (lt_of_lt_of_le hpos hk)
          rcases eq_or_ne w u with rfl|wu
          · exact .inl (hne.mono (subset_inter (Subset.refl _)
              (Subset.trans (show B ⊆ w ∩ v from sdiff_subset) inter_subset_left)))
          rcases eq_or_ne w v with rfl|wv
          · exact .inl (hne.mono (subset_inter (Subset.refl _)
              (Subset.trans (show B ⊆ u ∩ w from sdiff_subset) inter_subset_right)))
          rcases eq_or_ne w z with rfl|wz
          · exact .inr ((card_pos.mp hpos).mono (subset_inter (Subset.refl _) hs))
          have h4 : ({u,v,z,w} : Finset (Finset n)).card = 4 := by
            simp [Ne.symm ne,Ne.symm zu,Ne.symm zv,Ne.symm wu,Ne.symm wv,Ne.symm wz]
          omega
        exact .inl ⟨i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨iu,iv⟩,iz⟩,iw⟩⟩
      exact .inr ⟨i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨iu,iv⟩,iw⟩⟩
    intro w hw wu wv ws
    rw [unique z hz zu zv hs w hw wu wv ws]
    ext i
    simp [B]
  refine ⟨u ∩ v,ne,Subset.refl _,rfl,hh.le,?_,?_⟩
  · rintro w _ ⟨i,hi⟩
    obtain ⟨iu,iw⟩ := mem_inter.mp hi
    by_cases iv : i ∈ v
    · exact .inl ⟨i,mem_inter.mpr ⟨mem_inter.mpr ⟨iu,iv⟩,iw⟩⟩
    exact .inr ⟨i,mem_inter.mpr ⟨mem_sdiff.mpr ⟨iu,iv⟩,iw⟩⟩
  exact fun z hz zu zv hs ↦ (ho ⟨z,hz,zu,zv,hs⟩).elim

lemma two_arms (rank : RankThree G) (thin : Thin G)
    (hu : u ∈ G) (hv : v ∈ G) (ne : v ≠ u)
    (hh : (u \ v).card < (u ∩ v).card)
    (h2 : 2 ≤ (u \ v).card) :
    ∃ X, Arms G u v X (u \ v) := by
  apply arms_of_heavy rank thin hu hv ne hh _ (by omega)
  intro z hz zu _ hs w hw wu _ ht
  by_contra h
  have h1 := thin _ hu _ hw _ hz (Ne.symm wu) (Ne.symm zu) h
  have h3 : u \ v ⊆ u ∩ w ∩ z := subset_inter (subset_inter sdiff_subset ht) hs
  exact not_lt_of_ge ((card_le_card h3).trans h1) h2

end
end FranklOverlap
