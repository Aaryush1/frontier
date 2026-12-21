import FiveDef

/-!
# Removing repeated columns without increasing multiplicity

Adapted from the projection and reduction in FranklFour.
-/

namespace FranklFive
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal FranklFour
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}

lemma project_bounds {d r : ℕ} (uc : IsUnionClosed A) (gen : Generates A G)
    (small : SizeBound G d) (mult : Multiplicity G r) (rare : Rare A) (hne : (Active A).Nonempty) :
    ∃ A' G' : Finset (Finset n), IsUnionClosed A' ∧ Generates A' G' ∧ SizeBound G' d ∧ Multiplicity G' r ∧
      Rare A' ∧ (Active A').Nonempty ∧ Separate A' := by
  obtain ⟨R,rep,sep⟩ := representatives A
  let B := A.image (· ∩ R)
  let H := G.image (· ∩ R)
  have inj : Set.InjOn (fun x => x ∩ R) (↑A : Set (Finset n)) := by
    intro x hx y hy h
    exact Subset.antisymm (project_sub rep hx hy h.subset) (project_sub rep hy hx h.symm.subset)
  have eq : B.card = A.card := card_image_of_injOn inj
  have sub : Active B ⊆ R := by
    intro p hp
    obtain ⟨x,hx,px⟩ := mem_biUnion.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact (mem_inter.mp px).2
  refine ⟨B,H,?_,⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨s ∪ t,uc _ hs _ ht,union_inter_distrib_right _ _ _⟩
  · exact image_mono (· ∩ R) gen.1
  · intro x hx p hp
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    obtain ⟨ps,pr⟩ := mem_inter.mp hp
    obtain ⟨u,hu,pu,us⟩ := gen.2 s hs p ps
    exact ⟨u ∩ R,mem_image_of_mem _ hu,mem_inter.mpr ⟨pu,pr⟩,inter_subset_inter us Subset.rfl⟩
  · intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact (card_le_card inter_subset_left).trans (small _ hs)
  · intro p
    have mc : col H p ⊆ (col G p).image (· ∩ R) := by
      intro x hx
      obtain ⟨hx,px⟩ := mem_filter.mp hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hs,(mem_inter.mp px).1⟩)
    exact (card_le_card mc).trans (card_image_le.trans (mult p))
  · intro p
    have mc : B.filter (p ∈ ·) ⊆ (A.filter (p ∈ ·)).image (· ∩ R) := by
      intro x hx
      obtain ⟨hx,px⟩ := mem_filter.mp hx
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hs,(mem_inter.mp px).1⟩)
    have hc := (card_le_card mc).trans card_image_le
    have hr := rare p
    omega
  · obtain ⟨p,hp⟩ := hne
    obtain ⟨q,hq,e⟩ := rep p hp
    obtain ⟨s,hs,ps⟩ := mem_biUnion.mp hp
    have h := (col_of_row hs).mpr ps
    rw [e] at h
    exact ⟨q,act_of_point (mem_image_of_mem _ hs)
      (mem_inter.mpr ⟨(col_of_row hs).mp h,hq⟩)⟩
  intro p hp q hq e
  refine sep p (sub hp) q (sub hq) ?_
  ext s
  by_cases hs : s ∈ A
  · have hu : s ∩ R ∈ B := mem_image_of_mem _ hs
    have h : p ∈ s ∩ R ↔ q ∈ s ∩ R := by
      rw [← col_of_row hu,← col_of_row hu,e]
    simpa only [col_of_row hs,mem_inter,sub hp,sub hq,and_true] using h
  simp [col,hs]

lemma reduce_five (uc : IsUnionClosed A) (gen : Generates A G) (small : SizeBound G 5)
    (mult : Multiplicity G 4)
    (rare : Rare A) (hne : (Active A).Nonempty) :
    ∃ (A' G' : Finset (Finset n)) (P : Finset n) (h : n → n), Base A' G' P h := by
  obtain ⟨B,H,ub,gb,sb,mb,rb,nb,sep⟩ := project_bounds uc gen small mult rare hne
  obtain ⟨p,hp⟩ := nb
  let _ : Nonempty n := ⟨p⟩
  choose! h hh using
    (fun u (hu : u ∈ Active B) => choose_maximal hu)
  exact ⟨B,H,maximalSet B,h,ub,gb,rb,sb,mb,sep,⟨_,(hh p hp).1⟩,filter_subset _ _,
    fun _ hq _ all => maximal_through sep gb hq all,hh,
      fun _ hx ne => three_maximal ub rb hh hx ne⟩

theorem five_half [Nonempty n]
    (contr : ∀ (A G : Finset (Finset n)) (P : Finset n) (h : n → n), Base A G P h → False)
    (hne : A ≠ {∅}) (uc : IsUnionClosed A) (gen : Generates A G)
    (small : SizeBound G 5) (mult : Multiplicity G 4) :
    ∃ i, (1 / 2 : ℚ) * A.card ≤ (A.filter (i ∈ ·)).card := by
  by_contra! he
  have rare : Rare A := by
    intro p
    have hq : 2 * ((A.filter (p ∈ ·)).card : ℚ) < A.card := by linarith [he p]
    exact_mod_cast hq
  have ne : (Active A).Nonempty := by
    by_contra nn
    obtain ⟨p⟩ := ‹Nonempty n›
    have hp := rare p
    have sub : A ⊆ {∅} := by
      intro s hs
      apply mem_singleton.mpr
      exact eq_empty_of_forall_notMem (fun q hq => nn ⟨q,act_of_point hs hq⟩)
    exact hne (eq_of_subset_of_card_le sub (by rw [card_singleton]; omega))
  obtain ⟨B,H,P,h,c⟩ := reduce_five uc gen small mult rare ne
  exact contr B H P h c

end FranklFive
#print axioms FranklFive.five_half
