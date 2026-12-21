import GraphQuartic

/-!
# Removing equivalent incidence columns

Project onto one point per distinct active column. This preserves row
counts, union closure, an upper bound on generator size, and strict rarity.
-/

namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal FranklQuartic

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)} {x y R : Finset n} {p q : n}

def col (A : Finset (Finset n)) (p : n) := A.filter (p ∈ ·)

def Separate (A : Finset (Finset n)) : Prop :=
  ∀ p ∈ Active A, ∀ q ∈ Active A, col A p = col A q → p = q

lemma representatives (A : Finset (Finset n)) :
    ∃ R : Finset n, (∀ p ∈ Active A, ∃ q ∈ R, col A p = col A q) ∧
      ∀ p ∈ R, ∀ q ∈ R, col A p = col A q → p = q := by
  let C := (Active A).image (col A)
  have rep (c : C) : ∃ p, col A p = c := by
    obtain ⟨p,_,e⟩ := mem_image.mp c.2
    exact ⟨p,e⟩
  choose r hr using rep
  refine ⟨C.attach.image r,?_,?_⟩
  · intro p hp
    let c : C := ⟨col A p,mem_image_of_mem _ hp⟩
    exact ⟨r c,mem_image_of_mem _ (mem_attach _ c),(hr c).symm⟩
  intro p hp q hq e
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  obtain ⟨b,_,rfl⟩ := mem_image.mp hq
  exact congrArg r (Subtype.ext ((hr a).symm.trans (e.trans (hr b))))

lemma act_of_point (hx : x ∈ A) (px : p ∈ x) : p ∈ Active A :=
  mem_biUnion.mpr ⟨x,hx,px⟩

lemma col_of_row (hx : x ∈ A) : x ∈ col A p ↔ p ∈ x :=
  mem_filter.trans (and_iff_right hx)

lemma project_sub (rep : ∀ p ∈ Active A, ∃ q ∈ R, col A p = col A q)
    (hx : x ∈ A) (hy : y ∈ A) (sub : x ∩ R ⊆ y ∩ R) : x ⊆ y := by
  intro p hp
  obtain ⟨q,hq,e⟩ := rep p (act_of_point hx hp)
  have h := (col_of_row hx).mpr hp
  rw [e] at h
  have hyq := (mem_inter.mp (sub (mem_inter.mpr ⟨(col_of_row hx).mp h,hq⟩))).1
  apply (col_of_row hy).mp
  rw [e]
  exact (col_of_row hy).mpr hyq

lemma eliminate_twins (uc : IsUnionClosed A) (gen : Generates A G)
    (small : Limit G) (rare : Rare A) (hne : (Active A).Nonempty) :
    ∃ A' G' : Finset (Finset n), IsUnionClosed A' ∧ Generates A' G' ∧ Limit G' ∧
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
  refine ⟨B,H,?_,⟨?_,?_⟩,?_,?_,?_,?_⟩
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

end FranklFour
#print axioms FranklFour.eliminate_twins
