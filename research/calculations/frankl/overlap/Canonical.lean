import Identify

/-!
# A condition on the distinct columns only
-/

open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}


lemma in_profile {r : Finset (Finset n)} (hu : u ∈ G) (hr : r ∈ reduce G u) : u ∈ r := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  exact mem_filter.mpr ⟨hu,hi⟩

lemma image_thin (rank : RankThree G) : Thin (simple G) := by
  intro a ha b hb c hc ab ac bc
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hc
  have uv : u ≠ v := fun e ↦ ab (congrArg _ e)
  have uw : u ≠ w := fun e ↦ ac (congrArg _ e)
  have vw : v ≠ w := fun e ↦ bc (congrArg _ e)
  have eq (r) (hr : r ∈ reduce G u ∩ reduce G v ∩ reduce G w) : {u,v,w} = r := by
    obtain ⟨h,rw'⟩ := mem_inter.mp hr
    obtain ⟨ru,rv⟩ := mem_inter.mp h
    apply eq_of_subset_of_card_le
    · exact insert_subset (in_profile hu ru) (insert_subset (in_profile hv rv)
        (singleton_subset_iff.mpr (in_profile hw rw')))
    obtain ⟨i,_,rfl⟩ := mem_image.mp ru
    simpa [uv,uw,vw,profile] using rank i
  exact card_le_one.mpr fun _ hi _ hj ↦ (eq _ hi).symm.trans (eq _ hj)

theorem distinct_columns [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (rank : RankThree G) (h : Flexible (simple G)) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra! bad
  have rare : Rare A := by
    intro i
    have h : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
    exact_mod_cast h
  obtain ⟨r,hr⟩ := flexible (image_exclude ha) (image_uc uc G) (image_generate gen)
    (image_rank rank) (image_thin rank) h
  have hf : 2 * (((A.image (reduce G)).filter (r ∈ ·)).card:ℚ) < (A.image (reduce G)).card :=
    by exact_mod_cast (image_rare gen rare r)
  linarith

end
end FranklOverlap

#print axioms FranklOverlap.image_thin
#print axioms FranklOverlap.distinct_columns
