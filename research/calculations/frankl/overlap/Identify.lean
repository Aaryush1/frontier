import Trim

/-!
# Identifying repeated membership columns
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}


def profile (G : Finset (Finset n)) (p : n) : Finset (Finset n) := G.filter (p ∈ ·)

def reduce (G : Finset (Finset n)) (s : Finset n) : Finset (Finset (Finset n)) :=
  s.image (profile G)

def simple (G : Finset (Finset n)) := G.image (reduce G)

lemma appears (gen : Generates A G) (hs : s ∈ A) (p : n) :
    profile G p ∈ reduce G s ↔ p ∈ s := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    obtain ⟨u,hu,iu,sub⟩ := gen.2 _ hs i hi
    have hm : u ∈ profile G p := e ▸ (show u ∈ profile G i from mem_filter.mpr ⟨hu,iu⟩)
    exact sub (mem_filter.mp hm).2
  exact fun h ↦ mem_image_of_mem _ h

lemma image_size (gen : Generates A G) :
    (A.image (reduce G)).card = A.card := by
  apply card_image_of_injOn
  intro s hs t ht e
  ext i
  rw [←appears gen hs,←appears gen ht,e]

lemma image_generate (gen : Generates A G) :
    Generates (A.image (reduce G)) (simple G) := by
  refine ⟨image_subset_image gen.1,?_⟩
  intro s hs r hr
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  obtain ⟨u,hu,iu,sub⟩ := gen.2 _ ht i hi
  exact ⟨reduce G u,mem_image_of_mem _ hu,mem_image_of_mem _ iu,image_subset_image sub⟩

lemma image_uc (uc : IsUnionClosed A) (G : Finset (Finset n)) :
    IsUnionClosed (A.image (reduce G)) := by
  intro s hs t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨x ∪ y,uc _ hx _ hy,image_union _ _⟩

lemma image_exclude (ha : A ≠ {∅}) : A.image (reduce G) ≠ {∅} := by
  intro e
  have mem (s) (hs : s ∈ A) : s = ∅ := by
    have h : reduce G s ∈ A.image (reduce G) := mem_image_of_mem _ hs
    rw [e,mem_singleton] at h
    simpa [reduce] using h
  have he : ∅ ∈ A.image (reduce G) := by simp [e]
  obtain ⟨s,hs,_⟩ := mem_image.mp he
  exact ha (Subset.antisymm (fun _ h ↦ mem_singleton.mpr (mem _ h))
    (singleton_subset_iff.mpr ((mem _ hs) ▸ hs)))

lemma image_rare [Nonempty n] (gen : Generates A G) (rare : Rare A) :
    Rare (A.image (reduce G)) := by
  intro r
  rw [image_size gen]
  by_cases h : ∃ i, r = profile G i
  · obtain ⟨i,rfl⟩ := h
    have e : (A.image (reduce G)).filter (profile G i ∈ ·) ⊆
        (A.filter (i ∈ ·)).image (reduce G) := by
      intro t ht
      obtain ⟨hs,hs'⟩ := mem_filter.mp ht
      obtain ⟨s,hsa,rfl⟩ := mem_image.mp hs
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hsa,(appears gen hsa i).mp hs'⟩)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ((card_le_card e).trans card_image_le)) (rare i)
  have e : (A.image (reduce G)).filter (r ∈ ·) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨hs,hs'⟩ := mem_filter.mp ht
    obtain ⟨s,_,rfl⟩ := mem_image.mp hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs'
    exact h ⟨i,rfl⟩
  obtain ⟨i⟩ := ‹Nonempty n›
  rw [e,card_empty,mul_zero]
  exact lt_of_le_of_lt (Nat.zero_le _) (rare i)

lemma image_rank (rank : RankThree G) : RankThree (simple G) := by
  intro r
  rcases ((simple G).filter (r ∈ ·)).eq_empty_or_nonempty with e|⟨q,hq⟩
  · simp [e]
  obtain ⟨hs,hr⟩ := mem_filter.mp hq
  obtain ⟨x,_,rfl⟩ := mem_image.mp hs
  obtain ⟨i,_,rfl⟩ := mem_image.mp hr
  have sub : (simple G).filter (profile G i ∈ ·) ⊆ (profile G i).image (reduce G) := by
    intro t ht
    obtain ⟨hs,hr⟩ := mem_filter.mp ht
    obtain ⟨s,hsa,rfl⟩ := mem_image.mp hs
    obtain ⟨j,hj,e⟩ := mem_image.mp hr
    have hi : s ∈ profile G j := mem_filter.mpr ⟨hsa,hj⟩
    rw [e] at hi
    exact mem_image_of_mem _ hi
  exact (card_le_card sub).trans (card_image_le.trans (rank i))

end
end FranklOverlap
