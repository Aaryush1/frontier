import PairNegative

/-!
# Local data at fixed outside and fixed exceptional points
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights FranklOverlap
open scoped Classical
namespace FranklTwin
noncomputable section

variable {n : Type*} [DecidableEq n] {A G H : Finset (Finset n)}
variable {K U Y s t u v w x y z : Finset n} {a b c d i j : n}

variable {p q : Prop}

def side (Y : Finset n) (b : n) (q : Prop) := if q then Y else insert b Y

def access (G : Finset (Finset n)) (K : Finset n) (a b : n) (Y : Finset n) (q : Prop) :=
  available G K a b (side Y b q)

lemma access_mono (h : access G K a b Y True) : access G K a b Y False := by
  simp only [access,side,↓reduceIte] at *
  obtain ⟨z,hz,az,hc⟩ := h
  exact ⟨z,hz,az,hc.trans (insert_subset_insert a (union_subset_union (Subset.refl _)
    (subset_insert _ _)))⟩

lemma scope (hs : s ∈ cell A K a b Y p q) : insert a (K ∪ s) = insert a (K ∪ side Y b q) := by
  obtain ⟨_,rfl,_,f⟩ := cell_iff.mp hs
  unfold side
  ext i
  split <;> simp only [base,mem_insert,mem_union,mem_sdiff] <;> grind

lemma avail_cell (hs : s ∈ cell A K a b Y p q) :
    available G K a b s ↔ access G K a b Y q := by rw [available,access,available,scope hs]

lemma supply_cell (hs : s ∈ cell A K a b Y p q) :
    supply G K a b s = bit (p ∧ access G K a b Y q) := by
  rw [supply,avail_cell hs,(cell_iff.mp hs).2.2.1]

def full (A : Finset (Finset n)) (K : Finset n) (a b : n) (Y : Finset n) (p q : Prop) :=
  ∃ s ∈ cell A K a b Y p q, K ⊆ s

def low (A G : Finset (Finset n)) (K : Finset n) (a b : n) (Y : Finset n) (p q : Prop) :=
  ∃ s ∈ cell A K a b Y p q, ¬K ⊆ s ∧ combined G K a b s < 0

lemma low_access (gen : Generates A G) (hm : low A G K a b Y False q) :
    access G K a b Y q := by
  obtain ⟨s,hs,m,_⟩ := hm
  apply (avail_cell hs).mp
  obtain ⟨g,_,f,_⟩ := cell_iff.mp hs
  exact presence gen g m (not_not.mp f.mp)

lemma full_swap : full A K a b Y p q ↔ full A K b a Y q p := by
  rw [full,cell_swap,full]

lemma low_swap : low A G K a b Y p q ↔ low A G K b a Y q p := by
  rw [low,cell_swap,low]
  simp only [combined,add_right_comm (coreScore K _)
    (arm G K a b _) (arm G K b a _)]

lemma Pair.low_not_full (h : Pair G K a b) (gen : Generates A G)
    (hm : low A G K a b Y p q) (hf : full A K a b Y True True) : False := by
  obtain ⟨s,hs,m,r⟩ := hm
  obtain ⟨t,ht,k⟩ := hf
  obtain ⟨g,f,i,j⟩ := cell_iff.mp ht
  have sub := base_sub (f.trans (cell_iff.mp hs).2.1.symm)
    (fun a' ↦ (i.mpr trivial a').elim) (fun b' ↦ (j.mpr trivial b').elim)
  exact m (k.trans (h.blocks gen r g sub (fun u ↦ i.mpr trivial (u (mem_insert_self _ _)))
    (fun v ↦ j.mpr trivial (v (mem_insert_self _ _)))))

lemma Pair.fill_right (h : Pair G K a b) (gen : Generates A G) (uc : IsUnionClosed A)
    (hs : s ∈ A) (f : base K a b s = Y) (i : a ∉ s ↔ p) : full A K a b Y p False := by
  refine ⟨s ∪ insert b K,cell_iff.mpr ⟨uc _ hs _ (gen.1 h.right),?_,?_,?_⟩,
    (subset_insert _ _).trans subset_union_right⟩
  · rw [←f]
    ext t
    simp only [base,mem_sdiff,mem_union,mem_insert]
    tauto
  · simpa [h.la,h.ne] using i
  · simp

lemma Pair.from_low (h : Pair G K a b) (gen : Generates A G) (uc : IsUnionClosed A)
    (hm : low A G K a b Y p q) : full A K a b Y p False := by
  obtain ⟨s,hs,_⟩ := hm
  obtain ⟨g,f,i,_⟩ := cell_iff.mp hs
  exact h.fill_right gen uc g f i

lemma Pair.top (h : Pair G K a b) (gen : Generates A G) (uc : IsUnionClosed A)
    (hy : Y ∈ A.image (base K a b)) : full A K a b Y False False := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  refine h.fill_right gen uc (uc _ hs _ (gen.1 h.left)) ?_ (by simp)
  ext t
  simp only [base,mem_sdiff,mem_union,mem_insert]
  tauto

end
end FranklTwin
