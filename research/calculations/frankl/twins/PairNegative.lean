import PairDeep

/-!
# When an incomplete row has a negative score
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights FranklOverlap
open scoped Classical
namespace FranklTwin
noncomputable section

variable {n : Type*} [DecidableEq n] {A G H : Finset (Finset n)}
variable {K U Y s t u v w x y z : Finset n} {a b c d i j : n}

def base (K : Finset n) (a b : n) (s : Finset n) := s \ insert a (insert b K)

def cell (A : Finset (Finset n)) (K : Finset n) (a b : n) (Y : Finset n) (p q : Prop) :=
  A.filter fun s ↦ base K a b s = Y ∧ (a ∉ s ↔ p) ∧ (b ∉ s ↔ q)

lemma cell_iff {p q : Prop} :
    s ∈ cell A K a b Y p q ↔ s ∈ A ∧ base K a b s = Y ∧ (a ∉ s ↔ p) ∧ (b ∉ s ↔ q) :=
  mem_filter

lemma base_swap (K : Finset n) (a b : n) (s : Finset n) :
    base K a b s = base K b a s := by rw [base,base,insert_comm]

lemma cell_swap (A : Finset (Finset n)) (K : Finset n) (a b : n) (Y : Finset n) (p q : Prop) :
    cell A K a b Y p q = cell A K b a Y q p := by
  ext s
  rw [cell_iff,cell_iff,base_swap,and_comm (a := (a ∉ s ↔ p))]

lemma base_sub (e : base K a b t = base K a b s) (ha : a ∈ t → a ∈ s)
    (hb : b ∈ t → b ∈ s) : t ⊆ K ∪ s := by
  intro i hi
  apply mem_union.mpr
  by_cases k : i ∈ K
  · exact Or.inl k
  right
  by_cases ia : i = a
  · exact ia.symm ▸ ha (ia ▸ hi)
  by_cases ib : i = b
  · exact ib.symm ▸ hb (ib ▸ hi)
  have h : i ∈ base K a b t := mem_sdiff.mpr ⟨hi,by simp [ia,ib,k]⟩
  exact (mem_sdiff.mp (e ▸ h : i ∈ base K a b s)).1

lemma cell_sub {p q : Prop} (ht : t ∈ cell A K a b Y p q) (hs : s ∈ cell A K a b Y p q) :
    t ⊆ K ∪ s := by
  obtain ⟨_,f,h,k⟩ := cell_iff.mp ht
  obtain ⟨_,g,h',k'⟩ := cell_iff.mp hs
  exact base_sub (f.trans g.symm) (by tauto) (by tauto)

lemma Pair.blocks (h : Pair G K a b) (gen : Generates A G)
    (neg : combined G K a b s < 0) (ht : t ∈ A) (sub : t ⊆ K ∪ s)
    (u : ¬insert a K ⊆ t) (v : ¬insert b K ⊆ t) : t ⊆ s := by
  intro i hi
  by_contra mi
  have ki := (mem_union.mp (sub hi)).resolve_right mi
  obtain ⟨z,gz,iz,zt⟩ := gen.2 t ht i hi
  have hz : z ∈ others G K a b := others_iff.mpr
    ⟨gz,fun e ↦ u (e ▸ zt),fun e ↦ v (e ▸ zt)⟩
  have e : z \ s = {i} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨iz,mi⟩))
    intro j hj
    obtain ⟨zj,nj⟩ := mem_sdiff.mp hj
    have kj := (mem_union.mp (sub (zt zj))).resolve_right nj
    exact mem_singleton.mpr (card_le_one.mp (h.core_inter hz)
      j (mem_inter.mpr ⟨kj,zj⟩) i (mem_inter.mpr ⟨ki,iz⟩))
  exact (not_le.mpr neg) (h.singleton (mem_sdiff.mpr ⟨ki,mi⟩) hz e)

lemma Pair.incomplete (h : Pair G K a b) (gen : Generates A G)
    (neg : combined G K a b s < 0) (ht : t ∈ A) (sub : t ⊆ K ∪ s)
    (mt : ¬K ⊆ t) : t ⊆ s :=
  h.blocks gen neg ht sub (fun e ↦ mt ((subset_insert _ _).trans e))
    (fun e ↦ mt ((subset_insert _ _).trans e))

lemma presence (gen : Generates A G) (hs : s ∈ A)
    (m : ¬ K ⊆ s) (ha : a ∈ s) : available G K a b s := by
  obtain ⟨z,gz,az,zs⟩ := gen.2 s hs a ha
  have ne (x : n) : z ≠ insert x K :=
    fun e ↦ m ((subset_insert _ _).trans (show insert x K ⊆ s from e ▸ zs))
  exact ⟨z,others_iff.mpr ⟨gz,ne a,ne b⟩,az,
    zs.trans (subset_union_right.trans (subset_insert _ _))⟩

end
end FranklTwin
