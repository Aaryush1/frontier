import PairCore

/-!
# Bounding external transfers by a single availability bit
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights FranklOverlap
open scoped Classical
namespace FranklTwin
noncomputable section

variable {n : Type*} [DecidableEq n] {A G H : Finset (Finset n)}
variable {K U Y s t u v w x y z : Finset n} {a b c d i j : n}

def bit (p : Prop) : ℤ := if p then 1 else 0

lemma bit_mem (p : Prop) : 0 ≤ bit p ∧ bit p ≤ 1 := by
  unfold bit
  split <;> omega

lemma yes {p : Prop} (hp : p) : bit p = 1 := if_pos hp
lemma no {p : Prop} (hp : ¬p) : bit p = 0 := if_neg hp

def available (G : Finset (Finset n)) (K : Finset n) (a b : n) (s : Finset n) :=
  ∃ z ∈ others G K a b, a ∈ z ∧ z ⊆ insert a (K ∪ s)

def supply (G : Finset (Finset n)) (K : Finset n) (a b : n) (s : Finset n) :=
  bit (a ∉ s ∧ available G K a b s)

lemma residual_sub (h : z ⊆ insert a (K ∪ s)) : z \ s ⊆ insert a K \ s := by
  intro i hi
  obtain ⟨hz,hn⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨mem_insert.mpr ((mem_insert.mp (h hz)).imp_right fun e ↦
    (mem_union.mp e).resolve_right hn),hn⟩

lemma core_sub (K : Finset n) (a : n) (s : Finset n) : K \ s ⊆ insert a K \ s :=
  sdiff_subset_sdiff (subset_insert _ _) (Subset.refl _)

lemma Pair.full_arm (h : Pair G K a b) (hf : K ⊆ s) :
    supply G K a b s - 2 * bit (a ∉ s) ≤ arm G K a b s := by
  have e : insert a K \ s ⊆ ({a} : Finset n) := by
    intro i hi
    obtain ⟨g,k⟩ := mem_sdiff.mp hi
    exact mem_singleton.mpr ((mem_insert.mp g).resolve_right (fun f ↦ k (hf f)))
  let U := others G K a b
  let P := outgoing G U (insert a K) s
  have g : ∀ z ∈ P, a ∉ s ∧ a ∈ z := by
    intro z hz
    obtain ⟨_,_,p⟩ := mem_filter.mp hz
    obtain ⟨i,hi⟩ := p.1
    obtain rfl := mem_singleton.mp (e hi)
    exact ⟨(mem_sdiff.mp hi).2,p.sub hi⟩
  have sub : P ⊆ U.filter (a ∈ ·) := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(g z hz).2⟩
  have hle : #P ≤ 2 := (card_le_card sub).trans h.two
  change _ ≤ (#(incoming G U (insert a K) s):ℤ) - #P
  unfold supply
  by_cases ha : a ∉ s
  · rw [yes ha]
    by_cases w : a ∉ s ∧ available G K a b s
    · rw [yes w]
      obtain ⟨_,z,hz,az,hc⟩ := w
      have hp : z ∉ P := fun h' ↦ (mem_filter.mp h').2.2.2.2 (residual_sub hc)
      have hq := (card_le_card (insert_subset
        (show z ∈ U.filter (a ∈ ·) from mem_filter.mpr ⟨hz,az⟩) sub)).trans h.two
      rw [card_insert_of_notMem hp] at hq
      omega
    rw [no w]
    omega
  have emp : P = ∅ := eq_empty_of_forall_notMem fun z hz ↦ ha (g z hz).1
  rw [no ha,no (show ¬(a ∉ s ∧ available G K a b s) from fun u ↦ ha u.1),emp,card_empty]
  omega

lemma Pair.one_bound (h : Pair G K a b) (hi : i ∈ K \ s) :
    supply G K a b s - 1 ≤ arm G K a b s := by
  let U := others G K a b
  let P := outgoing G U (insert a K) s
  have g : ∀ z ∈ P, i ∈ z :=
    fun _ hz ↦ (mem_filter.mp hz).2.2.sub (core_sub K a s hi)
  have le : #P ≤ 1 := card_le_one.mpr fun y hy z hz ↦ h.unique (mem_sdiff.mp hi).1
    (mem_filter.mp hy).1 (mem_filter.mp hz).1 (g y hy) (g z hz)
  change _ ≤ (#(incoming G U (insert a K) s):ℤ) - #P
  unfold supply
  by_cases w : a ∉ s ∧ available G K a b s
  · rw [yes w]
    obtain ⟨am,z,hz,az,hc⟩ := w
    have sub := residual_sub hc
    have hem : P = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy ↦ ?_
      obtain ⟨gy,cy,py⟩ := mem_filter.mp hy
      have f : insert a K \ s ⊆ z \ s := by
        by_contra e
        exact cy ⟨_,(others_iff.mp hz).1,⟨a,mem_sdiff.mpr ⟨az,am⟩⟩,sub,e⟩
      obtain rfl := h.unique (mem_sdiff.mp hi).1 gy hz (py.sub (core_sub K a s hi))
        (mem_sdiff.mp (f (core_sub K a s hi))).1
      exact py.2.2 sub
    rw [hem,card_empty]
    omega
  rw [no w]
  omega

end
end FranklTwin
