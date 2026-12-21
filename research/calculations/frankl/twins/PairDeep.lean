import PairCosts

/-!
# External witnesses in an incomplete core
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights FranklOverlap
open scoped Classical
namespace FranklTwin
noncomputable section

variable {n : Type*} [DecidableEq n] {A G H : Finset (Finset n)}
variable {K U Y s t u v w x y z : Finset n} {a b c d i j : n}

lemma Pair.large_others (h : Pair G K a b) (big : 1 < #(K \ s)) (hz : z ∈ others G K a b) :
    ¬ K \ s ⊆ z := by
  intro e
  exact (not_le.mpr big) ((card_le_card (subset_inter sdiff_subset e)).trans (h.core_inter hz))

lemma Pair.large_out (h : Pair G K a b) (big : 1 < #(K \ s)) :
    outgoing G (others G K a b) (insert a K) s = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz ↦ ?_
  obtain ⟨gz,_,p⟩ := mem_filter.mp hz
  exact h.large_others big gz (fun _ hi ↦ p.sub (core_sub K a s hi))

lemma Pair.witness (h : Pair G K a b) (big : 1 < #(K \ s)) (hz : z ∈ others G K a b)
    (ne : (z \ s).Nonempty) (sub : z \ s ⊆ insert a K \ s) :
    1 ≤ arm G K a b s := by
  have f : ∃ t ∈ G, Clean G t s ∧ (t \ s).Nonempty ∧ t \ s ⊆ z \ s := by
    by_cases p : Clean G z s
    · exact ⟨_,(others_iff.mp hz).1,p,ne,Subset.refl _⟩
    obtain ⟨t,gt,ct,q⟩ := clean_below p
    exact ⟨_,gt,ct,q.1,q.2.1⟩
  obtain ⟨t,gt,ct,nt,st⟩ := f
  have l : ¬ K \ s ⊆ t \ s :=
    fun k ↦ h.large_others big hz (k.trans (st.trans sdiff_subset))
  have r (x : n) : t ≠ insert x K := fun e ↦ l (e.symm ▸ core_sub K x s)
  have q : 0 < #(incoming G (others G K a b) (insert a K) s) := by
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨others_iff.mpr ⟨gt,r _,r _⟩,ct,nt,
      st.trans sub,fun d ↦ l ((core_sub K a s).trans d)⟩⟩
  rw [arm,net,h.large_out big,card_empty]
  omega

lemma Pair.large_arm (h : Pair G K a b) (big : 1 < #(K \ s)) :
    supply G K a b s ≤ arm G K a b s := by
  unfold supply bit
  split
  next e =>
    obtain ⟨ma,z,hz,az,hc⟩ := e
    exact h.witness big hz ⟨a,mem_sdiff.mpr ⟨az,ma⟩⟩ (residual_sub hc)
  rw [arm,net,h.large_out big,card_empty]
  omega

lemma Pair.missing (h : Pair G K a b) (miss : ¬K ⊆ s) :
    -2 + supply G K a b s + supply G K b a s ≤ combined G K a b s := by
  obtain ⟨i,hi⟩ := sdiff_nonempty.mpr miss
  rw [combined,coreScore,if_neg miss]
  split
  · linarith only [h.one_bound hi, h.symm.one_bound hi]
  next e =>
    have pos := card_pos.mpr (show (K \ s).Nonempty from ⟨i,hi⟩)
    have big : 1 < #(K \ s) := by omega
    linarith only [h.large_arm big,h.symm.large_arm big]

lemma Pair.filled (h : Pair G K a b) (hf : K ⊆ s) :
    2 + supply G K a b s - 2 * bit (a ∉ s) + supply G K b a s - 2 * bit (b ∉ s) ≤
      combined G K a b s := by
  rw [combined,coreScore,if_pos hf]
  linarith only [h.full_arm hf,h.symm.full_arm hf]

lemma Pair.no_out (h : Pair G K a b) (hi : i ∈ K \ s) (hz : z ∈ others G K a b)
    (e : z \ s = {i}) : 0 ≤ arm G K a b s := by
  have he : outgoing G (others G K a b) (insert a K) s = ∅ := by
    refine eq_empty_of_forall_notMem fun t ht ↦ ?_
    obtain ⟨gt,_,p⟩ := mem_filter.mp ht
    have f := core_sub K a s hi
    have g : i ∈ z := (mem_sdiff.mp (show i ∈ z \ s by simp [e])).1
    obtain rfl := h.unique (mem_sdiff.mp hi).1 gt hz (p.sub f) g
    exact p.2.2 (by rw [e];exact singleton_subset_iff.mpr f)
  rw [arm,net,he,card_empty]
  omega

lemma Pair.singleton (h : Pair G K a b) (hi : i ∈ K \ s) (hz : z ∈ others G K a b)
    (e : z \ s = {i}) : 0 ≤ combined G K a b s := by
  have p : ¬K ⊆ s := sdiff_nonempty.mp ⟨i,hi⟩
  have hz' : z ∈ others G K b a := by rw [others_swap];exact hz
  rw [combined,coreScore,if_neg p]
  split
  · linarith only [h.no_out hi hz e,h.symm.no_out hi hz' e]
  next ne =>
    have pos := card_pos.mpr (show (K \ s).Nonempty from ⟨i,hi⟩)
    have big : 1 < #(K \ s) := by omega
    have q (c : n) : z \ s ⊆ insert c K \ s := by
      rw [e]
      exact singleton_subset_iff.mpr (core_sub _ _ _ hi)
    have nz : (z \ s).Nonempty := by simp [e]
    linarith only [h.witness big hz nz (q a),h.symm.witness big hz' nz (q b)]

end
end FranklTwin
