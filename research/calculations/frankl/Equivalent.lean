import MonotoneLift
/-!
# Equivalence with the inclusion-monotone version of Frankl's conjecture

The ground type is arbitrary and the family finite, as in the pinned conjecture.
No assertion of either conjecture is used. The uniform-to-weighted implication
uses nested cubes on tensor powers, so it can change the ground type and size.
-/

namespace FranklPosterior
open Finset UnionClosed
universe u

/-- The uniform statement with exactly the pinned rational threshold. -/
def UniformStatement (n : Type u) [DecidableEq n] : Prop :=
  ∀ (A : Finset (Finset n)), A ≠ {∅} → IsUnionClosed A →
    ∃ i : n, (1/2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}

/-- Nonnegative increasing weights, without a normalization requirement. -/
def IncreasingStatement (n : Type u) [DecidableEq n] : Prop :=
  ∀ (A : Finset (Finset n)), A ≠ {∅} → IsUnionClosed A →
    ∀ w : Finset n → ℝ, (∀ s ∈ A, 0 ≤ w s) →
    (∀ s ∈ A, ∀ t ∈ A, s ⊆ t → w s ≤ w t) →
    ∃ i : n, (1/2 : ℝ) * (∑ x ∈ A, w x) ≤ ∑ x ∈ A with i ∈ x, w x

lemma support_sum {n : Type u} [DecidableEq n] (A : Finset (Finset n))
    (w : Finset n → ℝ) (hn : ∀ s ∈ A, 0 ≤ w s)
    (f : Finset n → ℝ) (hf : ∀ s, w s = 0 → f s = 0) :
    (∑ s : ↥(A.filter fun t => 0 < w t), f s.val) = ∑ s ∈ A, f s := by
  rw [← sum_subtype (A.filter fun t => 0 < w t) (fun _ => Iff.rfl) f]
  apply sum_subset (filter_subset _ _)
  intro x hx hx'
  exact hf x (le_antisymm (le_of_not_gt (fun h => hx' (mem_filter.mpr ⟨hx,h⟩))) (hn x hx))

lemma weighted_from_uniform
    (h : ∀ (n : Type u) [DecidableEq n] [Nonempty n], UniformStatement n)
    (n : Type u) [DecidableEq n] [Nonempty n] : IncreasingStatement n := by
  intro A ha hu w hn hm
  by_contra! hs
  let B := A.filter fun t => 0 < w t
  have hb : IsUnionClosed B := by
    intro s hs t ht
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    obtain ⟨ht,_⟩ := mem_filter.mp ht
    have hu' := hu _ hs _ ht
    exact mem_filter.mpr ⟨hu', hs'.trans_le (hm s hs _ hu' subset_union_left)⟩
  have hv (i : n) :
      2 * hits (fun x : B => x.val) (fun x => w x.val) i < ∑ x : B, w x.val := by
    have he := support_sum A w hn (fun x => if i ∈ x then w x else 0)
      (by intro x hx; simp [hx])
    have h' := hs i
    rw [sum_filter] at h'
    unfold hits
    rw [he,support_sum A w hn w (fun _ h => h)]
    linarith
  have hne : B.Nonempty := by
    by_contra hne
    have he : (∑ s ∈ A, w s) = 0 := by
      apply sum_eq_zero
      intro s hs
      exact le_antisymm (le_of_not_gt (fun h => hne ⟨s,mem_filter.mpr ⟨hs,h⟩⟩)) (hn s hs)
    have hi := hs (Classical.arbitrary n)
    have hh := sum_nonneg (s := A.filter (Classical.arbitrary n ∈ ·)) (f := w)
      (fun _ hs => hn _ (mem_filter.mp hs).1)
    linarith
  have ht : ∃ s ∈ B, s.Nonempty := by
    obtain ⟨s,hs⟩ := hne
    obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    have hA : ∃ t ∈ A, t.Nonempty := by
      by_contra hA
      have he (t : Finset n) (ht : t ∈ A) : t = ∅ :=
        not_nonempty_iff_eq_empty.mp (fun hu => hA ⟨t,ht,hu⟩)
      apply ha
      ext t
      rw [mem_singleton]
      constructor
      · exact he t
      · intro he'
        rw [he',←he s hs]
        exact hs
    obtain ⟨t,ht,hn'⟩ := hA
    have hu' := hu _ hs _ ht
    exact ⟨_,mem_filter.mpr ⟨hu',hs'.trans_le (hm _ hs _ hu' subset_union_left)⟩,
      hn'.mono subset_union_right⟩
  obtain ⟨N,C,he,hc,hf⟩ := lift_rare hb ht (fun x => w x.val)
    (fun x => (mem_filter.mp x.property).2)
    (fun x y he => hm _ (mem_filter.mp x.property).1 _ (mem_filter.mp y.property).1 he) hv
  obtain ⟨i,hi⟩ := h _ C he hc
  have hw : C.card ≤ 2 * (C.filter (i ∈ ·)).card := by
    have hh : (C.card : ℚ) ≤ 2 * ((C.filter (i ∈ ·)).card : ℚ) := by linarith
    exact_mod_cast hh
  exact (hf i).not_ge hw

lemma uniform_from_weighted (n : Type u) [DecidableEq n]
    (h : IncreasingStatement n) : UniformStatement n := by
  intro A ha hu
  obtain ⟨i,hi⟩ := h A ha hu (fun _ => 1) (by simp) (by simp)
  refine ⟨i,?_⟩
  simp only [sum_const, nsmul_eq_mul, mul_one] at hi
  have hh : (A.card : ℝ) ≤ 2 * ((A.filter (i ∈ ·)).card : ℝ) := by linarith
  have hn : A.card ≤ 2 * (A.filter (i ∈ ·)).card := by exact_mod_cast hh
  have hq : (A.card : ℚ) ≤ 2 * ((A.filter (i ∈ ·)).card : ℚ) := by exact_mod_cast hn
  linarith

theorem frankl_iff_increasing :
    (∀ (n : Type u) [DecidableEq n] [Nonempty n], UniformStatement n) ↔
    (∀ (n : Type u) [DecidableEq n] [Nonempty n], IncreasingStatement n) :=
  ⟨weighted_from_uniform, fun h n _ _ => uniform_from_weighted n (h n)⟩

end FranklPosterior

#print axioms FranklPosterior.frankl_iff_increasing
