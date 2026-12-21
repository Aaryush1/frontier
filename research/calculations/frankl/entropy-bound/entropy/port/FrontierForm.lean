import Improved
import FormalConjectures.Wikipedia.UnionClosed

/-!
# The partial bound in the notation of Formal Conjectures

This theorem is strictly weaker than the half-frequency target. It handles
the empty family, which satisfies this non-strict version trivially.
-/
open Finset
namespace Frankl4005

theorem frequency_rational {α : Type*} [Nonempty α] [DecidableEq α]
    (A : Finset (Finset α)) (hne : A ≠ {∅}) (uc : UnionClosed.IsUnionClosed A) :
    ∃ i : α, (801 / 2000 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact ⟨Classical.arbitrary α, by simp⟩
  have hn : FranklEntropy.HasNonemptySet A := by
    by_contra h
    apply hne
    obtain ⟨x, hx⟩ := hA
    have hzero (y : Finset α) (hy : y ∈ A) : y = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      exact fun hh => h ⟨y, hy, hh⟩
    ext s
    constructor
    · exact fun hs => mem_singleton.mpr (hzero s hs)
    · intro hs
      rw [mem_singleton.mp hs, ← hzero x hx]
      exact hx
  obtain ⟨i, hi⟩ := frequency_nat A uc hn
  refine ⟨i, ?_⟩
  have h : (#A : ℚ) * 4005 < (#{x ∈ A | i ∈ x} : ℚ) * 10000 := by exact_mod_cast hi
  linarith

end Frankl4005
#print axioms Frankl4005.frequency_rational
