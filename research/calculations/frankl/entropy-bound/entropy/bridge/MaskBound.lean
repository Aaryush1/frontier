import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Masked entropy hypothesis

This proposition is a premise of the amplification argument. Its form is
motivated by the posterior-resampling inequality of Y. Yang and Y. Zhang.
It does not assume an instance at any numerical threshold.
-/

namespace FranklMask

open Finset

/-- A low-frequency input law on a finite family, one of whose members M
contains all the others. Any list A containing unions of unmasked rows
can act as the codebook for the unmasked part of both output laws. -/
def MaskBound (c : ℝ) : Prop :=
  ∀ (n : ℕ) (F A : Finset (Finset (Fin n))) (P : Finset (Fin n) → ℝ)
    (M : Finset (Fin n)),
    (∀ x ∈ F, 0 ≤ P x) → (∑ x ∈ F, P x) = 1 →
    (∀ i : Fin n, (∑ x ∈ F.filter (i ∈ ·), P x) ≤ c) →
    M ∈ F → (∀ x ∈ F, x ⊆ M) → A.Nonempty →
    (∀ x ∈ F, x ≠ M → ∀ y ∈ F, y ≠ M → x ∪ y ∈ A) →
    7 * (∑ x ∈ F, -(P x * Real.log (P x))) ≤
      7 * Real.log 2 + (4 * (1 - P M) + 3 * (1 - P M)^2) * Real.log A.card

end FranklMask
