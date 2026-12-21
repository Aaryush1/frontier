import EvaluateWords

/-!
# Adjoining a polynomial combination of an independent tuple

Index the enlarged tuple by Option ι, putting the new element first at
none. Its defining relation has first coefficient 1, so every dependence
is a polynomial multiple of that relation.
-/

noncomputable section
namespace Vocabulary
open Finset
open scoped Classical

variable {ι σ K : Type} [Fintype ι] [Field K] [Algebra ℚ K]
  {φ : Poly σ →ₐ[ℚ] K} {u : ι → K}

theorem principal_adjoin {P : ι → Poly σ} {v : K}
    (hi : ∀ Q : ι → Poly σ, evaluate φ u Q = 0 → ∀ i, Q i = 0)
    (hv : v = evaluate φ u P) :
    Principal φ (fun j : Option ι ↦ j.elim v u)
      (fun j : Option ι ↦ j.elim 1 (fun i ↦ -P i)) := by
  refine ⟨⟨none,one_ne_zero⟩,?_,?_⟩
  · simp [evaluate,Fintype.sum_option,hv]
  intro Q hQ
  rw [evaluate,Fintype.sum_option] at hQ
  change φ (Q none)*v + ∑ i, φ (Q (some i))*u i = 0 at hQ
  have he : evaluate φ u (fun i ↦ P i * Q none + Q (some i)) = 0 := by
    rw [hv,evaluate,mul_sum,←sum_add_distrib] at hQ
    unfold evaluate
    apply Eq.trans _ hQ
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_add,map_mul]
    ring
  refine ⟨Q none,?_⟩
  rintro (_|i)
  · exact (one_mul _).symm
  change Q (some i) = -P i * Q none
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_right (hi _ he i)

end Vocabulary
