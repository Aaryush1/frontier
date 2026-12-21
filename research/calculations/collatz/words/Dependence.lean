import Scale

/-!
# Dependence from a fixed coefficient palette

If each of more than q field elements becomes a polynomial combination of
the same q elements after clearing denominators, there is a nonzero
polynomial relation linear in the field elements. Only the strong rank
condition on the polynomial ring is needed.
-/

namespace Vocabulary
open Finset

theorem dep_of_small {ι δ σ K : Type} [Fintype ι] [Fintype δ] [Field K] [Algebra ℚ K]
    (φ : Poly σ →ₐ[ℚ] K) (x : ι → K) (c : δ → K)
    (hcard : Fintype.card δ < Fintype.card ι)
    (hex : ∀ i, ∃ (D : Poly σ) (P : δ → Poly σ), D ≠ 0 ∧ φ D * x i = evaluate φ c P) :
    ∃ Q : ι → Poly σ, (∃ i, Q i ≠ 0) ∧ evaluate φ x Q = 0 := by
  classical
  choose D P hD he using hex
  have hli : ¬LinearIndependent (Poly σ) P := by
    intro h
    have hh := h.fintype_card_le_finrank
    rw [Module.finrank_pi] at hh
    exact hcard.not_ge hh
  obtain ⟨a,ha,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hli
  refine ⟨fun i => a i * D i, ⟨i,mul_ne_zero hi (hD i)⟩,?_⟩
  have heq (j : δ) : ∑ i, a i * P i j = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun ha j
  simp only [evaluate,map_mul,mul_assoc,he,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  simp only [← mul_assoc,← sum_mul,← map_mul,← map_sum,heq,map_zero,zero_mul]

end Vocabulary
