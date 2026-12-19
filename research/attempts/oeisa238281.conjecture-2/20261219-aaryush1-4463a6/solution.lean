import FormalConjectures.OEIS.«238281»

/-!
The updated Formal Conjectures catalog lists n = 14 and n = 286.
Here we check the first obstruction by finding every index at which
the prime counts agree, then using the additional primality condition.
All intervals use the pinned half-open convention.
-/

namespace OpenProblemsAttempt

def hits (k : ℕ) : Prop :=
  Nat.primeCounting (k * 14) - Nat.primeCounting ((k - 1) * 14) =
    Nat.primeCounting ((k + 1) * 14) - Nat.primeCounting (k * 14)

instance (k : ℕ) : Decidable (hits k) := by unfold hits; infer_instance

set_option maxRecDepth 6000 in
lemma candidates : (List.range 14).filter (fun k => decide (hits k)) = [4, 12] := by
  decide +kernel

theorem solution : ¬ (∀ n : ℕ, 1 < n → n ≠ 8 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (2 * k + 1).Prime ∧
      Nat.primeCounting (k * n) - Nat.primeCounting ((k - 1) * n) =
      Nat.primeCounting ((k + 1) * n) - Nat.primeCounting (k * n)) := by
  intro h
  obtain ⟨k, _, hk, hp, he⟩ := h 14 (by decide) (by decide)
  have hm : k ∈ (List.range 14).filter (fun j => decide (hits j)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hk, decide_eq_true he⟩
  rw [candidates] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> exact absurd hp (by decide)

end OpenProblemsAttempt
