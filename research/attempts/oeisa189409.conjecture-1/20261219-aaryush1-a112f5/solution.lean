import FormalConjectures.OEIS.«189409»

/-!
The counterexample n = 9 is from OEIS Open, see Adamczewski,
arXiv:2608.11941, and DevSingh05/oeis-a189409 as recorded in the
newer Formal Conjectures catalog. This implementation only needs the
prime index evaluations from the pinned package and one exact division.
-/

namespace OpenProblemsAttempt

open OeisA189409

theorem at_nine : a 9 = 29 * 29 * 59180057841661 := by
  have hp : Nat.kthPrimorial 9 = 223092870 := by
    rw [Nat.kthPrimorial_succ 8, Nat.kthPrimorial_succ 7,
        Nat.kthPrimorial_succ 6, Nat.kthPrimorial_succ 5]
    simp
  rw [a, hp]
  decide

theorem solution : ¬ (∀ n : ℕ, Squarefree (a n)) := by
  intro h
  have hu := h 9 29 ⟨_, at_nine⟩
  exact absurd (Nat.isUnit_iff.mp hu) (by decide)

end OpenProblemsAttempt
