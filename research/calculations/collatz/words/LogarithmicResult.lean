import OrdinaryResult
import UniformLog

/-!
# Low parity complexity has logarithmic upper Banach density zero

For either Collatz clock, on any orbit with no repeated state, the
lengths for which the factor count is at most a given linear function
form a set of vanishing logarithmic density, uniformly over starting
locations of multiplicative intervals.
-/

namespace CollatzAlphabet
open CollatzVisits CollatzConjecture Finset
open scoped Classical

theorem shortcut_log_banach {x : ℕ} (hi : Function.Injective (fun i : ℕ => T^[i] x))
    (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ a b : ℕ, 0 < a → A*a ≤ b →
      (∑ n ∈ Icc a b with factors (bits x) n ≤ C*n, (n:ℝ)⁻¹) ≤
        ε * Real.log ((b:ℝ)/a) :=
  (shortcut_jumps hi).log_banach C hε

theorem ordinary_log_banach {x : ℕ}
    (hi : Function.Injective (fun i : ℕ => collatzStep^[i] x))
    (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ a b : ℕ, 0 < a → A*a ≤ b →
      (∑ n ∈ Icc a b with factors (ordinaryBits x) n ≤ C*n, (n:ℝ)⁻¹) ≤
        ε * Real.log ((b:ℝ)/a) :=
  (ordinary_jumps hi).log_banach C hε

end CollatzAlphabet
