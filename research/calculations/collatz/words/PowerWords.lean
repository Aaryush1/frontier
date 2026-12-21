import Mathlib

/-!
# Rational S-unit variables and their monomials
-/

namespace Vocabulary
variable {σ : Type}

/-- A moving rational number with primes confined to 2 and 3. -/
def powerVariable (A B : σ → ℕ → ℤ) (j : σ) (n : ℕ) : ℚ :=
  (2:ℚ)^(A j n) * 3^(B j n)

/-- Evaluate a monomial at the S-unit variables. -/
def powerMonomial (A B : σ → ℕ → ℤ) (e : σ →₀ ℕ) (n : ℕ) : ℚ :=
  e.prod fun j t => powerVariable A B j n ^ t

end Vocabulary
