import Alphabet

/-!
# Factor growth after a low-complexity length

The dilation K depends on C and the sequence. The target slope R only
changes the threshold after which the assertion holds.
-/
namespace CollatzAlphabet

def Jumps (y : ℕ → Bool) : Prop :=
  ∀ C : ℕ, ∃ K : ℕ, 1 ≤ K ∧ ∀ R : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    factors y n ≤ C*n → R*n ≤ factors y (K*n)

end CollatzAlphabet
