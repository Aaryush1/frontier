import PrefixDef

/-! # Prefix complexity with a controlled ratio between consecutive scales -/

namespace CollatzAlphabet.Novel

def step (d : ℕ) := 7*d+45

/-- At a sufficiently large scale n, a horizon of 2^(step d) times n
suffices to see more than 2^d times the word length in distinct words. -/
def RichPrefixes (f : ℕ → ℕ) (seq : ℕ → ℕ → Bool) : Prop :=
  ∀ d : ℕ, ∃ R n₀ : ℕ, R+8 ≤ 2^(step d) ∧ ∀ n ≥ n₀, ∀ x ≤ 2^n,
    Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iic (R*n)) →
    2^d*(8*n) < prefixCount (seq x) (8*n) (R*n)

end CollatzAlphabet.Novel
