import PrefixDef

/-! # Bounding prefix complexity by positions in a later interval -/

namespace CollatzAlphabet.Novel
open Finset

/-- A bound on the number of observed length-8n words in terms of
selected positions at or after n, and strictly before the end of
the observation window. K is independent of the window length. -/
def BoundsFactors (y : ℕ → Bool) (N K : ℕ) (S : Finset ℕ) : Prop :=
  ∀ n m : ℕ, 0 < n → m+8*n ≤ N →
    prefixCount y (8*n) m ≤ (K+1)*(#(S ∩ Ico n (m+8*n))+1)*(8*n)

end CollatzAlphabet.Novel
