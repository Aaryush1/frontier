import BinaryFactors

/-!
# A local factor count and a uniform lower bound

For fixed slopes, only a linearly long prefix of the trajectory needs to
be inspected. The bound is uniform in starts of at most linear bit size.
-/
noncomputable section
namespace CollatzAlphabet
open Finset

def prefixCount (y : ℕ → Bool) (w l : ℕ) : ℕ :=
  #((Finset.range l).image (Rauzy.word y w))

def PrefixGrowth (f : ℕ → ℕ) (seq : ℕ → ℕ → Bool) : Prop :=
  ∀ C J : ℕ, ∃ R n₀ : ℕ, 1 ≤ R ∧ ∀ n ≥ n₀, ∀ x ≤ 2^(J*n),
    Set.InjOn (fun t : ℕ => f^[t] x) (Set.Iic (R*n)) →
    C*n < prefixCount (seq x) n (R*n)

end CollatzAlphabet
