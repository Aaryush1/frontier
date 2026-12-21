import Alphabet

/-!
# Interfaces for bounded parses of one-sided binary words

Special colors appear frequently. From one occurrence we can parse through
the next special occurrence, or jump to any nearby copy of the same color.
-/
namespace CollatzAlphabet
open Finset

structure ParseGraph (y : ℕ → Bool) (C n : ℕ) where
  color : ℕ → Letter
  S : Finset Letter
  V : Finset Letter
  cs : #S ≤ 2*C
  cv : #V ≤ 6*C
  size : ∀ v ∈ V, v.1 ≤ (4*C+1)*n
  near : ∀ i, ∃ j, i ≤ j ∧ j ≤ i+4*C*n ∧ color j ∈ S
  arc : ∀ i j, i < j → color i ∈ S → color j ∈ S →
    (∀ k, i < k → k < j → color k ∉ S) → Parses y V i (j-i) 1
  jump : ∀ i j, i < j → j ≤ i+n → color i ∈ S →
    color j = color i → Parses y V i (j-i) 1

end CollatzAlphabet
