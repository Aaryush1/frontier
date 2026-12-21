import BinaryMorphism
import OrdinaryTiles
import Dichotomy

/-!
# Exponentially growing morphic parity characterizes bounded orbits

For both Collatz clocks, the uniform height bound excludes repeated
windows after prefixes with short tile descriptions. Bounded orbits are
eventually periodic and their binary kernels are finite.
-/

namespace CollatzAlphabet
open CollatzVisits CollatzConjecture

theorem shortcut_morphic_iff (x : ℕ) :
    IsExponentiallyMorphic (bits x) ↔ ∃ B : ℕ, ∀ n : ℕ, T^[n] x ≤ B := by
  constructor
  · intro hm
    rw [bounded_iff_repeat]
    exact fun hi ↦ no_repeated_tiles Vocabulary.height_law hi hm.repeated_tiles
  · intro hb
    have hk : 1 < (2:ℕ) := by decide
    exact .of_binary_kernel (((shortcut_automatic_iff x hk).mpr hb).finite_kernel hk)

theorem ordinary_morphic_iff (x : ℕ) :
    IsExponentiallyMorphic (ordinaryBits x) ↔ ∃ B : ℕ, ∀ n : ℕ, collatzStep^[n] x ≤ B := by
  constructor
  · intro hm
    rw [bounded_iff_repeat]
    exact fun hi ↦ no_ordinary_repeated_tiles Vocabulary.height_law hi hm.repeated_tiles
  · intro hb
    have hk : 1 < (2:ℕ) := by decide
    exact .of_binary_kernel (((ordinary_automatic_iff x hk).mpr hb).finite_kernel hk)

end CollatzAlphabet
