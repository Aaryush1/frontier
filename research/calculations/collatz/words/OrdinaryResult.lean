import OrdinaryJump
import Shortcut

/-!
# Factor complexity for the ordinary Collatz map

The entire argument applies without changing the initial value, even
when the first ordinary value happens to be even.
-/

namespace CollatzAlphabet
open CollatzConjecture

theorem ordinary_jumps {x : ℕ} (hi : Function.Injective (fun i : ℕ => collatzStep^[i] x)) :
    Jumps (ordinaryBits x) :=
  (shortcut_jumps (shortcut_injective_of_ordinary hi)).ordinary

theorem ordinary_superlinear {x : ℕ} (hi : Function.Injective (fun i : ℕ => collatzStep^[i] x))
    (C M : ℕ) : ∃ n ≥ M, C*n < factors (ordinaryBits x) n :=
  (ordinary_jumps hi).superlinear C M

end CollatzAlphabet
