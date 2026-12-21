import UniformHeight
import JumpProof

/-!
# Parity complexity of an infinite nonrepeating shortcut trajectory

At every fixed target slope, the complexity must exceed the corresponding
linear bound at arbitrarily large lengths. The stronger jumps property
specifies what happens at the exceptional lengths of small complexity.
-/
namespace CollatzAlphabet
open CollatzVisits

theorem shortcut_jumps {x : ℕ} (hi : Function.Injective (fun i : ℕ => T^[i] x)) :
    Jumps (bits x) := jump_of_height Vocabulary.height_law hi

theorem shortcut_superlinear {x : ℕ} (hi : Function.Injective (fun i : ℕ => T^[i] x))
    (C M : ℕ) : ∃ n ≥ M, C*n < factors (bits x) n :=
  (shortcut_jumps hi).superlinear C M

end CollatzAlphabet
