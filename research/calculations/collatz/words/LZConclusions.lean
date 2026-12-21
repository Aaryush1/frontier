import RadiusBudget
import NovelBounds

/-!
# Superlogarithmic Lempel–Ziv phrase counts and Hamming separation

The minimum ranges over parses allowing self-overlapping copies and a
free final letter in every phrase. Hence the conclusion also holds for
any particular such parsing, including greedy parsing. Both variants
of the Collatz map use their own time and parity conventions.
-/

namespace CollatzAlphabet.Novel
open Filter CollatzVisits CollatzConjecture
variable {x K : ℕ} {z : ℕ → Bool}

theorem shortcut_lz (hi : Function.Injective (fun i : ℕ ↦ T^[i] x)) :
    Tendsto (fun N : ℕ ↦ (lzMin (bits x) N : ℝ) / Real.logb 2 (N : ℝ)) atTop atTop :=
  (shortcut_rich.lz_minimum hi).tendsto

theorem ordinary_lz (hi : Function.Injective (fun i : ℕ ↦ collatzStep^[i] x)) :
    Tendsto (fun N : ℕ ↦ (lzMin (ordinaryBits x) N : ℝ) / Real.logb 2 (N : ℝ)) atTop atTop :=
  (ordinary_rich.lz_minimum hi).tendsto

theorem shortcut_hamming (hi : Function.Injective (fun i : ℕ ↦ T^[i] x))
    (hz : ∀ w > 0, factors z w ≤ K*w) :
    Tendsto (fun N : ℕ ↦ (hamming (bits x) z N : ℝ) / Real.logb 2 (N : ℝ)) atTop atTop :=
  (shortcut_rich.hamming_distance hi hz).tendsto

theorem ordinary_hamming (hi : Function.Injective (fun i : ℕ ↦ collatzStep^[i] x))
    (hz : ∀ w > 0, factors z w ≤ K*w) :
    Tendsto (fun N : ℕ ↦ (hamming (ordinaryBits x) z N : ℝ) / Real.logb 2 (N : ℝ)) atTop atTop :=
  (ordinary_rich.hamming_distance hi hz).tendsto

end CollatzAlphabet.Novel
