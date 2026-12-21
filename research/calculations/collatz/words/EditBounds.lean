import Alignment
import LZConclusions
import RelativeGrowth

/-!
# Superlogarithmic distance in the Levenshtein metric

The finite lower bounds allow arbitrary comparison lengths. The comparison
word itself may vary with the prefix length, subject only to the common
linear bound for factors lying entirely in the comparison word.
-/

namespace CollatzAlphabet.Novel
open Finset Filter CollatzVisits CollatzConjecture
variable {f : ℕ → ℕ} {seq : ℕ → ℕ → Bool}

theorem RichPrefixes.edits (h : RichPrefixes f seq) (A K : ℕ) :
    ∃ H : ℕ, ∀ {N J x M : ℕ} {z : ℕ → Bool}, H < N → J^2 ≤ N → x ≤ 2^J →
      Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
      (∀ w > 0, #(finiteWords z M w) ≤ K*w) →
      A * Nat.log 2 N < levenshtein (seq x) z N M := by
  obtain ⟨H,hh⟩ := h.hits A K
  refine ⟨H,?_⟩
  intro N J x M z hN hJ hx hi hz
  obtain ⟨S,hs,hm⟩ := (levenshtein_alignment (seq x) z N M).cuts
  exact (hh hN hJ hx hi hz hm.first).trans_le hs

theorem RichPrefixes.relative_edits (h : RichPrefixes f seq) (A K : ℕ) :
    ∃ H : ℕ, ∀ {N J x M : ℕ} {z : ℕ → Bool}, H*(J+1) < N → x ≤ 2^J →
      Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio N) →
      (∀ w > 0, #(finiteWords z M w) ≤ K*w) →
      A * Nat.log 2 (N/(J+1)) < levenshtein (seq x) z N M := by
  obtain ⟨H,hh⟩ := h.relative_cost A K
  refine ⟨H,?_⟩
  intro N J x M z hN hx hi hz
  obtain ⟨S,hs,hm⟩ := (levenshtein_alignment (seq x) z N M).cuts
  exact (hh hN hx hi (hm.first.bounds hz)).trans_le hs

variable {x K : ℕ} {z : ℕ → Bool}

theorem RichPrefixes.edit_growth (h : RichPrefixes f seq)
    (hi : Function.Injective (fun i : ℕ ↦ f^[i] x))
    (hz : ∀ w > 0, factors z w ≤ K*w) (M : ℕ → ℕ) :
    Superlogarithmic (fun N ↦ levenshtein (seq x) z N (M N)) := by
  intro A
  obtain ⟨H,hh⟩ := h.edits A K
  filter_upwards [eventually_gt_atTop H,eventually_ge_atTop (x^2)] with N hN hJ
  apply hh hN hJ Nat.lt_two_pow_self.le hi.injOn
  exact fun w hw ↦ (prefix_below_factors z w (M N+1-w)).trans (hz w hw)

theorem shortcut_edits (hi : Function.Injective (fun i : ℕ ↦ T^[i] x))
    (hz : ∀ w > 0, factors z w ≤ K*w) (M : ℕ → ℕ) :
    Tendsto (fun N : ℕ ↦ (levenshtein (bits x) z N (M N) : ℝ) /
      Real.logb 2 (N : ℝ)) atTop atTop :=
  (shortcut_rich.edit_growth hi hz M).tendsto

theorem ordinary_edits (hi : Function.Injective (fun i : ℕ ↦ collatzStep^[i] x))
    (hz : ∀ w > 0, factors z w ≤ K*w) (M : ℕ → ℕ) :
    Tendsto (fun N : ℕ ↦ (levenshtein (ordinaryBits x) z N (M N) : ℝ) /
      Real.logb 2 (N : ℝ)) atTop atTop :=
  (ordinary_rich.edit_growth hi hz M).tendsto

end CollatzAlphabet.Novel
