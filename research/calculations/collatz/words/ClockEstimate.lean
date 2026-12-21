import Alphabet

/-!
# Accuracy of the parity scaling on a high shortcut interval

The scaled height is nondecreasing. A departure above 2^n adds at
most a 2^(-n) fraction of the scaled height at the right endpoint.
-/

namespace CollatzAlphabet
open CollatzVisits
noncomputable section

def oddCount (x t : ℕ) : ℕ := odds t x

lemma count_le (x t : ℕ) : oddCount x t ≤ t := odds_le t x

def scaled (x t : ℕ) : ℚ := (2:ℚ)^t * (T^[t] x:ℚ) / 3^(oddCount x t)

lemma scaled_nonneg (x t : ℕ) : 0 ≤ scaled x t := by unfold scaled; positivity

lemma scaled_step (x t : ℕ) :
    scaled x (t+1) - scaled x t =
    if Even (T^[t] x) then 0 else (2:ℚ)^t/(3^(oddCount x t)*3) := by
  unfold scaled oddCount
  rw [odds_last,Function.iterate_succ_apply',pow_succ]
  split <;> rename_i he
  · have hh : 2*(T (T^[t] x):ℚ) = (T^[t] x:ℚ) := by exact_mod_cast peel_even he
    rw [add_zero,mul_assoc,hh,sub_self]
  have hh : 2*(T (T^[t] x):ℚ) = 3*(T^[t] x:ℚ)+1 := by exact_mod_cast peel_odd he
  rw [mul_assoc,hh,pow_succ]
  ring

lemma scaled_mono (x : ℕ) : Monotone (scaled x) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [←sub_nonneg,scaled_step]
  split <;> positivity

lemma scaled_high {x n t : ℕ} (ht : 2^n ≤ T^[t] x) :
    (2:ℚ)^n * (scaled x (t+1)-scaled x t) ≤ scaled x t := by
  rw [scaled_step]
  split
  · rw [mul_zero]; exact scaled_nonneg _ _
  have hu : (2:ℚ)^n ≤ (T^[t] x:ℚ) := by exact_mod_cast ht
  rw [scaled]
  field_simp
  linarith

lemma scaled_close {x n a b i : ℕ}
    (hhigh : ∀ t, a ≤ t → t ≤ b → 2^n ≤ T^[t] x) (hai : a ≤ i) (hib : i ≤ b) :
    (2:ℚ)^n * |scaled x b - scaled x i| ≤ b * scaled x b := by
  rw [abs_of_nonneg (sub_nonneg.mpr (scaled_mono x hib))]
  have hh (j : ℕ) (hj : i ≤ j) (hb : j ≤ b) :
      (2:ℚ)^n * (scaled x j - scaled x i) ≤ j * scaled x b := by
    induction j,hj using Nat.le_induction with
    | base =>
      rw [sub_self,mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (scaled_nonneg _ _)
    | succ j hj ih =>
      have h : j ≤ b := by omega
      have hs := (scaled_high (hhigh j (hai.trans hj) h)).trans (scaled_mono x h)
      rw [Nat.cast_succ]
      linarith [ih h]
  exact hh b hib le_rfl

end
end CollatzAlphabet
