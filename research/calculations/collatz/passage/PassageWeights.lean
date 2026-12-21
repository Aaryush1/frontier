import PassageLabel
/-!
# Harmonic and counting measures on integer shells

The reciprocal estimates adapt the elementary digit argument of
CollatzVisits.Transfer.ResidueWeights from this project's bridge chapter.
They are included here so no mixing theory is required.
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

/-- Harmonic weights for true. Counting weights normalized by a for false. -/
def H (w : Bool) (f : ℕ → ℝ) (a b : ℕ) := ∑ i ∈ Ico a b, f i / ↑(if w then i else a)

variable {d a b c u i : ℕ} {f : ℕ → ℝ}

lemma H_add (f : ℕ → ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    H true f a b + H true f b c = H true f a c :=
  sum_Ico_consecutive (fun i => f i / i) hab hbc

lemma H_count (f : ℕ → ℝ) (a b : ℕ) :
    H false f a b = (∑ i ∈ Ico a b, f i) / a := by
  simp [H,sum_div]

lemma sum_by_digits (g : ℕ → ℝ) (d a b : ℕ) :
    ∑ n ∈ Ico (d*a) (d*b), g n = ∑ u ∈ range d, ∑ i ∈ Ico a b, g (d*i+u) := by
  by_cases hab : a ≤ b
  · induction b,hab using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [Nat.mul_succ,←sum_Ico_consecutive g (Nat.mul_le_mul_left d hb) (Nat.le_add_right _ _),
          ih,sum_Ico_eq_sum_range g,Nat.add_sub_cancel_left]
      simp_rw [sum_Ico_succ_top hb,sum_add_distrib]
  have hba : b ≤ a := by omega
  simp [Ico_eq_empty_of_le hba,Ico_eq_empty_of_le (Nat.mul_le_mul_left d hba)]

lemma single_digit {v : ℝ} (hv : 0 ≤ v ∧ v ≤ 1) (hu : u < d) (hi : 0 < i) :
    |v / i - d * (v / ↑(d*i+u))| ≤ 1/(i:ℝ) - 1/↑(i+1:ℕ) := by
  have hp : 0 < d := by omega
  have up : (u:ℝ) < d := by exact_mod_cast hu
  have hv' := hv.1
  have h₁ : d * (v / ↑(d*i+u)) ≤ v / i := by
    push_cast
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hv' (Nat.cast_nonneg (α:=ℝ) u)]
  have h₂ : v / ↑(i+1:ℕ) ≤ d * (v / ↑(d*i+u)) := by
    push_cast
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left up.le hv']
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  have le : (1:ℝ)/↑(i+1:ℕ) ≤ 1/(i:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by simp)
  have h := mul_le_of_le_one_left (sub_nonneg.mpr le) hv.2
  simp only [mul_sub,←mul_div_assoc,mul_one] at h
  linarith

lemma reciprocal_cost (hab : a ≤ b) :
    ∑ i ∈ Ico a b, ((1:ℝ)/i - 1/↑(i+1:ℕ)) ≤ 1/(a:ℝ) := by
  have h := sum_Ico_sub (fun i ↦ 1/(i:ℝ)) hab
  simp only [sum_sub_distrib] at h ⊢
  linarith [show (0:ℝ) ≤ 1 / b by positivity]

lemma H_digits (w : Bool) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hd : 0 < d) (ha : 0 < a)
    (hab : a ≤ b) : |(∑ u ∈ range d, H w (fun i ↦ f (d*i+u)) a b) - d * H w f (d*a) (d*b)| ≤
      d * (1/(a:ℝ)) := by
  cases w with
  | false =>
    simp_rw [H_count,←sum_div,sum_by_digits f d a b,Nat.cast_mul]
    rw [←mul_div_assoc,mul_div_mul_left _ _ (by positivity : (d:ℝ) ≠ 0),sub_self,abs_zero]
    positivity
  | true =>
    simp only [H,if_true]
    rw [sum_by_digits _ d a b,mul_sum,←sum_sub_distrib]
    have h : ∑ _ ∈ range d, (1:ℝ)/a = d*(1/(a:ℝ)) := by simp
    rw [←h]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum
    intro u hu
    rw [mul_sum,←sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans _ (reciprocal_cost hab)
    exact sum_le_sum fun i hi ↦ single_digit (hf _) (mem_range.mp hu) (ha.trans_le (mem_Ico.mp hi).1)

end
end CollatzVisits.Passage
