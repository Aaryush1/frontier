import Harmonic

/-!
# Replacing harmonic weights by aligned residue averages
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {d a b u i : ℕ} {f : ℕ → ℝ}

lemma sum_by_digits (g : ℕ → ℝ) (d a b : ℕ) :
    ∑ n ∈ Ico (d*a) (d*b), g n = ∑ u ∈ range d, ∑ i ∈ Ico a b, g (d*i+u) := by
  simp_rw [sum_Ico_eq_sum_range,←Nat.mul_sub]
  exact block_scale g a d (b-a)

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

lemma H_digits (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (d : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    |(∑ u ∈ range d, H (fun i ↦ f (d*i+u)) a b) - d * H f (d*a) (d*b)| ≤
      d * (1/(a:ℝ)) := by
  unfold H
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

lemma J_parity (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (l w : ℕ) :
    |J (fun i ↦ f (2*i)) l w + J (fun i ↦ f (2*i+1)) l w - 2 * J f (l+1) w| ≤
      2 * (1/(2:ℝ)^l) := by
  have h := H_digits hf 2 (Nat.two_pow_pos l) (two_shift _ w)
  simp only [sum_range_succ,sum_range_zero,zero_add,add_zero,Nat.cast_ofNat,Nat.cast_pow] at h
  unfold J
  rw [show l+1+w=l+w+1 by omega,pow_succ' (2:ℕ) l,pow_succ' (2:ℕ) (l+w)]
  exact h

end
end CollatzVisits.Transfer
