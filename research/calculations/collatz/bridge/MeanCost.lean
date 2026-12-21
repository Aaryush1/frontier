import ScaleMismatch

/-!
# Mean cost of coupling the two blocks
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


lemma mean_height (a b : ℕ) :
    ∑ u ∈ range (2^a), |(odds a u:ℝ)-b| ≤
      (2:ℝ)^a * (√(a:ℝ) + |(a:ℝ)-2*b|) := by
  have h (u) (_ : u ∈ range (2^a)) : |(odds a u:ℝ)-b| ≤ |dev a u| + |(a:ℝ)-2*b| := by
    have h₁ := le_abs_self (dev a u)
    have h₂ := neg_le_abs (dev a u)
    have h₃ := le_abs_self ((a:ℝ)-2*b)
    have h₄ := neg_le_abs ((a:ℝ)-2*b)
    have h₅ := abs_nonneg (dev a u)
    have h₆ := abs_nonneg ((a:ℝ)-2*b)
    unfold dev at *
    apply abs_le.mpr
    constructor <;> linarith
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_add]
  exact add_le_add_left (deviation_mean a) _

def scaled (C : ℝ) (a b n : ℕ) :=
  C * (√(a:ℝ) + |(a:ℝ)-2*b| + √((2:ℝ)*b+1)) / √((n:ℝ)+1)

def total (a b n r B : ℕ) :=
   ∑ u ∈ range (2^a), ∑ v ∈ range (3^b), ∑ i ∈ range (2^r), row a b n B u v i

lemma sum_cost {C : ℝ} (hC : 1 ≤ C) (bound : WalkBound C)
    (a b n r B : ℕ) (hr : n ≤ r) :
    total a b n r B ≤ 2^a * 3^b * 2^r * scaled C a b n := by
  have cp : 0 ≤ C := by linarith
  unfold total scaled
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm _ (√((n:ℝ)+1))]
  rw [mul_sum]
  simp_rw [mul_sum (s:=range (3^b))]
  apply le_trans (sum_le_sum (fun u hu ↦ sum_le_sum (fun v hv ↦
    longer_rows bound a b n r B u v (mem_range.mp hu) (mem_range.mp hv) hr)))
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left (mean_height a b) _ ) (by positivity)) (by positivity))
  exact le_of_eq (by ring)

theorem coupling : ∃ C : ℝ, 1 ≤ C ∧ ∀ a b n r B : ℕ, n ≤ r →
    total a b n r B ≤ 2^a * 3^b * 2^r * scaled C a b n := by
  obtain ⟨C,hC,bound⟩ := walk_upper
  exact ⟨C,hC,sum_cost hC bound⟩

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.coupling
