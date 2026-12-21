import TwinDensity

/-!
# Fluctuation of the odd count in a complete binary block
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


lemma separate (r a d : ℕ) :
    odds r (2^r * d + a) = odds r a ∧
    T^[r] (2^r * d + a) = 3^(odds r a) * d + T^[r] a := by
  induction r generalizing a d with
  | zero => simp
  | succ r ih =>
    have parity : Even (2^(r+1) * d + a) ↔ Even a := by
      rw [pow_succ',mul_assoc,Nat.even_iff,Nat.even_iff]
      omega
    rw [odds_succ,odds_succ (t:=r) (n:=a),Function.iterate_succ_apply,Function.iterate_succ_apply]
    by_cases h : Even a
    · have step : T (2^(r+1)*d+a) = 2^r*d + T a := by
        have eq := peel_even (parity.mpr h)
        rw [pow_succ',mul_assoc] at eq ⊢
        have := peel_even h
        omega
      rw [if_pos h,if_pos (parity.mpr h),step,add_zero,add_zero]
      exact ih (T a) d
    have step : T (2^(r+1)*d+a) = 2^r*(3*d) + T a := by
      have eq := peel_odd (mt parity.mp h)
      rw [pow_succ',mul_assoc] at eq ⊢
      rw [mul_left_comm (2^r) 3]
      have := peel_odd h
      omega
    have hi := ih (T a) (3*d)
    rw [if_neg h,if_neg (mt parity.mp h),step,hi.1,hi.2,pow_succ,mul_assoc]
    exact ⟨rfl,rfl⟩

def dev (r a : ℕ) : ℝ := 2*(odds r a:ℝ) - r

lemma variance_step (r a : ℕ) :
    dev (r+1) a ^ 2 + dev (r+1) (2^r+a) ^ 2 = 2*dev r a ^ 2 + 2 := by
  have h := separate r a 1
  simp only [mul_one] at h
  have hp : Even (T^[r] (2^r+a)) ↔ ¬Even (T^[r] a) := by
    rw [h.2,Nat.even_iff,Nat.even_iff]
    have odd' : Odd (3^odds r a : ℕ) := Odd.pow (by decide)
    rw [Nat.odd_iff] at odd'
    omega
  simp only [dev, odds_last,h.1,hp]
  by_cases e : Even (T^[r] a) <;> simp [e] <;> ring

lemma variance (r : ℕ) :
    ∑ a ∈ range (2^r), dev r a ^ 2 = 2^r * (r : ℝ) := by
  induction r with
  | zero => simp [dev]
  | succ r ih =>
    rw [pow_succ, mul_two, sum_range_add, ←sum_add_distrib]
    simp_rw [variance_step]
    rw [sum_add_distrib,←mul_sum,ih,sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring

lemma deviation_mean (r : ℕ) :
    ∑ a ∈ range (2^r), |dev r a| ≤ 2^r * √(r:ℝ) := by
  have b := sum_mul_sq_le_sq_mul_sq (range (2^r)) (fun _ => (1:ℝ)) (fun a => |dev r a|)
  simp only [one_mul,one_pow,sq_abs,variance,sum_const,card_range,nsmul_eq_mul,mul_one] at b
  push_cast at b
  have h := sq_sqrt (Nat.cast_nonneg (α:=ℝ) r)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,h]
  linarith

end
end CollatzVisits.Transfer

