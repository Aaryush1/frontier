import WindowAverage
/-!
# A lower bound on the central binomial probability

The square of the inverse central mass is at most 2n+3 for a fair
n-letter word. At even n the estimate improves to 2n+1.
-/
open Real
namespace CollatzVisits.Windows

lemma central_sq (n : ℕ) : (4^n)^2 ≤ (4*n+1)*(Nat.centralBinom n)^2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n+1)^2)
    calc
      _ = ((n+1)^2*16)*(4^n)^2 := by rw [pow_succ 4 n]; ring
      _ ≤ ((n+1)^2*16)*((4*n+1)*(Nat.centralBinom n)^2) :=
        Nat.mul_le_mul_left _ ih
      _ ≤ ((n+1)^2*16)*((4*n+1)*(Nat.centralBinom n)^2) + 4*(Nat.centralBinom n)^2 :=
        Nat.le_add_right _ _
      _ = (4*(n+1)+1)*((n+1)*Nat.centralBinom (n+1))^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ = _ := by ring

lemma central_even_sq (n : ℕ) :
    (2^(2*n))^2 ≤ (4*n+1)*((2*n).choose n)^2 := by
  simpa only [pow_mul,show (2:ℕ)^2 = 4 by decide,Nat.centralBinom_eq_two_mul_choose]
    using central_sq n

lemma central_all_sq (n : ℕ) : (2^n)^2 ≤ (2*n+3)*(n.choose (n/2))^2 := by
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with he | ho
  · have h := central_even_sq (n/2)
    rw [← he] at h
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  let j := n/2
  have h := central_even_sq (j+1)
  have he : 2*(j+1) = n+1 := by unfold j;omega
  have hc : n.choose (j+1) = n.choose j := by
    have : n = 2*j+1 := ho
    exact Nat.choose_symm_of_eq_add (by omega)
  rw [he,pow_succ 2 n,Nat.choose_succ_succ',hc,← two_mul] at h
  change (2^n)^2 ≤ (2*n+3)*(n.choose j)^2
  rw [show 4*(j+1)+1=2*n+3 by omega] at h
  apply le_of_mul_le_mul_left _ (by decide : 0 < (4:ℕ))
  nlinarith

lemma central (n : ℕ) : (2:ℝ)^n ≤ √(2*(n:ℝ)+3) * (n.choose (n/2):ℝ) := by
  have h : ((2:ℝ)^n)^2 ≤ (2*(n:ℝ)+3)*(n.choose (n/2):ℝ)^2 := by
    exact_mod_cast central_all_sq n
  have hs : ((2:ℝ)^n)^2 ≤ (√(2*(n:ℝ)+3) * (n.choose (n/2):ℝ))^2 := by
    rwa [mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ 2*n+3)]
  exact le_of_sq_le_sq hs (by positivity)

end CollatzVisits.Windows
