import TwinHold
/-!
# Average 2-adic waiting costs

A lift of the exponent bounds ν₂(3^m−1) by 3 + ν₂(m). Legendre's
factorial estimate then bounds its average uniformly on every prefix.
-/
open Finset
namespace CollatzVisits.Twins
noncomputable section

@[simp] lemma delay_zero : delay 0 = 0 := by simp [delay]

lemma delay_bound (m : ℕ) : delay m ≤ 3 + padicValNat 2 m := by
  by_cases hm : m = 0
  · simp [hm]
  have h2 : 0 < 2*m := by omega
  have ha := padicValNat.pow_two_sub_one (x := 3) (by decide) (by decide) h2.ne'
    (show Even (2*m) from ⟨m,by omega⟩)
  have hb : 3^m-1 ∣ 3^(2*m)-1 := by
    rw [← Int.natCast_dvd_natCast, Int.natCast_sub (by exact one_le_pow₀ (by decide)),
      Int.natCast_sub (by exact one_le_pow₀ (by decide))]
    push_cast
    rw [mul_comm 2 m,pow_mul]
    exact ⟨(3:ℤ)^m+1,by ring⟩
  have hc : delay m ≤ padicValNat 2 (3^(2*m)-1) :=
    (padicValNat_dvd_iff_le (positive_modulus h2).ne').mp (dvd_trans pow_padicValNat_dvd hb)
  rw [padicValNat.mul (by decide : 2 ≠ (0:ℕ)) hm] at ha
  have h1 : padicValNat 2 2 = 1 := padicValNat.self (by decide)
  have h4 : padicValNat 2 4 = 2 := by
    rw [show (4:ℕ) = 2^2 by decide,padicValNat.pow,h1]
  rw [show (3:ℕ)+1 = 4 by decide,show (3:ℕ)-1 = 2 by decide,h4,h1] at ha
  omega

lemma valuation_sum (n : ℕ) :
    ∑ m ∈ range (n+1), padicValNat 2 m = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), add_comm]

lemma delay_sum (n : ℕ) : ∑ i ∈ range n, delay i ≤ 4*n := by
  cases n with
  | zero => simp
  | succ n =>
    apply (sum_le_sum (s := range (n+1)) (fun i _ => delay_bound i)).trans
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,valuation_sum]
    have := padicValNat_factorial_le 2 n
    omega

lemma delay_le (m : ℕ) : delay m ≤ 4*(m+1) :=
  le_trans (single_le_sum (f := delay) (fun _ _ => Nat.zero_le _) (self_mem_range_succ m))
    (delay_sum _)

end
end CollatzVisits.Twins
