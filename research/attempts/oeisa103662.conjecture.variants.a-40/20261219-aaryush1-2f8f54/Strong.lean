import FormalConjectures.OEIS.«103662»
/-! Necessary conditions for a zeroless fortieth power. -/
open OeisA103662 Nat

namespace Zeroless
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem necessary (b : ℕ) (h : IsValidZerolessPower 40 b) :
    b % 2 = 0 ∧ b % 5 ≠ 0 ∧ b ^ 40 ≡ 2 ^ 40 [MOD 2 ^ 40 * 25] := by
  obtain ⟨hb, h⟩ := h
  have h16 : b ^ 40 % 16 = if b % 2 = 0 then 0 else 1 := by
    have t : ∀ i : Fin 16, i.val ^ 40 % 16 = if i.val % 2 = 0 then 0 else 1 := by decide +kernel
    rw [Nat.pow_mod, ← show b % 16 % 2 = b % 2 by omega]
    exact t ⟨_, Nat.mod_lt _ (by decide)⟩
  have h25 : b ^ 40 % 25 = if b % 5 = 0 then 0 else 1 := by
    have t : ∀ i : Fin 25, i.val ^ 40 % 25 = if i.val % 5 = 0 then 0 else 1 := by decide +kernel
    rw [Nat.pow_mod, ← show b % 25 % 5 = b % 5 by omega]
    exact t ⟨_, Nat.mod_lt _ (by decide)⟩
  have lo : 10000 ≤ b ^ 40 := by
    have : 2 ^ 40 ≤ b ^ 40 := Nat.pow_le_pow_left hb _
    omega
  rw [digits_eq_cons_digits_div (by decide) (by omega),
      digits_eq_cons_digits_div (by decide) (by omega),
      digits_eq_cons_digits_div (by decide) (by omega),
      digits_eq_cons_digits_div (by decide) (by omega)] at h
  simp only [List.mem_cons, not_or] at h
  by_cases h5 : b % 5 = 0
  · have hp : 625 ∣ b ^ 40 := by
      have hd : 5 ∣ b := Nat.dvd_of_mod_eq_zero h5
      exact dvd_trans (pow_dvd_pow_of_dvd hd 4) (pow_dvd_pow b (by decide : 4 ≤ 40))
    have hz := Nat.mod_eq_zero_of_dvd hp
    split at h16
    · have z : b ^ 40 % 10000 = 0 := Nat.mod_lcm (show b ^ 40 ≡ 0 [MOD 16] from h16) (show b ^ 40 ≡ 0 [MOD 625] from hz)
      omega
    · have z : b ^ 40 % 10000 = 625 := Nat.mod_lcm (show b ^ 40 ≡ 625 [MOD 16] from h16) (show b ^ 40 ≡ 625 [MOD 625] from hz)
      omega
  · rw [if_neg h5] at h25
    split at h16
    · rename_i he
      refine ⟨he, h5, (modEq_and_modEq_iff_modEq_mul (by decide)).mp ⟨?_, h25⟩⟩
      exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero he) 40)
    · have z : b ^ 40 % 400 = 1 := Nat.mod_lcm (show b ^ 40 ≡ 1 [MOD 16] from h16) (show b ^ 40 ≡ 1 [MOD 25] from h25)
      omega

#print axioms necessary
end Zeroless
