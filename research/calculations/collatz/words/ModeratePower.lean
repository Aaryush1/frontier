import GrowthDefs

/-!
# Uniform denominators for bounded signed prime powers

Multiplication by 6^(DN) makes both integer exponents nonnegative.
The numerator is then at most 2^(6DN).
-/

namespace Vocabulary
open Filter

namespace SequenceLattice

private lemma shifted_nat (u : ℤ) {m : ℕ} (h : u.natAbs ≤ m) :
    ((u + (m:ℤ)).toNat : ℤ) = u + (m:ℤ) := by
  omega

lemma clear_signed (u v : ℤ) (m : ℕ) (hm : u.natAbs + v.natAbs ≤ m) :
    (2:ℚ)^u * 3^v * (1 * 6^m) = ((2:ℤ)^(u+(m:ℤ)).toNat * 3^(v+(m:ℤ)).toNat : ℤ) := by
  push_cast
  rw [one_mul,show (6:ℚ) = 2*3 by norm_num,mul_pow]
  have he (p : ℚ) (hp : p ≠ 0) (z : ℤ) (hz : z.natAbs ≤ m) :
      p^(z+(m:ℤ)).toNat = p^z * p^m := by
    rw [← zpow_natCast,shifted_nat _ hz,zpow_add₀ hp,zpow_natCast]
  rw [he 2 (by norm_num) u (by omega),he 3 (by norm_num) v (by omega)]
  ring

lemma signed_bound (u v : ℤ) (m : ℕ) (hm : u.natAbs + v.natAbs ≤ m) :
    ((2:ℤ)^(u+(m:ℤ)).toNat * 3^(v+(m:ℤ)).toNat).natAbs ≤ 2^(6*m) := by
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  change (2:ℕ)^(u+(m:ℤ)).toNat * 3^(v+(m:ℤ)).toNat ≤ _
  apply (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) (v+(m:ℤ)).toNat)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end SequenceLattice

theorem moderate_power (N : ℕ → ℕ) (u v : ℕ → ℤ) (D : ℕ)
    (h : ∀ n, (u n).natAbs + (v n).natAbs ≤ D*N n) :
    Moderate N (↑(fun n => (2:ℚ)^(u n) * 3^(v n)) : BoundaryField) := by
  let y := fun n => (2:ℤ)^(u n+((D*N n:ℕ):ℤ)).toNat * 3^(v n+((D*N n:ℕ):ℤ)).toNat
  refine ⟨1,D,6*D,by decide,y,?_,?_⟩
  · apply Eventually.of_forall
    intro n
    rw [mul_assoc]
    exact SequenceLattice.signed_bound _ _ _ (h n)
  rw [common,integral,← Germ.coe_mul]
  apply Germ.coe_eq.mpr
  filter_upwards with n
  simpa only [Pi.mul_apply,Nat.cast_one] using SequenceLattice.clear_signed _ _ _ (h n)

end Vocabulary
