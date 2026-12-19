import FormalConjectures.Wikipedia.RefactorableNumber
/-! A refactorable multiple in the same arithmetic progression. -/

open RefactorableNumber

namespace OpenProblemsAttempt

theorem solution : ∀ m n₀ : ℕ, 1 ≤ m → n₀.IsRefactorable →
      ∃ n : ℕ, n₀ < n ∧ n.IsRefactorable ∧ n ≡ n₀ [MOD m] := by
  intro m n₀ hm hn
  -- Choose a new prime whose powers preserve the residue class.
  obtain ⟨p, hp, hlt, hmod⟩ := Nat.exists_prime_gt_modEq_one n₀ (show m ≠ 0 by omega)
  have hcop : n₀.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun h => hlt.not_ge (Nat.le_of_dvd hn.pos h))).symm
  have hpow : p ∣ p ^ (p - 1) := dvd_pow_self _ (by have := hp.two_le; omega)
  have hbig : 1 < p ^ (p - 1) :=
    lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (pow_pos hp.pos _) hpow)
  have hgt : n₀ < n₀ * p ^ (p - 1) := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hbig hn.pos
  refine ⟨n₀ * p ^ (p - 1), hgt, ⟨hn.1.trans hgt.le, ?_⟩, ?_⟩
  · -- The new, coprime factor has exactly p divisors.
    rw [(hcop.pow_right (p - 1)).card_divisors_mul, ← ArithmeticFunction.sigma_zero_apply
      (p ^ (p - 1)), ArithmeticFunction.sigma_zero_apply_prime_pow hp,
      Nat.sub_add_cancel hp.one_le]
    exact Nat.mul_dvd_mul hn.2 hpow
  · simpa only [one_pow, mul_one] using (hmod.pow (p - 1)).mul_left n₀

end OpenProblemsAttempt
