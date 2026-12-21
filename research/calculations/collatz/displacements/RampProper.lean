import RampLength
/-!
# Properness of the harmonic affine length

A large offset cannot have small harmonic length, even if its
representatives form very atypical binary digit patterns.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

lemma tau_abs (k : ℤ) : tau (k.natAbs:ℤ) = tau k := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 k with hk | hk
  · rw [abs_of_nonneg hk]
  rw [abs_of_nonpos hk,tau_neg]

theorem tau_large {M : ℕ} (hm : 0 < M) {k : ℤ}
    (hk : 2^(2^(1100*M^2)) ≤ k.natAbs) : (M:ℝ) ≤ tau k := by
  let J := Nat.log 2 k.natAbs
  have hJ : 2^(1100*M^2) ≤ J := Nat.le_log_of_pow_le (by decide) hk
  have hp : 0 < k.natAbs := lt_of_lt_of_le (by positivity) hk
  have hx : 2^J ≤ k.natAbs := Nat.pow_log_le_self 2 hp.ne'
  have hy : k.natAbs ≤ 2^(J+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  rw [← tau_abs k]
  exact (height_uniform hm hJ hx hy (le_refl _)).trans (le_limit _ _)

theorem tau_proper (A : ℝ) : ∃ B : ℕ, ∀ k : ℤ, B ≤ k.natAbs → A < tau k := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max A 0)
  have ha := lt_of_le_of_lt (le_max_left _ _) hM
  have hm : 0 < M := by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hM
  exact ⟨2^(2^(1100*M^2)),fun k hk => ha.trans_le (tau_large hm hk)⟩

lemma affine_dominates : ∃ K : ℝ, 1 ≤ K ∧ ∀ m : ℕ, ∀ k : ℤ,
    tau k ≤ 2*heightLimit (m,k) + K := by
  obtain ⟨K,hk,h⟩ := limit_majorant
  refine ⟨K,hk,fun m k => ?_⟩
  have ht : tau k ≤ heightLimit (m,0) + heightLimit (m,k) := by
    simpa [tau] using (affine_triangle m 0 0 k).2
  have hb := h (m,0)
  have hz : weight (m,0) = 0 := by simp [weight,offset]
  rw [hz] at hb
  have h1 : height (m,0) ≤ heightLimit (m,k) := floor_limit (m,k)
  linarith [mul_le_mul_of_nonneg_left (live_le_one (m,0)) (show 0 ≤ K by linarith)]

theorem affine_proper (A : ℝ) : Set.Finite {s : S | heightLimit s ≤ A} := by
  obtain ⟨K,_,h⟩ := affine_dominates
  obtain ⟨B,hB⟩ := tau_proper (2*A+K)
  obtain ⟨M,hM⟩ := exists_nat_gt A
  apply ((Set.finite_Iic M).prod (Set.finite_Icc (-(B:ℤ)) B)).subset
  rintro ⟨m,k⟩ hs
  change heightLimit (m,k) ≤ A at hs
  have hm : (m:ℝ) ≤ A := (floor_limit _).trans hs
  have hl : m < M := by exact_mod_cast hm.trans_lt hM
  have hk : k.natAbs < B := by
    by_contra! he
    linarith [hB k he,h m k]
  exact ⟨hl.le,by exact ⟨by omega,by omega⟩⟩

end
end CollatzVisits.Twins
