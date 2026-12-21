import ResidueRecursion
import TaoCollatz.Syracuse.SyracRV

/-!
# The balance identity for Tao's Syracuse probability measure

We use Trevor Morris's formalization of Lemma 1.12 in Tao (2019).
The geometric normalization vanishes when consecutive terms are subtracted.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open scoped ENNReal
open TaoCollatz

def mu : Law := fun j z ↦ (syracZ j z).toReal

lemma mu_total (j : ℕ) : ∑ z : R3 j, mu j z = 1 := by
  have h := (syracZ j).tsum_coe
  rw [tsum_fintype] at h
  unfold mu
  rw [←ENNReal.toReal_sum (fun z _ ↦ (syracZ j).apply_ne_top z),h,ENNReal.toReal_one]

lemma mu_init : mu 0 0 = 1 := by
  have : Subsingleton (R3 0) := by unfold R3; rw [pow_zero]; infer_instance
  have h := mu_total 0
  rw [sum_eq_single_of_mem 0 (mem_univ _) (fun y _ he ↦ False.elim (he (Subsingleton.elim y 0)))] at h
  exact h

lemma mu_recursive (j : ℕ) : mu (j+1) = renew (mu j) := by
  funext x
  change (syracZ (j+1) x).toReal = _
  have h : (2⁻¹:ℝ≥0∞) ≤ 1 := ENNReal.inv_le_one.mpr (by norm_num)
  have h1 : ∀ a : ℕ, (2⁻¹:ℝ≥0∞)^a ≤ 1 := fun a ↦ pow_le_one₀ (by positivity) h
  rw [syracZ_recursion,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (h1 _) ENNReal.one_ne_top,ENNReal.toReal_one,ENNReal.toReal_pow,
    ENNReal.toReal_inv,ENNReal.toReal_ofNat,renew,folded]
  congr 1
  rw [ENNReal.toReal_sum (fun a _ ↦ ?_)]
  · apply sum_congr rfl
    intro a _
    have he : (((2^a * x.val : ℕ)) : R3 (j+1)) = 2^a*x := by
      rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_zmod_val]
    rw [←he,birth_nat]
    split
    · rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat]
      rfl
    rw [ENNReal.toReal_zero,mul_zero]
  split
  · exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (h1 a))
      ((syracZ j).apply_ne_top _)
  exact ENNReal.zero_ne_top

theorem coherent_mu : Coherent mu :=
  ⟨fun _ _ ↦ ENNReal.toReal_nonneg,mu_total,Recursive.balance ⟨mu_init,mu_recursive⟩⟩

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.coherent_mu
