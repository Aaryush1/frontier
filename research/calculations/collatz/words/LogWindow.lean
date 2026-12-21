import JumpDef
import BinaryFactors

/-!
# Clusters of low-complexity lengths

After the first low-complexity length m in a late multiplicative
window, all low-complexity lengths of that window lie below K·m.
The resulting harmonic mass bound K is independent of window width.
Only the threshold for the window's starting point depends on its width.
-/

namespace CollatzAlphabet
open Finset
open scoped Classical
noncomputable section

def lowMass (y : ℕ → Bool) (C a b : ℕ) : ℝ :=
  ∑ n ∈ Ico a b with factors y n ≤ C*n, (n:ℝ)⁻¹

variable {y : ℕ → Bool} {C a b c : ℕ}

lemma lowMass_split (y : ℕ → Bool) (C : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    lowMass y C a c = lowMass y C a b + lowMass y C b c := by
  simp only [lowMass,sum_filter]
  exact (sum_Ico_consecutive _ hab hbc).symm

lemma lowMass_le (y : ℕ → Bool) (C : ℕ) (ha : 0 < a) (b : ℕ) :
    lowMass y C a b ≤ b := by
  let F := (Ico a b).filter fun n => factors y n ≤ C*n
  have hc : #F ≤ b := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [Nat.card_Ico]
    omega
  calc
    _ ≤ ∑ _ ∈ F, (1:ℝ) := by
      apply sum_le_sum
      intro n hn
      have h := (mem_Ico.mp (mem_filter.mp hn).1).1
      exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n from ha.trans_le h))
    _ = (#F : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hc

lemma gap_after_low {K B : ℕ} (hc : (C*B+1)*a ≤ factors y (K*a))
    (ha : 0 < a) (hb : b ≤ B*a) (hl : factors y b ≤ C*b) :
    b < K*a := by
  by_contra! h
  have hh := hc.trans ((Rauzy.factors_mono y h).trans (hl.trans (Nat.mul_le_mul_left C hb)))
  rw [add_mul,one_mul,mul_assoc] at hh
  omega

theorem Jumps.bounded_windows (h : Jumps y) (C : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ B : ℕ, ∃ M : ℕ, ∀ a b : ℕ, 0 < a → M ≤ a →
      b ≤ B*a+1 → lowMass y C a b ≤ K := by
  obtain ⟨K,hK,hj⟩ := h C
  refine ⟨K,hK,?_⟩
  intro B
  obtain ⟨M,hM⟩ := hj (C*B+1)
  refine ⟨M,?_⟩
  intro a b ha hm hb
  let F := (Ico a b).filter fun n => factors y n ≤ C*n
  change (∑ n ∈ F, (n:ℝ)⁻¹) ≤ K
  by_cases hF : F.Nonempty
  · let m := F.min' hF
    obtain ⟨hi,hlo⟩ := mem_filter.mp (F.min'_mem hF)
    have ham : a ≤ m := (mem_Ico.mp hi).1
    have hp : 0 < m := ha.trans_le ham
    have hc := hM m (hm.trans ham) hlo
    have sub : F ⊆ range (K*m) := by
      intro n hn
      obtain ⟨hh,hf⟩ := mem_filter.mp hn
      have hu : n ≤ B*a := by have := (mem_Ico.mp hh).2;omega
      exact mem_range.mpr (gap_after_low hc hp (hu.trans (Nat.mul_le_mul_left B ham)) hf)
    have hf := card_le_card sub
    rw [card_range] at hf
    calc
      _ ≤ ∑ _ ∈ F, (m:ℝ)⁻¹ := by
        apply sum_le_sum
        intro n hn
        rw [← one_div,← one_div]
        exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < m)
          (by exact_mod_cast (F.min'_le n hn : m ≤ n))
      _ = (#F:ℝ) / m := by simp [div_eq_mul_inv]
      _ ≤ _ := (div_le_iff₀ (by positivity : (0:ℝ) < m)).mpr (by exact_mod_cast hf)
  rw [not_nonempty_iff_eq_empty.mp hF,sum_empty]
  positivity

end
end CollatzAlphabet
