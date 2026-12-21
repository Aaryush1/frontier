import Mathlib

/-!
# Multiplicative separation implies zero upper logarithmic Banach density

The proof abstracts the same uniform-window estimate as for low factor
complexity. Every sufficiently late window [a,Ba] of arbitrarily large
fixed dilation B has all marked times below K times its first mark, where
K does not depend on B. Each window contributes bounded harmonic mass.
-/

namespace CollatzAlphabet.Digits
open Finset
open scoped Classical
noncomputable section

def Dilute (P : ℕ → Prop) : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ B : ℕ, ∃ M : ℕ, ∀ i ≥ M, ∀ j, i ≤ j → j ≤ B*i →
    P i → P j → j < K*i

def mass (P : ℕ → Prop) (a b : ℕ) : ℝ :=
  ∑ n ∈ Ico a b with P n, (n:ℝ)⁻¹

variable {P : ℕ → Prop} {a b c : ℕ}

lemma mass_split (P : ℕ → Prop) (hab : a ≤ b) (hbc : b ≤ c) :
    mass P a c = mass P a b + mass P b c := by
  simp only [mass,sum_filter]
  exact (sum_Ico_consecutive _ hab hbc).symm

lemma mass_le (P : ℕ → Prop) (ha : 0 < a) (b : ℕ) :
    mass P a b ≤ b := by
  let F := (Ico a b).filter fun n => P n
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

theorem Dilute.bounded_windows (h : Dilute P) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ B : ℕ, ∃ M : ℕ, ∀ a b : ℕ, 0 < a → M ≤ a →
      b ≤ B*a+1 → mass P a b ≤ K := by
  obtain ⟨K,hK,hj⟩ := h
  refine ⟨K,hK,?_⟩
  intro B
  obtain ⟨M,hM⟩ := hj B
  refine ⟨M,?_⟩
  intro a b ha hm hb
  let F := (Ico a b).filter fun n => P n
  change (∑ n ∈ F, (n:ℝ)⁻¹) ≤ K
  by_cases hF : F.Nonempty
  · let m := F.min' hF
    obtain ⟨hi,hlo⟩ := mem_filter.mp (F.min'_mem hF)
    have ham : a ≤ m := (mem_Ico.mp hi).1
    have hp : 0 < m := ha.trans_le ham
    have sub : F ⊆ range (K*m) := by
      intro n hn
      obtain ⟨hh,hf⟩ := mem_filter.mp hn
      have hu : n ≤ B*a := by have := (mem_Ico.mp hh).2;omega
      exact mem_range.mpr (hM m (hm.trans ham) n (F.min'_le n hn)
        (hu.trans (Nat.mul_le_mul_left B ham)) hlo hf)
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

private lemma choose_dilation (W : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℕ, 2 ≤ B ∧ W ≤ δ * Real.log B := by
  obtain ⟨B,hB⟩ := exists_nat_gt (max 1 (Real.exp (W/δ)))
  have h₁ : (1:ℝ) < B := (le_max_left _ _).trans_lt hB
  have h₂ := (le_max_right _ _).trans hB.le
  have h₃ := Real.log_le_log (Real.exp_pos _) h₂
  rw [Real.log_exp] at h₃
  exact ⟨B,show 1 < B by exact_mod_cast h₁,(div_le_iff₀' hδ).mp h₃⟩

private lemma log_nonneg_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ Real.log ((b:ℝ)/a) :=
  Real.log_nonneg ((one_le_div (by positivity : (0:ℝ) < a)).mpr (by exact_mod_cast hab))

private lemma late_estimate {P : ℕ → Prop} {B K M : ℕ} {δ : ℝ}
    (hw : ∀ a b : ℕ, 0 < a → M ≤ a → b ≤ B*a+1 → mass P a b ≤ K)
    (hB : 2 ≤ B) (hδ : 0 < δ) (hk : (K:ℝ) ≤ δ * Real.log B)
    (a b : ℕ) (ha : 0 < a) (hm : M ≤ a) (hab : a ≤ b) :
    mass P a (b+1) ≤ δ * Real.log ((b:ℝ)/a) + K := by
  by_cases h : b ≤ B*a
  · exact (hw a _ ha hm (by omega)).trans
      (le_add_of_nonneg_left (mul_nonneg hδ.le (log_nonneg_of_le ha hab)))
  have hlt : a < B*a := by
    simpa using Nat.mul_lt_mul_of_pos_right (by omega : 1 < B) ha
  have hba : B*a ≤ b := by omega
  have hrec := late_estimate hw hB hδ hk (B*a) b (ha.trans hlt) (hm.trans hlt.le) hba
  have he : Real.log ((b:ℝ)/a) = Real.log ((b:ℝ)/↑(B*a)) + Real.log B := by
    have hb : 0 < b := ha.trans_le hab
    rw [Nat.cast_mul,Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
    ring
  rw [mass_split P hlt.le (by omega : B*a ≤ b+1),he,mul_add]
  linarith only [hrec,hk,hw a (B*a) ha hm (by omega)]
termination_by b-a
decreasing_by omega

variable {P : ℕ → Prop}

/-- A uniform estimate for every location and every interval, with one
fixed additive constant depending only on the predicate and the requested error. -/
theorem Dilute.low_mass_estimate (h : Dilute P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : ℝ, ∀ a b : ℕ, 0 < a → a ≤ b →
      mass P a (b+1) ≤ δ * Real.log ((b:ℝ)/a) + W := by
  obtain ⟨K,_,hw⟩ := h.bounded_windows
  obtain ⟨B,hB,hk⟩ := choose_dilation K hδ
  obtain ⟨M,hM⟩ := hw B
  refine ⟨(K:ℝ)+M,?_⟩
  intro a b ha hab
  by_cases hm : M ≤ a
  · have hh := late_estimate hM hB hδ hk a b ha hm hab
    linarith only [hh,show (0:ℝ) ≤ M by positivity]
  by_cases hb : b < M
  · have hh : mass P a (b+1) ≤ M := (mass_le P ha _).trans
      (by exact_mod_cast (show b+1 ≤ M from hb))
    linarith only [hh,mul_nonneg hδ.le (log_nonneg_of_le ha hab),show (0:ℝ) ≤ K by positivity]
  have hma : a ≤ M := by omega
  have hmb : M ≤ b := by omega
  have hmp : 0 < M := ha.trans_le hma
  have hp : 0 < b := ha.trans_le hab
  have hh := late_estimate hM hB hδ hk M b hmp le_rfl hmb
  have he : Real.log ((b:ℝ)/M) ≤ Real.log ((b:ℝ)/a) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (by exact_mod_cast hma))
  rw [mass_split P hma (by omega : M ≤ b+1)]
  linarith only [hh,mass_le P ha M,mul_le_mul_of_nonneg_left he hδ.le]

/-- The marked positions have upper logarithmic Banach density zero.
Both endpoints are included and the dilation threshold is uniform over
all positive starting positions. -/
theorem Dilute.log_banach (h : Dilute P) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ a b : ℕ, 0 < a → A*a ≤ b →
      (∑ n ∈ Icc a b with P n, (n:ℝ)⁻¹) ≤ ε * Real.log ((b:ℝ)/a) := by
  have hδ : 0 < ε/2 := half_pos hε
  obtain ⟨W,hW⟩ := h.low_mass_estimate hδ
  obtain ⟨A,hA,hk⟩ := choose_dilation W hδ
  refine ⟨A,hA,?_⟩
  intro a b ha hb
  have h₁ : a ≤ b := (Nat.le_mul_of_pos_left a (by omega : 0 < A)).trans hb
  have h₂ : Real.log A ≤ Real.log ((b:ℝ)/a) :=
    Real.log_le_log (by positivity) ((le_div_iff₀ (by positivity : (0:ℝ) < a)).mpr
      (by exact_mod_cast hb))
  rw [show Icc a b = Ico a (b+1) by ext n;simp]
  change mass P a (b+1) ≤ _
  linarith only [hW a b ha h₁,hk,mul_le_mul_of_nonneg_left h₂ hδ.le]

end
end CollatzAlphabet.Digits
