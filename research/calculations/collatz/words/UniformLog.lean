import LogWindow

/-!
# Uniform logarithmic sparsity of low-complexity lengths

The bound per multiplicative window depends only on the input slope.
Choose the window width so its log pays for this bound with room to
spare. Iterate over adjacent windows and absorb the initial finite
exception and the last partial window.
-/

namespace CollatzAlphabet
open Finset
open scoped Classical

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

private lemma late_estimate {y : ℕ → Bool} {C B K M : ℕ} {δ : ℝ}
    (hw : ∀ a b : ℕ, 0 < a → M ≤ a → b ≤ B*a+1 → lowMass y C a b ≤ K)
    (hB : 2 ≤ B) (hδ : 0 < δ) (hk : (K:ℝ) ≤ δ * Real.log B)
    (a b : ℕ) (ha : 0 < a) (hm : M ≤ a) (hab : a ≤ b) :
    lowMass y C a (b+1) ≤ δ * Real.log ((b:ℝ)/a) + K := by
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
  rw [lowMass_split y C hlt.le (by omega : B*a ≤ b+1),he,mul_add]
  linarith only [hrec,hk,hw a (B*a) ha hm (by omega)]
termination_by b-a
decreasing_by omega

variable {y : ℕ → Bool}

/-- A uniform estimate for every location and every interval, with one
fixed additive constant depending only on the sequence and the slopes. -/
theorem Jumps.low_mass_estimate (h : Jumps y) (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : ℝ, ∀ a b : ℕ, 0 < a → a ≤ b →
      lowMass y C a (b+1) ≤ δ * Real.log ((b:ℝ)/a) + W := by
  obtain ⟨K,_,hw⟩ := h.bounded_windows C
  obtain ⟨B,hB,hk⟩ := choose_dilation K hδ
  obtain ⟨M,hM⟩ := hw B
  refine ⟨(K:ℝ)+M,?_⟩
  intro a b ha hab
  by_cases hm : M ≤ a
  · have hh := late_estimate hM hB hδ hk a b ha hm hab
    linarith only [hh,show (0:ℝ) ≤ M by positivity]
  by_cases hb : b < M
  · have hh : lowMass y C a (b+1) ≤ M := (lowMass_le y C ha _).trans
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
  rw [lowMass_split y C hma (by omega : M ≤ b+1)]
  linarith only [hh,lowMass_le y C ha M,mul_le_mul_of_nonneg_left he hδ.le]

/-- The exceptional lengths have upper logarithmic Banach density zero.
Both endpoints are included and the dilation threshold is uniform over
all positive starting lengths. -/
theorem Jumps.log_banach (h : Jumps y) (C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ a b : ℕ, 0 < a → A*a ≤ b →
      (∑ n ∈ Icc a b with factors y n ≤ C*n, (n:ℝ)⁻¹) ≤ ε * Real.log ((b:ℝ)/a) := by
  have hδ : 0 < ε/2 := half_pos hε
  obtain ⟨W,hW⟩ := h.low_mass_estimate C hδ
  obtain ⟨A,hA,hk⟩ := choose_dilation W hδ
  refine ⟨A,hA,?_⟩
  intro a b ha hb
  have h₁ : a ≤ b := (Nat.le_mul_of_pos_left a (by omega : 0 < A)).trans hb
  have h₂ : Real.log A ≤ Real.log ((b:ℝ)/a) :=
    Real.log_le_log (by positivity) ((le_div_iff₀ (by positivity : (0:ℝ) < a)).mpr
      (by exact_mod_cast hb))
  rw [show Icc a b = Ico a (b+1) by ext n;simp]
  change lowMass y C a (b+1) ≤ _
  linarith only [hW a b ha h₁,hk,mul_le_mul_of_nonneg_left h₂ hδ.le]

end CollatzAlphabet
