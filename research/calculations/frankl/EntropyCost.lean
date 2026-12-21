import WeightedSplit
/-! Counting cost for splitting a finite family into two parts. -/
open Real
noncomputable section
namespace FranklBlocks

def cost (n : ℕ) : ℝ := n * log n / (2 * log 2)

theorem cost_nn (n : ℕ) : 0 ≤ cost n := by
  by_cases he : n = 0
  · simp [he,cost]
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg h))
    (mul_nonneg zero_le_two (log_nonneg (by norm_num)))

private lemma halfEntropy {p : ℝ} (hp : 0 ≤ p) (h : p ≤ 2⁻¹) :
    2*p * log 2 ≤ binEntropy p := by
  have hs := strictConcave_binEntropy.concaveOn.2
    (show (0:ℝ) ∈ Set.Icc 0 1 by simp) (show (2:ℝ)⁻¹ ∈ Set.Icc 0 1 by norm_num)
    (show 0 ≤ 1-2*p by linarith) (show 0 ≤ 2*p by positivity) (by ring)
  simp only [smul_eq_mul, binEntropy_zero, binEntropy_two_inv, mul_zero, zero_add] at hs
  rwa [show 2*p*2⁻¹ = p by ring] at hs

theorem merge {a b : ℕ} (hab : a ≤ b) : cost a + cost b + a ≤ cost (a+b) := by
  by_cases ha : a = 0
  · simp [ha,cost]
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hb' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have ht : 0 < (a:ℝ)+b := by positivity
  have hp : (a:ℝ)/(a+b) ≤ 2⁻¹ := (div_le_iff₀ ht).mpr (by linarith)
  have h := mul_le_mul_of_nonneg_left
    (halfEntropy (div_nonneg ha'.le ht.le) hp) ht.le
  rw [FranklEntropy.Labelled.splitEntropy ha'.le (Nat.cast_nonneg b)] at h
  have hs : ((a:ℝ)+b) * (2*(a/(a+b))*log 2) = 2*a*log 2 := by field_simp
  rw [hs] at h
  unfold cost
  rw [Nat.cast_add]
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  field_simp
  linarith

theorem cost_le {a k : ℕ} (h : a ≤ 2^k) : 2 * cost a ≤ (k:ℝ) * a := by
  by_cases ha : a=0
  · simp [ha,cost]
  have ha' : 0 < (a:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hu := log_le_log ha' (show (a:ℝ) ≤ 2^k by exact_mod_cast h)
  rw [log_pow] at hu
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  unfold cost
  field_simp
  simpa only [mul_comm] using hu

end FranklBlocks
#print axioms FranklBlocks.merge
