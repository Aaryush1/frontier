import PrefixDef

/-! # From natural logarithmic thresholds to a real ratio -/

namespace CollatzAlphabet.Novel
open Filter

def Superlogarithmic (u : ℕ → ℕ) : Prop :=
  ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, A*Nat.log 2 N < u N

theorem Superlogarithmic.tendsto {u : ℕ → ℕ} (h : Superlogarithmic u) :
    Tendsto (fun N : ℕ ↦ (u N : ℝ) / Real.logb 2 (N : ℝ)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  obtain ⟨A,hA⟩ := exists_nat_gt c
  filter_upwards [h (2*A),eventually_ge_atTop 2] with N hh hN
  have hn : (1:ℝ) < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hp : 0 < Real.logb 2 (N:ℝ) := Real.logb_pos (by norm_num) hn
  have h1 : 1 ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) (by simpa using hN)
  have hb : Real.logb 2 (N:ℝ) ≤ (Nat.log 2 N:ℝ) + 1 := by
    have hu : (N:ℝ) ≤ (2:ℝ)^(Nat.log 2 N + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
    have hz := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) hu
    rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hz
    push_cast at hz
    exact hz
  have h1' : (1:ℝ) ≤ (Nat.log 2 N:ℝ) := by exact_mod_cast h1
  apply hA.le.trans
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ (A:ℝ)*(2*(Nat.log 2 N:ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1',hb]) (by positivity)
    _ = 2*(A:ℝ)*(Nat.log 2 N:ℝ) := by ring
    _ ≤ (u N:ℝ) := by exact_mod_cast hh.le

end CollatzAlphabet.Novel
