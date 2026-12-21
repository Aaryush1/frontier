import TwinHold
/-!
# A contracting fractional moment

Dividing the intercept k by 3^m gives a displacement on the scale of
the state with the smaller odd count. Take the square root of its
absolute value. The two multiplicative factors then average below one.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

def offset (s : S) : ℝ := (s.2.natAbs:ℝ) / 3^s.1

def weight (s : S) : ℝ := √(offset s)

lemma offset_nonneg (s : S) : 0 ≤ offset s := by unfold offset; positivity

lemma weight_nonneg (s : S) : 0 ≤ weight s := sqrt_nonneg _

lemma weight_sq (s : S) : weight s ^ 2 = offset s := sq_sqrt (offset_nonneg s)

private lemma even_step (m : ℕ) {k : ℤ} (hk : k % 2 = 0) :
    2*offset (left (m,k)) ≤ offset (m,k) ∧
    2*offset (right (m,k)) ≤ 3*offset (m,k) + 1 := by
  have h := power_odd m
  have hlo : 1 ≤ (3:ℤ)^m := one_le_pow₀ (by decide)
  have h1 : 2 * (k/2).natAbs ≤ k.natAbs := by omega
  have h2 : 2 * ((3*k+1-3^m)/2).natAbs ≤ 3 * k.natAbs + 3^m := by
    have hh : ((3:ℕ)^m : ℤ) = 3^m := by push_cast; rfl
    omega
  simp only [left,right,hk,if_true,offset]
  constructor
  · field_simp
    exact_mod_cast h1
  · field_simp
    exact_mod_cast h2

private lemma active_step (m : ℕ) {k : ℤ} (hk : k % 2 ≠ 0) :
    2*offset (left (m,k)) ≤ offset (m,k) + 1 ∧
    2*offset (right (m,k)) ≤ 3*offset (m,k) + 1 := by
  have h1 : 2 * ((3*k+1)/2).natAbs ≤ 3*k.natAbs + 1 := by omega
  have h2 : 2 * ((1-3*k)/2).natAbs ≤ 3*k.natAbs + 1 := by omega
  simp only [left,right,hk,if_false,offset]
  constructor
  · rw [pow_succ]
    field_simp
    have hh : (2:ℝ) * ((3*k+1)/2).natAbs ≤ 3*k.natAbs + 1 := by exact_mod_cast h1
    linarith [one_le_pow₀ (n := m) (by norm_num : (1:ℝ) ≤ 3)]
  cases m with
  | zero =>
    simp only [if_true,pow_zero,pow_one,div_one]
    have hh : (2:ℝ) * ((1-3*k)/2).natAbs ≤ 3*k.natAbs + 1 := by exact_mod_cast h2
    linarith [Nat.cast_nonneg (α := ℝ) k.natAbs]
  | succ m =>
    have ho := power_odd m
    have h3 : 2 * ((k-3^m)/2).natAbs ≤ k.natAbs + 3^m := by
      have : ((3:ℕ)^m : ℤ) = 3^m := by push_cast; rfl
      have : 1 ≤ (3:ℤ)^m := one_le_pow₀ (by decide)
      omega
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,pow_succ]
    field_simp
    have hh : (2:ℝ) * ((k-3^m)/2).natAbs ≤ k.natAbs + (3:ℝ)^m := by exact_mod_cast h3
    linarith

lemma offset_children (s : S) :
    2 * offset (left s) ≤ offset s + 1 ∧ 2 * offset (right s) ≤ 3 * offset s + 1 := by
  obtain ⟨m,k⟩ := s
  by_cases hk : k % 2 = 0
  · exact ⟨(even_step m hk).1.trans (le_add_of_nonneg_right zero_le_one), (even_step m hk).2⟩
  exact active_step m hk

lemma weight_children (s : S) :
    weight (left s) ≤ (71/100)*weight s + 1 ∧
    weight (right s) ≤ (123/100)*weight s + 1 := by
  obtain ⟨a,b⟩ := offset_children s
  rw [← weight_sq, ← weight_sq] at a b
  have hs := weight_nonneg s
  constructor
  · nlinarith [sq_nonneg (weight s)]
  · nlinarith [sq_nonneg (weight s)]

lemma weight_mean (s : S) : run 1 weight s ≤ (97/100)*weight s + 1 := by
  rw [run_one]
  linarith [(weight_children s).1, (weight_children s).2]

lemma weight_contract {k : ℤ} (hk : k % 2 = 0) :
    run 1 weight (0,k) ≤ (97/100)*weight (0,k) := by
  have a := (even_step 0 hk).1
  have b : 2 * offset (right (0,k)) ≤ 3 * offset (0,k) := by
    have h : 2 * ((3*k)/2).natAbs ≤ 3 * k.natAbs := by omega
    simp only [right,hk,if_true,offset,pow_zero,div_one,add_sub_cancel_right]
    exact_mod_cast h
  rw [← weight_sq, ← weight_sq] at a b
  have hs := weight_nonneg (0,k)
  have ha : weight (left (0,k)) ≤ (71/100)*weight (0,k) := by nlinarith
  have hb : weight (right (0,k)) ≤ (123/100)*weight (0,k) := by nlinarith
  rw [run_one]
  linarith

lemma weight_ge_one {k : ℤ} (hk : k ≠ 0) : 1 ≤ weight (0,k) := by
  have ha : 1 ≤ (k.natAbs:ℝ) := by exact_mod_cast (by omega : 1 ≤ k.natAbs)
  simpa [weight,offset] using sqrt_le_sqrt ha

end
end CollatzVisits.Twins
