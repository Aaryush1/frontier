import TwinHold
/-!
# Deterministic bounds before the gaps become small

The size 3^m + |k| changes by factors between 1/4 and 4 on
either branch. For the first half of the bit length this excludes
absorption and controls the length of every later zero-height pause.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

def extent (s : S) : ℕ := 3^s.1 + s.2.natAbs

lemma left_extent (s : S) :
    extent s ≤ 4*extent (left s) ∧ extent (left s) ≤ 4*extent s := by
  obtain ⟨m,k⟩ := s
  have hp : 0 < (3:ℕ)^m := by positivity
  by_cases hk : k%2 = 0
  · simp only [extent,left,hk,if_true]
    omega
  simp only [extent,left,hk,if_false,pow_succ]
  omega

lemma right_extent (s : S) :
    extent s ≤ 4*extent (right s) ∧ extent (right s) ≤ 4*extent s := by
  obtain ⟨m,k⟩ := s
  by_cases hk : k%2 = 0
  · have hp : 0 < (3:ℕ)^m := by positivity
    have hc : (3:ℤ)^m = ((3^m:ℕ):ℤ) := by norm_cast
    simp only [extent,right,hk,if_true,hc]
    omega
  cases m with
  | zero =>
    simp only [extent,right,hk,if_false,if_true,pow_zero,pow_one]
    omega
  | succ m =>
    have hp : 0 < (3:ℕ)^m := by positivity
    have hc : (3:ℤ)^m = ((3^m:ℕ):ℤ) := by norm_cast
    have ho := power_odd m
    rw [hc] at ho
    simp only [extent,right,hk,if_false,Nat.succ_ne_zero,Nat.succ_sub_one,hc,pow_succ]
    omega

lemma test_extent {F G : S → ℝ} (t : ℕ) (s : S)
    (h : ∀ z, extent s ≤ 4^t*extent z → extent z ≤ 4^t*extent s → F z ≤ G z) :
    run t F s ≤ run t G s := by
  induction t generalizing s with
  | zero => exact h s (by simp) (by simp)
  | succ t ih =>
    have step (c : S) (hc : extent s ≤ 4*extent c ∧ extent c ≤ 4*extent s) :
        run t F c ≤ run t G c := by
      apply ih
      intro z h1 h2
      apply h
      · rw [pow_succ',mul_assoc]
        exact hc.1.trans (Nat.mul_le_mul_left _ h1)
      rw [pow_succ,mul_assoc]
      exact h2.trans (Nat.mul_le_mul_left _ hc.2)
    rw [run_succ,run_succ]
    exact div_le_div_of_nonneg_right (add_le_add (step _ (left_extent s))
      (step _ (right_extent s))) (by norm_num)

def sound (J : ℕ) (s : S) : Prop := 1 < extent s ∧ extent s ≤ 2^(2*J+2)

lemma early_test {F G : S → ℝ} {t J H : ℕ} (ht : 2*t ≤ J)
    (h1 : 2^J ≤ H) (h2 : H ≤ 2^(J+1))
    (h : ∀ z, sound J z → F z ≤ G z) : run t F (0,H) ≤ run t G (0,H) := by
  apply test_extent
  intro z ha hb
  have hu : 4^t ≤ 2^J := by
    rw [show (4:ℕ)=2^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ht
  have he : extent (0,H) = 1 + H := by simp [extent]
  apply h
  constructor
  · by_contra! hz
    have hh := Nat.mul_le_mul_left (4^t) hz
    rw [mul_one] at hh
    omega
  rw [show 2*J+2=J+(J+2) by omega,pow_add]
  apply hb.trans
  apply Nat.mul_le_mul hu
  rw [pow_succ 2 (J+1)]
  have : 0 < (2:ℕ)^(J+1) := by positivity
  omega

lemma extract_pause {J : ℕ} {k : ℤ} (hs : sound J (0,k)) :
    ∃ r ≤ 2*J+2, ∃ u : ℤ, Odd u ∧ k = 2^r*u := by
  simp only [sound,extent,pow_zero] at hs
  obtain ⟨r,v,hv,he⟩ := Nat.exists_eq_two_pow_mul_odd (show k.natAbs ≠ 0 by omega)
  have hp : 1 ≤ v := by obtain ⟨j,hj⟩ := hv;omega
  have hh : 2^r ≤ 2^(2*J+2) := by
    have := le_mul_of_one_le_right (Nat.zero_le (2^r)) hp
    omega
  refine ⟨r,(Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hh,?_⟩
  have ho : Odd (v:ℤ) := by exact_mod_cast hv
  have hx : (k.natAbs:ℤ) = 2^r*v := by exact_mod_cast he
  rcases le_total 0 k with hk | hk
  · exact ⟨v,ho,by omega⟩
  exact ⟨-(v:ℤ),ho.neg,by rw [mul_neg];omega⟩

end
end CollatzVisits.Twins
