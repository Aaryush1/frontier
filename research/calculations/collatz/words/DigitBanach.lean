import Multiplicative
import EscapeDigits

/-!
# Binary and ternary digit sums at all times of exponential growth

During a string of even departures the binary digit sum is unchanged.
Map every marked time forward to its next odd state, at an index at
most four times as large. A bounded cluster of sparse odd states then
covers all binary-sparse times up to a bounded multiplicative factor.
Ternary nonunits disappear after the first odd step.
-/

namespace CollatzAlphabet.Digits
open Filter Finset CollatzVisits CollatzConjecture
open scoped Classical

variable {f : ℕ → ℕ} {x b r : ℕ}

lemma Clustered.dilate {P Q : ℕ → Prop} (h : Clustered Q)
    (hf : ∀ᶠ i in atTop, P i → ∃ j ≥ i, j ≤ 4*i ∧ Q j) : Dilute P := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨M,hM⟩ := eventually_atTop.mp hf
  refine ⟨5,by decide,?_⟩
  intro K
  obtain ⟨L,hL⟩ := hB (4*K)
  refine ⟨M+L+B+1,?_⟩
  intro i hi j hij hj hp hq
  obtain ⟨i',hi',hu,ha⟩ := hM i (by omega) hp
  obtain ⟨j',hj',hv,hb⟩ := hM j (by omega) hq
  by_cases hlt : i' ≤ j'
  · have hh : j' ≤ 4*K*i' := by
      rw [mul_assoc]
      exact hv.trans (Nat.mul_le_mul_left _ (hj.trans (Nat.mul_le_mul_left _ hi')))
    have := hL i' (by omega) j' hlt hh ha hb
    omega
  omega

lemma IsClock.even (hf : IsClock f) {z : ℕ} (he : Even z) : 2*f z = z := by
  rcases hf with rfl|rfl
  · exact peel_even he
  rw [collatzStep,if_pos he]
  rw [Nat.even_iff] at he
  omega

lemma IsClock.next_odd (hf : IsClock f) {z k : ℕ} (hz : 0 < z) (hu : z ≤ 2^k) :
    ∃ j ≤ k, ¬Even (f^[j] z) ∧ weight 2 (f^[j] z) = weight 2 z := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero] at hu
    exact ⟨0,le_rfl,by simp [show z=1 by omega],rfl⟩
  | succ k ih =>
    by_cases he : Even z
    · have h := hf.even he
      rw [pow_succ'] at hu
      obtain ⟨j,hj,ho,hw⟩ := ih (z:=f z) (by omega) (by omega)
      refine ⟨j+1,by omega,?_⟩
      rw [Function.iterate_succ_apply]
      exact ⟨ho,hw.trans ((binary_double _).symm.trans (by rw [h]))⟩
    exact ⟨0,Nat.zero_le _,he,rfl⟩

lemma Fast.ternary_unit (h : Fast f x) (hf : IsClock f) :
    ∀ᶠ n in atTop, (f^[n] x)%3 ≠ 0 := by
  have hback : Backward f := by
    rcases hf with rfl|rfl
    · exact backward_shortcut
    exact backward_ordinary
  obtain ⟨J,_,hj⟩ := h
  filter_upwards [hj,eventually_gt_atTop x] with n hn hnx
  intro hv
  have he := (hback.chain (Nat.dvd_of_mod_eq_zero hv)).1
  have hp : 0 < f^[n] x := lt_of_lt_of_le (by positivity) hn
  exact (hnx.trans (Nat.lt_two_pow_self (n:=n))).not_ge
    ((Nat.le_mul_of_pos_right _ hp).trans_eq he.symm)

theorem Fast.all_dilute (h : Fast f x) (hf : IsClock f) (hb : b = 2 ∨ b = 3) (r : ℕ) :
    Dilute (fun n => weight b (f^[n] x) ≤ r+1) := by
  apply (h.clusters hf hb r).dilate
  rcases hb with rfl|rfl
  · obtain ⟨J,_,hj⟩ := h
    filter_upwards [hj,eventually_ge_atTop x] with n hn hx
    intro hw
    have hp : 0 < f^[n] x := lt_of_lt_of_le (by positivity) hn
    obtain ⟨j,hj',ho,he⟩ := hf.next_odd hp (hf.cap hx)
    refine ⟨j+n,by omega,by omega,?_⟩
    rw [Function.iterate_add_apply]
    exact ⟨fun h => ho (Nat.even_iff.mpr h),he.le.trans hw⟩
  filter_upwards [h.ternary_unit hf] with n hn
  exact fun hw => ⟨n,le_rfl,by omega,hn,hw⟩

theorem Fast.digit_banach (h : Fast f x) (hf : IsClock f) (hb : b = 2 ∨ b = 3)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ a c : ℕ, 0 < a → A*a ≤ c →
      (∑ n ∈ Icc a c with weight b (f^[n] x) ≤ r+1, (n:ℝ)⁻¹) ≤
        ε * Real.log ((c:ℝ)/a) := by
  obtain ⟨A,hA,ha⟩ := (h.all_dilute hf hb r).log_banach hε
  refine ⟨A,hA,?_⟩
  intro a c hp hc
  rw [← filter_congr_decidable (Icc a c) (fun n => weight b (f^[n] x) ≤ r+1)
    (Classical.decPred _)]
  exact ha a c hp hc

theorem Fast.ternary_scarce (h : Fast f x) (hf : IsClock f) (r A : ℕ) :
    ∀ᶠ N in atTop, A * #(ternary f r x N) ≤ Nat.log 2 N := by
  have hs : Clustered (fun n => weight 3 (f^[n] x) ≤ r+1) := by
    obtain ⟨B,hB⟩ := h.clusters hf (.inr rfl : (3:ℕ) = 2 ∨ 3 = 3) r
    obtain ⟨L,hL⟩ := eventually_atTop.mp (h.ternary_unit hf)
    refine ⟨B,?_⟩
    intro K
    obtain ⟨M,hM⟩ := hB K
    exact ⟨L+M,fun i hi j hij hj hp hq => hM i (by omega) j hij hj
      ⟨hL i (by omega),hp⟩ ⟨hL j (by omega),hq⟩⟩
  filter_upwards [hs.scarce A] with N hN
  rw [ternary,← filter_congr_decidable (range N) (fun n => weight 3 (f^[n] x) ≤ r+1)
    (Classical.decPred _)]
  exact hN

end CollatzAlphabet.Digits
