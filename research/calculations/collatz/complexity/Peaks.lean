import Climb
import MergeBarrier
/-!
# Superpolynomial savings in the growth envelope

The parity estimate applies to every starting point within the stated
bit budget, even if its trajectory later becomes periodic. A bound valid
at every cut of the prefix is stronger than one only for the endpoint.
A primitive cycle may always be rotated to a point within the bit budget.
-/

namespace CollatzPieces
open CollatzVisits
variable {x t : ℕ}

/-- The initial height and any fixed polynomial fit inside the loss
from the parity changes. -/
lemma valley_loss {A D v : ℕ} (ht : 1 < t)
    (hx : x ≤ 2^(D*(Nat.log 2 t+1)))
    (hv : 4*(A+D+1)*Nat.log 2 t < v) :
    ratio * (t:ℚ)^A * (x+1:ℚ) ≤ ratio^v := by
  let m := Nat.log 2 t
  have hm : 1 ≤ m := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  have h1 : (t:ℚ) ≤ 2^(m+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) t).le
  have h2 : (x:ℚ)+1 ≤ 2^(D*(m+1)+1) := by
    have hp : 1 ≤ 2^(D*(m+1)) := Nat.one_le_two_pow
    have hx' : x ≤ 2^(D*(m+1)) := hx
    have hx2 : x+1 ≤ 2^(D*(m+1)+1) := by rw [pow_succ]; omega
    exact_mod_cast hx2
  have he : 1+2*((m+1)*A+(D*(m+1)+1)) ≤ v := by
    change 4*(A+D+1)*m < v at hv
    have hu : m+1 ≤ 2*m := by omega
    nlinarith [Nat.mul_le_mul_left A hu,Nat.mul_le_mul_left D hu]
  have h3 : 0 ≤ ratio := ratio_pos.le
  calc
    _ ≤ ratio * (2^(m+1))^A * 2^(D*(m+1)+1) := by gcongr
    _ = ratio * 2^((m+1)*A+(D*(m+1)+1)) := by rw [← pow_mul,mul_assoc,← pow_add]
    _ ≤ ratio * (ratio^2)^((m+1)*A+(D*(m+1)+1)) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by decide : (0:ℚ) ≤ 2) (by norm_num [ratio]) _) h3
    _ = ratio^(1+2*((m+1)*A+(D*(m+1)+1))) := by rw [← pow_mul,pow_add ratio 1,pow_one]
    _ ≤ _ := pow_le_pow_right₀ ratio_ge he

theorem ValuationBound.peak (h : ValuationBound) (A D : ℕ) :
    ∃ H : ℕ, ∀ {x t : ℕ}, H < t → 0 < x → x ≤ 2^(D*(Nat.log 2 t+1)) →
      ∀ j ≤ t, (t:ℚ)^A * ((T^[j] x:ℚ)+1) ≤ ratio^(odds t x) := by
  obtain ⟨H,hH⟩ := h.frequent (4*(A+D+1)) D
  refine ⟨max 1 H,?_⟩
  intro x t ht hx hx' j hj
  have hv := hH (lt_of_le_of_lt (le_max_right _ _) ht) hx hx'
  have he := valley_loss (lt_of_le_of_lt (le_max_left _ _) ht) hx' hv
  have hp := (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ (T^[j] x:ℚ)+1)).trans (climb_at_cut hx hj)
  apply le_of_mul_le_mul_left _ (show 0 < ratio * ((x:ℚ)+1) from
    mul_pos ratio_pos (by positivity))
  rw [pow_succ] at hp
  convert hp using 1 <;> ring

/-- An integer height inequality for every point on every sufficiently
long primitive cycle. -/
theorem ValuationBound.cycle_peak (h : ValuationBound) (A : ℕ) :
    ∃ H : ℕ, ∀ {x t : ℕ}, H < t → Primitive x t →
      ∀ j : ℕ, t^A * (T^[j] x+1) * 2^(Nat.log 3 (2^t)) ≤ 3^(Nat.log 3 (2^t)) := by
  obtain ⟨H,hH⟩ := h.peak A 5801
  refine ⟨H,?_⟩
  intro x t ht hprim j
  obtain ⟨a,ha,hr⟩ := hprim.minimum
  let y := T^[a] x
  have h3 : 3^(odds t y) ≤ 2^t := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < y from hr.pos)
    have e := lower t y
    rw [show T^[t] y = y from hr.back] at e
    exact e
  have ho : odds t y ≤ Nat.log 3 (2^t) := Nat.le_log_of_pow_le (by decide) h3
  have rot : T^[(j+(t-a))%t] y = T^[j] x := by
    have hper : Function.IsPeriodicPt T t y := hr.back
    rw [hper.iterate_mod_apply,Function.iterate_add_apply]
    unfold y
    rw [← Function.iterate_add_apply T (t-a) a,Nat.sub_add_cancel ha.le,hprim.back]
  have hi := hH ht hr.pos hr.bits _ (Nat.mod_lt (j+(t-a)) hprim.length).le
  rw [show T^[(j+(t-a))%t] (T^[a] x) = T^[j] x from rot] at hi
  have he := hi.trans (pow_le_pow_right₀ ratio_ge ho)
  rw [ratio,div_pow,le_div_iff₀ (by positivity)] at he
  exact_mod_cast he

end CollatzPieces
