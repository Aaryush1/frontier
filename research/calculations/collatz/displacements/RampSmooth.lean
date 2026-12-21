import RampHeat
/-!
# A uniform lower bound after smoothing

Each future entry is at least the current minimum. Thus any gap
between the current mean and a future entry is paid for at every
preceding time by the decrease of energy. A fourth power of the
period suffices for the estimate here.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

def rough (D : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range D, (f j-f (j+1))^2

variable {D r t : ℕ} {f : ℕ → ℝ}

lemma rough_nonneg (D : ℕ) (f : ℕ → ℝ) : 0 ≤ rough D f :=
  sum_nonneg (fun _ _ => sq_nonneg _)

lemma variation (f : ℕ → ℝ) {i : ℕ} (hi : i ≤ D) :
    |f 0 - f i| ≤ i * √(rough D f) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : (f i - f (i+1))^2 ≤ rough D f :=
      single_le_sum (f:=fun j => (f j - f (j+1))^2)
        (fun _ _ => sq_nonneg _) (mem_range.mpr hi)
    have h2 := sqrt_le_sqrt h1
    rw [sqrt_sq_eq_abs] at h2
    push_cast
    linarith [abs_sub_le (f 0) (f i) (f (i+1)),ih (by omega)]

lemma heat_edge (hc : cyclic D f) (hp : 0 < D)
    (hr : t ≤ r) (j : ℕ) :
    heatSum D f ≤ (D:ℝ) * (heat r f j + 2*D*√(rough D (heat t f))) := by
  induction r,hr using Nat.le_induction generalizing j with
  | base =>
    obtain ⟨k,hk,he⟩ := (hc.heat t).values hp j
    rw [he,← heat_total hc t]
    have hv (i : ℕ) (hi : i < D) :
        |heat t f 0 - heat t f i| ≤ D * √(rough D (heat t f)) :=
      (variation (heat t f) hi.le).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) (sqrt_nonneg _))
    rw [← nsmul_eq_mul,← card_range D,← sum_const,card_range,heatSum]
    apply sum_le_sum
    intro i hi
    linarith [(abs_le.mp (hv i (mem_range.mp hi))).1,(abs_le.mp (hv k hk)).2]
  | succ r _ ih =>
    rw [heat_next]
    linarith [ih j,ih (j+1)]

lemma heat_drop (hc : cyclic D f) (hp : 0 < D)
    (hr : t ≤ r) {j : ℕ} (hj : 0 ≤ heatSum D f - D*heat r f j) :
    (heatSum D f - D*heat r f j)^2 ≤
      16*(D:ℝ)^4*(energy D (heat t f)-energy D (heat (t+1) f)) := by
  have h : heatSum D f - D*heat r f j ≤ 2*(D:ℝ)^2*√(rough D (heat t f)) := by
    linarith [heat_edge hc hp hr j]
  apply (pow_le_pow_left₀ hj h 2).trans
  rw [mul_pow,sq_sqrt (rough_nonneg _ _),rough,heat_energy hc]
  exact le_of_eq (by ring)

lemma heat_paid (hc : cyclic D f) (hp : 0 < D)
    {j : ℕ} (hj : 0 ≤ heatSum D f - D*heat r f j) :
    (r:ℝ) * (heatSum D f - D*heat r f j)^2 ≤ 16*(D:ℝ)^4*energy D f := by
  have h := sum_le_sum (s:=range r)
    (fun i hi => heat_drop hc hp (mem_range.mp hi).le hj)
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,
      sum_range_sub' (fun i => energy D (heat i f)),heat_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (sum_nonneg (fun _ _ => sq_nonneg _))) (by positivity))

theorem heat_lower (hc : cyclic D f) (hp : 0 < D)
    (hf : ∀ j, 0 ≤ f j) (hr : 64*D^4 ≤ r) (j : ℕ) :
    heatSum D f ≤ 2*D*heat r f j := by
  by_contra! h
  have ht : 0 ≤ heatSum D f := sum_nonneg (fun j _ => hf j)
  have hj : 0 ≤ heatSum D f - D*heat r f j := by linarith
  have he := (heat_paid hc hp hj).trans
    (mul_le_mul_of_nonneg_left (energy_bound hf D) (by positivity))
  have h1 : 64*(D:ℝ)^4 ≤ r := by exact_mod_cast hr
  have h2 := (mul_le_mul_of_nonneg_right h1
    (sq_nonneg (heatSum D f - D*heat r f j))).trans he
  have h3 : (2 * (heatSum D f - D*heat r f j))^2 ≤ (heatSum D f)^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 16*(D:ℝ)^4)
    linarith
  linarith [le_of_sq_le_sq h3 ht]

end
end CollatzVisits.Twins
