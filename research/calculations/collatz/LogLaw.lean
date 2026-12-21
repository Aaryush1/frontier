import Summability
/-!
# Multiplicative distortion and finite perturbation of an irrational rotation

Use base 3 for the shortcut map and base 6 for the ordinary map. The
logarithm at a step advances by -log(2), an integer multiple of log(base),
and a nonnegative error of at most one third the reciprocal of the state.
-/
open CollatzConjecture Finset Filter Real
open scoped Topology
namespace CollatzVisits
noncomputable section

/-- Errors occur only at odd inputs. -/
def fee (a : ℕ) : ℝ := if Even a then 0 else log (1 + (a:ℝ)⁻¹/3)

lemma fee_nonneg (a : ℕ) : 0 ≤ fee a := by
  unfold fee
  split
  · exact le_rfl
  apply log_nonneg
  exact le_add_of_nonneg_right (by positivity)

lemma fee_le (a : ℕ) : fee a ≤ (if Even a then 0 else (a:ℝ)⁻¹) / 3 := by
  unfold fee
  split
  · simp
  simpa using log_le_sub_one_of_pos (show 0 < 1 + (a:ℝ)⁻¹ / 3 by positivity)

lemma fee_odd {a : ℕ} (ha : 0 < a) (ho : ¬Even a) :
    log ((3*a+1:ℕ) : ℝ) = log (a:ℝ) + log 3 + fee a := by
  rw [fee,if_neg ho,← log_mul (by positivity) (by norm_num),
      ← log_mul (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp

lemma log_even {a : ℕ} (ha : 0 < a) (he : Even a) :
    log ((a/2:ℕ):ℝ) = log (a:ℝ) - log 2 := by
  rw [Nat.cast_div (even_iff_two_dvd.mp he) (by norm_num : (2:ℝ) ≠ 0)]
  push_cast
  exact log_div (by positivity) (by norm_num)

/-- Hypotheses shared by both maps. For every segment of distinct
states the total logarithmic deviation has an explicit bound. -/
structure Dynamics (f : ℕ → ℕ) (b : ℝ) : Prop where
  pos : ∀ {a}, 0 < a → 0 < f a
  law : ∀ {a}, 0 < a → log (f a:ℝ) = log (a:ℝ) - log 2 +
    (if Even a then 0 else log b) + fee a
  tail : ∀ {A : Finset ℕ} {x}, Set.InjOn (fun i ↦ f^[i] x) ↑A →
    ∀ k : ℕ, (∀ i ∈ A, 2^k ≤ f^[i] x) →
    ∑ i ∈ A, fee (f^[i] x) ≤ (1190/9) * (85/88:ℝ)^k

theorem ordinaryDynamics : Dynamics collatzStep 6 where
  pos := fun {a} ha ↦ ordinary_pos ha 1
  law := by
    intro a ha
    by_cases h : Even a
    · simp only [collatzStep,if_pos h,fee,add_zero,log_even ha h]
    rw [collatzStep,if_neg h,if_neg h,fee_odd ha h,show (6:ℝ) = 2*3 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    ring
  tail := by
    intro A x h k hk
    apply (sum_le_sum (s:=A) (fun i _ ↦ fee_le (collatzStep^[i] x))).trans
    rw [← sum_div]
    apply (div_le_div_of_nonneg_right (ordinary_odd_tail h k hk) (by norm_num : (0:ℝ) ≤ 3)).trans
    exact le_of_eq (by ring)

theorem shortcutDynamics : Dynamics T 3 where
  pos := T_pos
  law := by
    intro a ha
    by_cases h : Even a
    · simp only [T,if_pos h,fee,add_zero,log_even ha h]
    have he : Even (3*a+1) := by rw [Nat.even_iff] at h ⊢; omega
    rw [T,if_neg h,if_neg h,log_even (by omega) he,fee_odd ha h]
    ring
  tail := by
    intro A x h k hk
    have ht := time_tail h (by norm_num) rate_lt_one k hk
    simp only [Real.rpow_neg_one,cap_one] at ht
    have hf (a : ℕ) : fee a ≤ (a:ℝ)⁻¹/3 := by
      apply (fee_le a).trans
      split
      · rw [zero_div]; positivity
      exact le_rfl
    apply (sum_le_sum (s:=A) (fun i _ ↦ hf (T^[i] x))).trans
    rw [← sum_div]
    apply (div_le_div_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 3)).trans
    exact le_of_eq (by ring)

variable {f : ℕ → ℕ} {b : ℝ} {x : ℕ}

lemma Dynamics.positive (d : Dynamics f b) (hx : 0 < x) (i : ℕ) : 0 < f^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact d.pos ih

def oddSteps (f : ℕ → ℕ) (x t : ℕ) := ∑ i ∈ range t, if Even (f^[i] x) then 0 else 1

lemma Dynamics.logarithm (d : Dynamics f b) (hx : 0 < x) (t : ℕ) :
    log (f^[t] x : ℝ) = log (x:ℝ) - t*log 2 + (oddSteps f x t:ℝ)*log b +
      ∑ i ∈ range t, fee (f^[i] x) := by
  induction t with
  | zero => simp [oddSteps]
  | succ t ih =>
    rw [Function.iterate_succ_apply',d.law (d.positive hx _),ih,sum_range_succ,
      show oddSteps f x (t+1) = oddSteps f x t + (if Even (f^[t] x) then 0 else 1)
        from sum_range_succ _ _]
    split <;> push_cast <;> ring

lemma Dynamics.relative_height (d : Dynamics f b) (hb : 0 < b) (hx : 0 < x) (t : ℕ) :
    (f^[t] x:ℝ) * (2:ℝ)^t / b^(oddSteps f x t) =
      (x:ℝ) * exp (∑ i ∈ range t, fee (f^[i] x)) := by
  have he := congrArg exp (d.logarithm hx t)
  rw [exp_log (by exact_mod_cast d.positive hx _),exp_add,exp_add,exp_sub,
    exp_log (by positivity),exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log hb] at he
  rw [he]
  field_simp

theorem Dynamics.finite_distortion (d : Dynamics f b) (hb : 0 < b) (hx : 0 < x)
    (t k : ℕ) (hinj : Set.InjOn (fun i ↦ f^[i] x) ↑(range t))
    (hl : ∀ i ∈ range t, 2^k ≤ f^[i] x) :
    (x:ℝ) ≤ (f^[t] x:ℝ) * (2:ℝ)^t / b^(oddSteps f x t) ∧
    (f^[t] x:ℝ) * (2:ℝ)^t / b^(oddSteps f x t) ≤
      (x:ℝ) * exp ((1190/9) * (85/88:ℝ)^k) := by
  rw [d.relative_height hb hx]
  refine ⟨le_mul_of_one_le_right (by positivity) ?_,
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr (d.tail hinj k hl)) (by positivity)⟩
  exact one_le_exp_iff.mpr (sum_nonneg fun i _ ↦ fee_nonneg _)

theorem Dynamics.summable_fee (d : Dynamics f b) (hx : 0 < x)
    (h : Function.Injective (fun i ↦ f^[i] x)) :
    Summable (fun i : ℕ ↦ fee (f^[i] x)) := by
  apply summable_of_sum_le (c:=(1190/9) * (85/88:ℝ)^0) (fun i ↦ fee_nonneg _)
  exact fun A ↦ d.tail h.injOn 0 (fun i _ ↦ by rw [pow_zero];exact d.positive hx i)

/-- The ratio of actual orbit height to its prediction from the parities
has a finite limit for every positive trajectory with no repeat. -/
theorem Dynamics.ratio_limit (d : Dynamics f b) (hb : 0 < b) (hx : 0 < x)
    (h : Function.Injective (fun i ↦ f^[i] x)) :
    ∃ L : ℝ, (x:ℝ) ≤ L ∧
      Tendsto (fun t : ℕ ↦ (f^[t] x:ℝ) * (2:ℝ)^t / b^(oddSteps f x t)) atTop (𝓝 L) := by
  simp_rw [d.relative_height hb hx]
  have ht := d.summable_fee hx h
  refine ⟨_,le_mul_of_one_le_right (by positivity) ?_,
    (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp ht.hasSum.tendsto_sum_nat))⟩
  exact one_le_exp_iff.mpr (tsum_nonneg fun i ↦ fee_nonneg _)

end
end CollatzVisits

