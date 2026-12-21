import RampLimit
import TwinUpper
/-!
# Uniform comparison with the harmonic length

Once the initial displacement has had time to contract, the scaled
survival probability is comparable to the harmonic length. The
comparison constants do not depend on the signed gap.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

variable {s : S} {J n : ℕ}

lemma remaining_price : ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, ∀ s : S,
    heightLimit s ≤ run n height s + K*run n live s + run n weight s := by
  obtain ⟨K,hk,hK⟩ := limit_majorant
  refine ⟨K,hk,fun n s => ?_⟩
  have h := run_mono n hK s
  rwa [limit_fixed,run_add _ _ weight,run_add _ height,run_scale] at h

lemma weight_after (hs : small J s) (hn : 100*J ≤ n) : run n weight s ≤ 81 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [run_add_time]
  have h := run_mono (100*J) (mean_offset t) s
  rw [run_add _ _ (fun _ => 40),run_const,run_scale] at h
  have hh : (97/100:ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hh (run_nonneg (100*J) weight_nonneg s),burn_weight hs]

theorem limit_growth : ∃ D : ℝ, 1 ≤ D ∧ ∀ J : ℕ, ∀ s : S, small J s →
    heightLimit s ≤ height s + D*√((J:ℝ)+1) := by
  obtain ⟨K,hk,hK⟩ := remaining_price
  refine ⟨K+51,by linarith,fun J s hs => ?_⟩
  have hh : √(((100*J:ℕ):ℝ)) ≤ 10 * √((J:ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ J+1)]
    push_cast
    exact ⟨by positivity,by linarith⟩
  have he : 1 ≤ √((J:ℝ)+1) := by
    simpa only [sqrt_one] using sqrt_le_sqrt (by simp : (1:ℝ) ≤ (J:ℝ)+1)
  have h := ((alive (100*J) s).trans (live_le_one s)).trans he
  linarith [hK (100*J) s,height_mean (100*J) s,burn_weight hs,
    mul_le_mul_of_nonneg_left h (show 0 ≤ K by linarith)]

lemma bulk_after (hs : small J s) (h : s ≠ (0,0)) :
    run (100*J) bulk s ≤ 43 * heightLimit s := by
  unfold bulk
  rw [run_add _ _ (fun _ => 1),run_const,run_add _ height weight]
  linarith [le_limit (100*J) s,burn_weight hs,limit_unit h]

theorem limit_controls : ∃ C : ℝ, 1 ≤ C ∧ ∀ J n : ℕ, ∀ s : S, small J s → 200*J ≤ n →
    √((n:ℝ)+1) * run n live s ≤ C * heightLimit s := by
  obtain ⟨C,hc,ht⟩ := walk_tail
  refine ⟨86*C,by linarith,fun J n s hs hn => ?_⟩
  by_cases h : s = (0,0)
  · simp [h]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 100*J ≤ n by omega)
  have hu : √(((100*J+j:ℕ):ℝ)+1) ≤ 2 * √((j:ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ j+1)]
    push_cast
    have hj : 100*(J:ℝ) ≤ j := by exact_mod_cast (show 100*J ≤ j by omega)
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) j]⟩
  have hb := mul_le_mul_of_nonneg_left (bulk_after hs h) (by linarith : 0 ≤ C)
  linarith [transfer ht (100*J) j s,
    mul_le_mul_of_nonneg_right hu (run_nonneg (100*J+j) live_nonneg s)]

lemma floor_bound (hm : s.1^2 ≤ n+1) :
    √((floorH s)^2+3*n) ≤ 2*√((n:ℝ)+1) := by
  rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ n+1)]
  refine ⟨by positivity,?_⟩
  have hd : (height s)^2 ≤ (n:ℝ)+1 := by unfold height;exact_mod_cast hm
  rw [floorH,max_def]
  split <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

theorem survival_controls : ∃ D : ℝ, 1 ≤ D ∧ ∀ J n : ℕ, ∀ s : S,
    small J s → 100*J ≤ n → s.1^2 ≤ n+1 →
    heightLimit s ≤ D * √((n:ℝ)+1) * run n live s := by
  obtain ⟨K,hk,hK⟩ := remaining_price
  refine ⟨K+164,by linarith,fun J n s hs hn hm => ?_⟩
  by_cases h : s = (0,0)
  · simp [h]
  have h1 := (first_le n s).trans (mul_le_mul_of_nonneg_left
    (floor_bound hm) (run_nonneg _ live_nonneg _))
  have he : 1 ≤ √((n:ℝ)+1) := by
    simpa only [sqrt_one] using sqrt_le_sqrt (by simp : (1:ℝ) ≤ (n:ℝ)+1)
  have h2 := mul_le_mul_of_nonneg_left he
    (mul_nonneg (show 0 ≤ K by linarith) (run_nonneg n live_nonneg s))
  have hu : √(1+3*(n:ℝ)) ≤ 2*√((n:ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ n+1)]
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
  have h3 := (sharp_lower n s h).trans (mul_le_mul_of_nonneg_left hu (run_nonneg _ live_nonneg _))
  linarith [hK n s,weight_after hs hn]

end
end CollatzVisits.Twins
