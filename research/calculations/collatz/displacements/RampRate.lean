import RampScale
/-!
# Quantitative convergence of the harmonic approximation

The relative error after n turns is O(1/√n) once the initial
displacement has been reduced. This is a uniform estimate over
all heights and all signed gaps in the specified range.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

lemma alive_weight (n : ℕ) (s : S) :
    run n weight s ≤ (97/100)^n * weight s + 40 * live s := by
  by_cases hs : s = (0,0)
  · simp [hs,weight,offset]
  rw [live_of_ne hs,mul_one]
  exact mean_offset _ _

lemma delay_weight (i j : ℕ) (s : S) :
    run (i+j) weight s ≤ (97/100)^j * run i weight s + 40 * run i live s := by
  rw [run_add_time]
  have h := run_mono i (alive_weight j) s
  rwa [run_add i _ (fun z => 40*live z),run_scale,run_scale] at h

lemma geometric_bound (n : ℕ) : ((n:ℝ)+34)*(97/100)^n ≤ 34 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [show (0:ℝ) ≤ (97/100)^n by positivity,
      show (0:ℝ) ≤ n*(97/100)^n by positivity]

lemma weight_tail {C : ℝ} (hc : 1 ≤ C)
    (ht : ∀ J n : ℕ, ∀ s : S, small J s → 200*J ≤ n →
      √((n:ℝ)+1) * run n live s ≤ C * heightLimit s)
    {n J : ℕ} {s : S} (hs : small J s) (hn : 400*J ≤ n) :
    √((n:ℝ)+1) * run n weight s ≤ 6000*C*heightLimit s := by
  by_cases h : s = (0,0)
  · simp [h,weight,offset]
  let i := n/2
  let j := n-i
  have he : i+j = n := by unfold j i;omega
  have hi : 200*J ≤ i := by unfold i;omega
  have hj : i ≤ j := by unfold i j;omega
  have ha : √((n:ℝ)+1) ≤ 2*√((i:ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ i+1)]
    exact ⟨by positivity,by exact_mod_cast (show n+1 ≤ 2^2*(i+1) by unfold i;omega)⟩
  have hb : √((n:ℝ)+1) ≤ 2*((j:ℝ)+34) := by
    rw [sqrt_le_iff]
    have he' : (n:ℝ) ≤ 2*j := by exact_mod_cast (show n ≤ 2*j by omega)
    exact ⟨by positivity,by nlinarith [Nat.cast_nonneg (α:=ℝ) j]⟩
  have hh : √((n:ℝ)+1)*run i live s ≤ 2*C*heightLimit s := by
    linarith [ht J i s hs hi,mul_le_mul_of_nonneg_right ha (run_nonneg i live_nonneg s)]
  have hw : √((n:ℝ)+1)*(97/100)^j ≤ 68 := by
    linarith [geometric_bound j,mul_le_mul_of_nonneg_right hb
      (by positivity : (0:ℝ) ≤ (97/100)^j)]
  have hw' := mul_le_mul hw (weight_after hs (by omega : 100*J ≤ i))
    (run_nonneg i weight_nonneg s) (by norm_num)
  have hz := delay_weight i j s
  rw [he] at hz
  apply (mul_le_mul_of_nonneg_left hz (sqrt_nonneg _)).trans
  linarith [one_le_mul_of_one_le_of_one_le hc (limit_unit h)]

theorem height_rate : ∃ D : ℝ, 1 ≤ D ∧ ∀ J n : ℕ, ∀ s : S, small J s → 400*J ≤ n →
    √((n:ℝ)+1) * (heightLimit s - run n height s) ≤ D * heightLimit s := by
  obtain ⟨C,hc,ht⟩ := limit_controls
  obtain ⟨K,hk,hK⟩ := remaining_price
  have hC : 0 ≤ C := by linarith
  have hkp : 0 ≤ K := by linarith
  refine ⟨(K+6000)*C,by nlinarith,fun J n s hs hn => ?_⟩
  have hh := mul_le_mul_of_nonneg_left (ht J n s hs (by omega)) hkp
  have hw := weight_tail hc ht hs hn
  linarith [mul_le_mul_of_nonneg_left (hK n s) (sqrt_nonneg ((n:ℝ)+1))]

end
end CollatzVisits.Twins
