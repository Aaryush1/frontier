import RampSize
import RampBudget
/-!
# Accounting at one block of the walk

Every early state either has high expected final height, or pays
at least one unit in the scaled convex test over the next block.
Averaging over all states keeps the same inequality.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

variable {M J N H t : ℕ} {s : S}

lemma height_times (h : t ≤ N) (s : S) : run t height s ≤ run N height s := by
  induction N,h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (height_incr _ _)

lemma stage_or (hm : 0 < M) (hs : sound J s) (hn : 2*J+2 + lengthCut M ≤ N) :
    2*(M:ℝ) ≤ run N height s ∨
    1 ≤ fee M * (run (span M) (ramp M) s - ramp M s) := by
  obtain ⟨m,k⟩ := s
  by_cases hu : 2*M ≤ m
  · left
    apply le_trans _ (height_ge _ _)
    unfold height
    exact_mod_cast hu
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · obtain ⟨r,hr,u,hk,rfl⟩ := extract_pause hs
    by_cases hl : span M ≤ r
    · exact Or.inl ((long_pause hm hk hl).trans (height_times (by omega) _))
    right
    have he : ramp M (0,2^r*u) = 0 := by
      apply le_antisymm _ (ramp_nonneg _ _)
      apply (ramp_le _ _).trans
      simp [height]
    rw [he,sub_zero]
    have hf : (2:ℝ) ≤ fee M := by exact_mod_cast fee_ge M
    have h := active_zero hm hk (lt_of_not_ge hl)
    exact le_trans (by norm_num : (1:ℝ) ≤ 2*(1/2))
      (mul_le_mul hf h (by norm_num) (by positivity))
  right
  simpa only [fee,Nat.cast_pow,Nat.cast_ofNat] using
    active_positive (lt_of_not_ge hu) hp (span_long M) k

def blockValue (M : ℕ) : ℝ := 2*M*(fee M:ℝ)

lemma blockValue_nonneg (M : ℕ) : 0 ≤ blockValue M := by unfold blockValue; positivity

lemma stage_price (hm : 0 < M) (hs : sound J s) (hn : 2*J+2 + lengthCut M ≤ N) :
    2*(M:ℝ) + blockValue M * ramp M s ≤
      run N height s + blockValue M * run (span M) (ramp M) s := by
  rcases stage_or hm hs hn with h | h
  · exact add_le_add h (mul_le_mul_of_nonneg_left (ramp_ge M _ s) (blockValue_nonneg M))
  unfold blockValue
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*(M:ℝ)),
    run_nonneg N height_nonneg s]

lemma early_price (hm : 0 < M) (hj : 2^(1100*M^2) ≤ J)
    (h1 : 2^J ≤ H) (h2 : H ≤ 2^(J+1)) (hn : 4*(J+1) ≤ N)
    (ht : 2*t ≤ J) :
    2*(M:ℝ) + blockValue M * run t (ramp M) (0,H) ≤
      run N height (0,H) + blockValue M * run (t+span M) (ramp M) (0,H) := by
  have hh := length_fits hm hj
  have h := early_test ht h1 h2 (fun s hs =>
    stage_price hm hs (by omega : 2*J+2 + lengthCut M ≤ N-t))
  rw [run_add t (fun _ => 2*(M:ℝ)),run_const,run_scale,
      run_add t (run (N-t) height),run_scale,← run_add_time,← run_add_time,
      Nat.add_sub_of_le (by omega : t ≤ N)] at h
  exact h

end
end CollatzVisits.Twins
