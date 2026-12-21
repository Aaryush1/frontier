import RampStage
/-!
# Uniform separation at large displacements

Once both the time and displacement exceed the stated thresholds,
the expected difference of odd counts exceeds M. The survival
estimate follows from the first and third moments.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

variable {M J N H : ℕ}

lemma price_total (hm : 0 < M) (hj : 2^(1100*M^2) ≤ J)
    (h1 : 2^J ≤ H) (h2 : H ≤ 2^(J+1)) (hn : 4*(J+1) ≤ N)
    (i : ℕ) (hi : 2*(i*span M) ≤ J) :
    i*(2*(M:ℝ)) ≤ i*run N height (0,H) +
      blockValue M * run (i*span M) (ramp M) (0,H) := by
  induction i with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_mul,zero_add]
    exact mul_nonneg (blockValue_nonneg _) (run_nonneg _ (ramp_nonneg _) _)
  | succ i ih =>
    rw [Nat.succ_mul i (span M)] at hi ⊢
    rw [Nat.cast_succ]
    have ht : 2*(i*span M) ≤ J := by omega
    linarith [ih ht,early_price hm hj h1 h2 hn ht]

lemma price_bound {i : ℕ} (hi : i ≤ N) (M : ℕ) (s : S) :
    blockValue M * run i (ramp M) s ≤ turns M * run N height s := by
  have h := run_mono i (ramp_le M) s
  rw [run_scale] at h
  have h' := mul_le_mul_of_nonneg_left (height_times hi s) (by positivity : 0 ≤ 2*(M:ℝ))
  apply (mul_le_mul_of_nonneg_left (h.trans h') (blockValue_nonneg M)).trans
  rw [turns,blockValue]
  push_cast
  exact le_of_eq (by ring)

theorem height_uniform (hm : 0 < M) (hj : 2^(1100*M^2) ≤ J)
    (h1 : 2^J ≤ H) (h2 : H ≤ 2^(J+1)) (hn : 4*(J+1) ≤ N) :
    (M:ℝ) ≤ run N height (0,H) := by
  have ht := (total_fits hm).trans hj
  have he := price_total hm hj h1 h2 hn (turns M) ht
  have hc := price_bound (by omega : turns M*span M ≤ N) M (0,H)
  have hp : 0 < (turns M:ℝ) := by unfold turns fee;positivity
  apply le_of_mul_le_mul_left _ hp
  linarith

theorem tail_uniform (hm : 0 < M) (hj : 2^(1100*M^2) ≤ J)
    (h1 : 2^J ≤ H) (h2 : H ≤ 2^(J+1)) (hn : 4*(J+1) ≤ N) :
    (M:ℝ) ≤ run N live (0,H) * √(1+3*(N:ℝ)) := by
  simpa [floorH,height] using (height_uniform hm hj h1 h2 hn).trans (first_le N _)

end
end CollatzVisits.Twins
