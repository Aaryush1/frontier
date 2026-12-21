import TwinWalk
/-!
# A path to a meeting from any two translates

At height zero a suitable sequence of at most three turns makes the
absolute offset strictly smaller. This gives a strictly positive success
probability on every fixed finite set of translates.
-/
open Finset
namespace CollatzVisits.Twins
noncomputable section

variable {t : ℕ} {s : S} {ε : ℝ}

lemma step_left (h : run t live (left s) ≤ 1 - ε) : run (t+1) live s ≤ 1 - ε/2 := by
  rw [run_succ]
  linarith [(alive t (right s)).trans (live_le_one _)]

lemma step_right (h : run t live (right s) ≤ 1 - ε) : run (t+1) live s ≤ 1 - ε/2 := by
  rw [run_succ]
  linarith [(alive t (left s)).trans (live_le_one _)]

lemma reduce_even {K : ℕ} {k : ℤ} (he : k % 2 = 0) (hk : k.natAbs ≤ K+1)
    (hε : 0 < ε) (h : ∀ j : ℤ, j.natAbs ≤ K → run t live (0,j) ≤ 1 - ε) :
    run (t+3) live (0,k) ≤ 1 - ε/8 := by
  have hl : run t live (left (0,k)) ≤ 1 - ε := by
    simp only [left,he,if_true]
    exact h _ (by omega)
  exact (alive_anti (show t+1 ≤ t+3 by omega) _).trans ((step_left hl).trans (by linarith))

lemma reduce_unit {k : ℤ} (hk : k.natAbs = 1)
    (h : run t live (0,0) ≤ 1 - ε) : run (t+3) live (0,k) ≤ 1 - ε/8 := by
  have hc : ε/8 = ε/2/2/2 := by ring
  rw [hc]
  rcases (show k = 1 ∨ k = -1 by omega) with rfl | rfl
  · apply step_left
    apply step_left
    apply step_right
    exact h
  · apply step_right
    apply step_left
    apply step_right
    exact h

lemma reduce_odd {K : ℕ} {k : ℤ} (he : k % 2 ≠ 0) (hk : k.natAbs ≤ K+1)
    (hu : k.natAbs ≠ 1) (hε : 0 < ε)
    (h : ∀ j : ℤ, j.natAbs ≤ K → run t live (0,j) ≤ 1 - ε) :
    run (t+3) live (0,k) ≤ 1 - ε/8 := by
  apply (alive_anti (show t+2 ≤ t+3 by omega) _).trans
  apply le_trans _ (by linarith : 1 - ε/2/2 ≤ 1 - ε/8)
  by_cases hl : ((3*k+1)/2) % 2 = 0
  · apply step_right
    apply step_right
    have hr : ((1-3*k)/2) % 2 ≠ 0 := by omega
    simp only [right,he,hr,if_true,if_false,one_ne_zero,Nat.sub_self,pow_zero]
    exact h _ (by omega)
  apply step_left
  apply step_right
  simp only [left,right,he,hl,if_false,zero_add,one_ne_zero,Nat.sub_self,pow_zero]
  exact h _ (by omega)

lemma finite_success (K : ℕ) : ∃ t : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ k : ℤ, k.natAbs ≤ K → run t live (0,k) ≤ 1 - ε := by
  induction K with
  | zero =>
    refine ⟨0,1,zero_lt_one,fun k hk => ?_⟩
    have : k = 0 := by omega
    simp [this]
  | succ K ih =>
    obtain ⟨t,ε,hε,h⟩ := ih
    refine ⟨t+3,ε/8,by positivity,fun k hk => ?_⟩
    by_cases he : k % 2 = 0
    · exact reduce_even he hk hε h
    by_cases hu : k.natAbs = 1
    · exact reduce_unit hu (h _ (by simp))
    exact reduce_odd he hk hu hε h

/-- A bounded correction with drift equal to the short-time success probability. -/
def reserve (t : ℕ) (s : S) : ℝ := ∑ i ∈ range t, run i live s

lemma reserve_nonneg (t : ℕ) (s : S) : 0 ≤ reserve t s :=
  sum_nonneg (fun i _ => run_nonneg i live_nonneg s)

lemma reserve_le (t : ℕ) (s : S) : reserve t s ≤ t := by
  simpa [reserve] using sum_le_sum (s := range t)
    (fun i _ => (alive i s).trans (live_le_one s))

lemma reserve_step (t : ℕ) (s : S) :
    run 1 (reserve t) s = reserve t s + run t live s - live s := by
  have a : run 1 (reserve t) s = ∑ i ∈ range t, run (i+1) live s := by
    rw [run_one,reserve,reserve,← sum_add_distrib,Finset.sum_div]
    exact sum_congr rfl (fun i _ => (run_succ i live s).symm)
  have b := sum_range_succ' (fun i => run i live s) t
  rw [sum_range_succ,run_zero] at b
  rw [a,reserve]
  linarith

lemma reserve_contract (t : ℕ) (s : S) :
    run 1 (reserve t) s ≤ reserve t s := by
  rw [reserve_step]
  linarith [alive t s]

end
end CollatzVisits.Twins
