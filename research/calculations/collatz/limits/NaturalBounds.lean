import MinimumLaw

/-!
# A natural-density consequence for arbitrary growing barriers
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical

theorem small_tail (ε : ℝ) (he : 0 < ε) :
    ∃ M N, ∀ X ≥ N, frequency minimumState (Set.Ioi M) X ≤ ε := by
  obtain ⟨M,hm⟩ := small_missing (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := minimum_converges (ε/2) (by positivity)
  refine ⟨M,N,fun X hx ↦ ?_⟩
  have h := hN X hx (Set.Ioi M)
  rw [minimum_tail] at h
  linarith [(abs_le.mp h).2]

def missesBarrier (b : ℕ → ℕ) (X : ℕ) :=
  ((#((Icc 1 X).filter fun x ↦ ∀ n : ℕ, b x ≤ collatzStep^[n] x)):ℝ) / X

lemma barrier_cut {b : ℕ → ℕ} {M N : ℕ} (h : ∀ x ≥ N, M < b x) (X : ℕ) :
    missesBarrier b X ≤ N/(X:ℝ) + frequency minimumState (Set.Ioi M) X := by
  unfold missesBarrier frequency
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let S := (Icc 1 X).filter (fun x ↦ ∀ n : ℕ, b x ≤ collatzStep^[n] x)
  let A := (Icc 1 X).filter (fun x ↦ minimumState x ∈ Set.Ioi M)
  have hs : S ⊆ range N ∪ A := by
    intro x hx
    obtain ⟨hi,hh⟩ := mem_filter.mp hx
    by_cases xN : x < N
    · exact mem_union.mpr (Or.inl (mem_range.mpr xN))
    obtain ⟨n,hn⟩ := least_attained collatzStep x
    have e : M < minimumState x := ((h x (le_of_not_gt xN)).trans_le (hh n)).trans_eq hn
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hi,e⟩))
  have l := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at l
  have l' : (#S:ℝ) ≤ (N:ℝ) + #A := by exact_mod_cast l
  unfold S A at l'
  exact l'.trans_eq (by congr!)

/-- Each start has its own barrier. No monotonicity is required. -/
theorem natural_almost_bounded (b : ℕ → ℕ) (hb : Tendsto b atTop atTop) :
    Tendsto (missesBarrier b) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨M,N,hn⟩ := small_tail (ε/3) (by positivity)
  obtain ⟨L,hl⟩ := eventually_atTop.mp (hb.eventually (eventually_gt_atTop M))
  obtain ⟨k,hk⟩ := exists_nat_gt (3*L/ε)
  refine ⟨N+k+1,fun X hx ↦ ?_⟩
  have hp : 0 < X := by omega
  have kp : (k:ℝ) < X := by exact_mod_cast (show k < X by omega)
  have s : (L:ℝ)/X ≤ ε/3 := by
    have l := hk.trans kp
    rw [div_lt_iff₀ he] at l
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold missesBarrier;positivity)]
  exact (barrier_cut hl X).trans_lt (by linarith [hn X (by omega)])

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.natural_almost_bounded
