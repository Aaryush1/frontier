import MovingThreshold

/-!
# Uniform natural densities at arbitrary moving thresholds

A single fixed ratio X/(M+1) suffices at each precision, with no
dependence on the threshold or the test. Positive starts are counted
on the inclusive interval from 1 to X.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology

variable {M B Q X : ℕ} {D : ℝ} {f : ℕ → ℝ}

lemma WindowBound.relative (h : WindowBound D) (hd : 1 ≤ D) (ε : ℝ) (he : 0 < ε) :
    ∃ q : ℕ, ∀ Q B M X : ℕ, q ≤ Q → M ≤ 2^(B+Q^4) → 2^(B+8*Q^4) ≤ X →
    ∀ f, Test M f → |average f 0 X - density f| ≤ ε := by
  obtain ⟨k,hk⟩ := average_base (ε/10) (by positivity)
  obtain ⟨u,hu⟩ := exists_nat_gt (32*D/ε)
  refine ⟨k+u+2,fun Q B M X hQ hM hx f p ↦ ?_⟩
  have hp : 0 < X := lt_of_lt_of_le (by positivity) hx
  have qp : 0 < Q := by omega
  have h2 : 2 ≤ Q := by omega
  have hm := Nat.le_log_of_pow_le (by decide) hx
  obtain ⟨R,hR,lo,_,t⟩ := h.at_height hd h2 hM p hm
  have hM' : M ≤ 2^(B+R^4) := hM.trans (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.pow_le_pow_left hR _) _))
  have s := hk R (by omega) B M hM' f p (Nat.log 2 X) X lo
    (Nat.pow_log_le_self 2 hp.ne') (Nat.lt_pow_succ_log_self (by decide) X).le
  have d := h.center_limit hd h2 hM p
  have hq : 32*D/ε < Q := hu.trans_le (by exact_mod_cast (show u ≤ Q by omega))
  rw [div_lt_iff₀ he] at hq
  have e : 8*D/Q ≤ ε/4 := by rw [div_le_iff₀ (by positivity)];linarith
  rw [abs_sub_comm] at s d
  exact ((abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add s t)) d)).trans (by linarith)

lemma Test.positive_error (p : Test M f) (X : ℕ) :
    |average f 1 X - average f 0 X| ≤ 1/(X:ℝ) := by
  have e := (block_add f 0 1 X).symm.trans
    ((congrArg (block f 0) (add_comm 1 X)).trans (block_add f 0 X 1))
  have e1 (i : ℕ) : block f i 1 = f i := by simp [block]
  rw [e1,zero_add,e1,zero_add] at e
  unfold average
  rw [←sub_div,show block f 1 X - block f 0 X = f X - f 0 by linarith,abs_div,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ X)]
  exact div_le_div_of_nonneg_right (p.within _ _) (by positivity)

theorem relative_density (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ M X, (M+1)*R ≤ X →
    ∀ f, Test M f → |average f 1 X - density f| ≤ ε := by
  obtain ⟨D,hd,h⟩ := harmonic_windows
  obtain ⟨q,hq⟩ := h.relative hd (ε/2) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  let Q := q+1
  let R := 2^(8*Q^4)+k
  have rp : 0 < R := by unfold R;positivity
  refine ⟨R,rp,fun M X hx f p ↦ ?_⟩
  have rX : R ≤ X := (Nat.le_mul_of_pos_left _ (by omega : 0 < M+1)).trans hx
  have xp := rp.trans_le rX
  have kX : k ≤ X := (Nat.le_add_left _ _).trans rX
  have e : 1/(X:ℝ) ≤ ε/2 := by
    rw [div_lt_iff₀ he] at hk
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kX) he.le]
  let B := Nat.log 2 (M+1)
  have hB : M ≤ 2^(B+Q^4) := by
    have h1 : M+1 < 2^(B+1) := Nat.lt_pow_succ_log_self (by decide) _
    have h2 : 0 < Q^4 := by unfold Q;positivity
    exact (show M ≤ 2^(B+1) by omega).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hX : 2^(B+8*Q^4) ≤ X := by
    rw [pow_add]
    exact (Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega : M+1 ≠ 0))
      (Nat.le_add_right _ k)).trans hx
  have b := hq Q B M X (by unfold Q;omega) hB hX f p
  exact ((abs_sub_le _ _ _).trans (add_le_add ((p.positive_error X).trans e) b)).trans
    (by linarith)

theorem Test.positive_tendsto (p : Test M f) : Tendsto (average f 1) atTop (𝓝 (density f)) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨R,_,hR⟩ := relative_density (ε/2) (by positivity)
  exact ⟨(M+1)*R,fun X hx ↦ by
    rw [Real.dist_eq]
    exact (hR M X hx f p).trans_lt (by linarith)⟩

lemma Test.range_limit (p : Test M f) : 0 ≤ density f ∧ density f ≤ 1 :=
  ⟨ge_of_tendsto p.tendsto (Eventually.of_forall (fun i ↦ (p.avg 0 i).1)),
    le_of_tendsto' p.tendsto (fun i ↦ (p.avg 0 i).2)⟩

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.relative_density
#print axioms CollatzVisits.Transfer.Test.positive_tendsto
