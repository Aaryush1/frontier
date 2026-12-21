import AbelWindows
import MixingProof

/-!
# Natural density exists uniformly for tests invariant above a threshold

The threshold may grow with the lower sample size. The statement is
uniform over all tests in the indicated class at each scale.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology

def density (f : ℕ → ℝ) : ℝ := limUnder atTop (average f 0)

variable {M Q a X Y : ℕ} {D ε : ℝ} {f : ℕ → ℝ}

lemma WindowBound.approx_center (h : WindowBound D) (hd : 1 ≤ D)
    (ε : ℝ) (he : 0 < ε) :
    ∃ q : ℕ, ∀ (Q M a X : ℕ), 2 ≤ Q → M ≤ 2^(a+Q^4) →
    2^(a+8*Q^4) ≤ X →
    (∀ R : ℕ, Q ≤ R → Nat.log 2 X ≤ a+128*R^4 → q ≤ R ∧ M ≤ 2^(R^4)) →
    ∀ f, Test M f → |average f 0 X - center f a Q| ≤ 8*D/Q + ε := by
  obtain ⟨q,hq⟩ := average_window (ε/5) (by positivity)
  refine ⟨q,fun Q M a X hQ hM hx good f p ↦ ?_⟩
  have xx : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hm := Nat.le_log_of_pow_le (by decide) hx
  obtain ⟨R,hR,lo,hi,t⟩ := h.at_height hd hQ hM p hm
  obtain ⟨hr,hr'⟩ := good R hR hi
  have s := hq R hr M hr' f p (Nat.log 2 X) X (by omega)
    (Nat.pow_log_le_self 2 xx.ne') (Nat.lt_pow_succ_log_self (by decide) X).le
  rw [abs_sub_comm] at s
  exact ((abs_sub_le _ _ _).trans (add_le_add s t)).trans (by linarith)

lemma WindowBound.uniform_center (h : WindowBound D) (hd : 1 ≤ D)
    (ε : ℝ) (he : 0 < ε) :
    ∃ q : ℕ, ∀ (Q M X : ℕ), q ≤ Q → M ≤ 2^(Q^4) → 2^(8*Q^4) ≤ X →
    ∀ f, Test M f → |average f 0 X - center f 0 Q| ≤ ε := by
  obtain ⟨q,hq⟩ := h.approx_center hd (ε/2) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_gt (16*D/ε)
  refine ⟨q+k+2,fun Q M X hQ hM hx f p ↦ ?_⟩
  have hq' : 0 < Q := by omega
  have h1 := hq Q M 0 X (by omega) (by simpa using hM) (by simpa using hx)
    (fun R hr _ ↦ ⟨by omega,hM.trans (Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_left hr _))⟩) f p
  have h2 : 16*D/ε < Q := hk.trans_le (by exact_mod_cast (show k ≤ Q by omega))
  rw [div_lt_iff₀ he] at h2
  apply h1.trans
  rw [←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  linarith

theorem uniform_cauchy (ε : ℝ) (he : 0 < ε) :
    ∃ q : ℕ, ∀ (Q M X Y : ℕ), q ≤ Q → M ≤ 2^(Q^4) → 2^(8*Q^4) ≤ X → 2^(8*Q^4) ≤ Y →
    ∀ f, Test M f → |average f 0 X - average f 0 Y| ≤ ε := by
  obtain ⟨D,hd,h⟩ := harmonic_windows
  obtain ⟨q,hq⟩ := h.uniform_center hd (ε/2) (by positivity)
  refine ⟨q,fun Q M X Y hQ hM hx hy f p ↦ ?_⟩
  have h1 := hq Q M X hQ hM hx f p
  have h2 := hq Q M Y hQ hM hy f p
  rw [abs_sub_comm] at h2
  exact ((abs_sub_le _ _ _).trans (add_le_add h1 h2)).trans (by linarith)

theorem Test.tendsto (p : Test M f) : Tendsto (average f 0) atTop (𝓝 (density f)) := by
  have hc : CauchySeq (average f 0) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨q,hq⟩ := uniform_cauchy (ε/2) (by positivity)
    let Q := q+M
    have h : M ≤ 2^(Q^4) :=
      (show M ≤ Q by unfold Q;omega).trans ((Nat.le_self_pow (by decide) _).trans
        (Nat.lt_two_pow_self (n:=Q^4)).le)
    refine ⟨2^(8*Q^4),fun X hx Y hy ↦ ?_⟩
    rw [Real.dist_eq]
    exact (hq Q M X Y (by unfold Q;omega) h hx hy f p).trans_lt (by linarith)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  rw [density,hx.limUnder_eq]
  exact hx

theorem uniform_density (ε : ℝ) (he : 0 < ε) :
    ∃ q : ℕ, ∀ (Q M X : ℕ), q ≤ Q → M ≤ 2^(Q^4) → 2^(8*Q^4) ≤ X →
    ∀ f, Test M f → |average f 0 X - density f| ≤ ε := by
  obtain ⟨q,hq⟩ := uniform_cauchy ε he
  refine ⟨q,fun Q M X hQ hM hx f p ↦ ?_⟩
  apply le_of_tendsto (tendsto_const_nhds.sub p.tendsto).abs
  exact eventually_atTop.mpr ⟨2^(8*Q^4),fun Y hy ↦ hq Q M X Y hQ hM hx hy f p⟩

lemma WindowBound.center_limit (h : WindowBound D) (hd : 1 ≤ D)
    (hQ : 2 ≤ Q) (hM : M ≤ 2^(a+Q^4)) (p : Test M f) :
    |density f - center f a Q| ≤ 8*D/Q := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨q,hq⟩ := h.approx_center hd ε he
  apply le_of_tendsto (p.tendsto.sub tendsto_const_nhds).abs
  let b := q+M+Q
  have hb : Q^4 ≤ b^4 := Nat.pow_le_pow_left (by unfold b;omega) _
  apply eventually_atTop.mpr
  refine ⟨2^(a+128*b^4),fun X hx ↦ hq Q M a X hQ hM
    ((Nat.pow_le_pow_right (by decide) (by omega)).trans hx) ?_ f p⟩
  intro R _ hi
  have hl := Nat.le_log_of_pow_le (by decide) hx
  have hbR := (Nat.pow_le_pow_iff_left (by decide : (4:ℕ) ≠ 0)).mp
    (show b^4 ≤ R^4 by omega)
  exact ⟨by unfold b at *;omega, (show M ≤ R by unfold b at *;omega).trans
    ((Nat.le_self_pow (by decide) _).trans (Nat.lt_two_pow_self (n:=R^4)).le)⟩

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.Test.tendsto
#print axioms CollatzVisits.Transfer.uniform_density
#print axioms CollatzVisits.Transfer.WindowBound.center_limit
