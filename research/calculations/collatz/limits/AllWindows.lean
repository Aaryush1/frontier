import HarmonicMean

/-!
# An arbitrary starting octave by a finite telescoping argument
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {D : ℝ} {Q a M m : ℕ} {f : ℕ → ℝ}

theorem WindowBound.at_height (h : WindowBound D) (hd : 1 ≤ D) (hq : 2 ≤ Q)
    (hM : M ≤ 2^(a+Q^4)) (p : Test M f) (hm : a+8*Q^4 ≤ m) :
    ∃ R : ℕ, Q ≤ R ∧ a+8*R^4 ≤ m ∧ m ≤ a+128*R^4 ∧
      |hmean f m (R^3) - center f a Q| ≤ 8*D/Q := by
  suffices haux : ∀ N Q : ℕ, 2 ≤ Q → m ≤ N+Q → M ≤ 2^(a+Q^4) → a+8*Q^4 ≤ m →
      ∃ R : ℕ, Q ≤ R ∧ a+8*R^4 ≤ m ∧ m ≤ a+128*R^4 ∧
      |hmean f m (R^3) - center f a Q| ≤ 8*D/Q from haux m Q hq (by omega) hM hm
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro q hq' hN hMq hmq
    have qp : 0 < q := by omega
    have q4 : q ≤ q^4 := Nat.le_self_pow (by decide) _
    by_cases low : m ≤ a+128*q^4
    · refine ⟨q,le_rfl,hmq,low,?_⟩
      exact (h.compare hd hq' hMq p le_rfl hmq (by omega)).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have q4' : (2*q)^4 = 16*q^4 := by rw [mul_pow];norm_num
    have next : a+8*(2*q)^4 ≤ m := by rw [q4']; omega
    have hMq' : M ≤ 2^(a+(2*q)^4) := hMq.trans (Nat.pow_le_pow_right (by decide) (by omega))
    obtain ⟨r,hr,lo,hi,near⟩ := ih (N-1) (by omega) (2*q) (by omega) (by omega) hMq' next
    refine ⟨r,by omega,lo,hi,?_⟩
    refine ((abs_sub_le _ _ _).trans (add_le_add near (h.double hd hq' hMq p))).trans ?_
    push_cast
    exact le_of_eq (by field_simp; ring)

end
end CollatzVisits.Transfer
