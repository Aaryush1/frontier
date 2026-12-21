import JointGrid

/-!
# The shortcut and ordinary clocks together at first entry
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

open scoped Classical

variable {M x y t q : ℕ}

lemma stamp_now (h : x ≤ M) : stamp M x = some (x,0,0) :=
  stamp_some.mpr ⟨rfl,h,by simp,odds_zero x⟩

lemma stamp_ordinary (h : stamp M x = some (y,t,q)) :
    collatzStep^[t+q] x = y ∧ y ≤ M ∧ (∀ j < t+q, M < collatzStep^[j] x) := by
  obtain ⟨ht,hy,hi,rfl⟩ := stamp_some.mp h
  refine ⟨(ordinary t x).trans ht,hy,?_⟩
  clear ht hy h
  induction t with
  | zero => simp
  | succ t ih =>
    have cur := hi t (by omega)
    have prev := ih fun j hj ↦ hi j (by omega)
    intro j hj
    by_cases hs : j < t + odds t x
    · exact prev j hs
    by_cases he : j = t + odds t x
    · rwa [he,ordinary]
    rw [odds_last] at hj
    split at hj
    · omega
    next odd =>
      rw [show j = t + odds t x + 1 by omega,Function.iterate_succ_apply',ordinary,
        collatzStep,if_neg odd]
      omega

lemma ordinary_failure (h : stamp M x = none) (t : ℕ) : M < collatzStep^[t] x := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    have cur : M < x := stamp_none.mp h 0
    rw [stamp_step cur] at h
    have hn : stamp M (T x) = none := by simpa [shift] using h
    cases t with
    | zero => exact cur
    | succ t =>
      rw [Function.iterate_succ_apply]
      by_cases he : Even x
      · have h1 : collatzStep x = T x := by simp [collatzStep,T,he]
        rw [h1]
        exact ih t (by omega) hn
      have h1 : collatzStep x = 3*x+1 := by simp [collatzStep,he]
      have h2 : Even (3*x+1) := by rw [Nat.even_iff] at he ⊢;omega
      rw [h1]
      cases t with
      | zero => simp; omega
      | succ t =>
        have h3 : collatzStep (3*x+1) = T x := by simp [collatzStep,T,h2,he]
        rw [Function.iterate_succ_apply,h3]
        exact ih t (by omega) hn

variable (m n : ℕ) [NeZero m] [NeZero n]

lemma covers_odds : Spans ((1,0) : ZMod m × ZMod n) (0,1) := by
  rintro ⟨a,b⟩
  refine ⟨a.val,b.val,?_⟩
  ext <;> simp [tag, nsmul_eq_mul]

lemma covers_clocks : Spans ((1,1) : ZMod m × ZMod n) (0,1) := by
  rintro ⟨a,b⟩
  refine ⟨a.val,(b-a.val).val,?_⟩
  ext <;> simp [tag, nsmul_eq_mul]

omit [NeZero m] [NeZero n] in
lemma clocks_are (t q : ℕ) :
    tag ((1,1) : ZMod m × ZMod n) (0,1) t q = ((t : ZMod m),((t+q : ℕ) : ZMod n)) := by
  ext <;> simp [tag,nsmul_eq_mul]

theorem two_clocks (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ M X : ℕ, R*(M+1) ≤ X →
      Balanced M X ((1,1) : ZMod m × ZMod n) (0,1) ε :=
  joint_uniform (covers_clocks m n) ε he

theorem clock_and_odds (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ M X : ℕ, R*(M+1) ≤ X →
      Balanced M X ((1,0) : ZMod m × ZMod n) (0,1) ε :=
  joint_uniform (covers_odds m n) ε he

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.stamp_ordinary
#print axioms CollatzVisits.Clocks.ordinary_failure
#print axioms CollatzVisits.Clocks.clocks_are
#print axioms CollatzVisits.Clocks.two_clocks
#print axioms CollatzVisits.Clocks.clock_and_odds
