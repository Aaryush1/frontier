import CountableLaw

/-!
# The complete distribution at first entry, including failure to enter
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open scoped Classical
open Filter Topology
variable {F : ℕ → ℕ} {x M : ℕ}

/-- The first state at most M. Failure to enter is a separate outcome. -/
def entry (F : ℕ → ℕ) (M x : ℕ) : Option ℕ :=
  if h : ∃ n : ℕ, F^[n] x ≤ M then some (F^[Nat.find h] x) else none

lemma entry_none : entry F M x = none ↔ ∀ n : ℕ, M < F^[n] x := by
  simp [entry]

lemma entry_some {y : ℕ} (h : entry F M x = some y) :
    y ≤ M ∧ ∃ n : ℕ, F^[n] x = y ∧ ∀ k < n, M < F^[k] x := by
  unfold entry at h
  split at h
  next ht =>
    obtain rfl := Option.some.inj h
    exact ⟨Nat.find_spec ht,Nat.find ht,rfl,fun k hk ↦ lt_of_not_ge (Nat.find_min ht hk)⟩
  contradiction

lemma entry_now (F : ℕ → ℕ) (hx : x ≤ M) : entry F M x = some x := by
  have h : ∃ n : ℕ, F^[n] x ≤ M := ⟨0,hx⟩
  rw [entry,dif_pos h,(Nat.find_eq_zero h).mpr hx,Function.iterate_zero_apply]

lemma entry_step (F : ℕ → ℕ) (hx : M < x) : entry F M x = entry F M (F x) := by
  by_cases h : ∃ n : ℕ, F^[n] x ≤ M
  · have h' : ∃ n : ℕ, F^[n+1] x ≤ M := by
      obtain ⟨n,hn⟩ := h
      cases n with
      | zero => exact False.elim (hx.not_ge hn)
      | succ n => exact ⟨n,hn⟩
    have ht : ∃ n : ℕ, F^[n] (F x) ≤ M := h'
    have he : Nat.find h' = Nat.find ht :=
      Nat.find_congr' (fun {_} ↦ by rw [Function.iterate_succ_apply])
    rw [entry,dif_pos h,entry,dif_pos ht,Nat.find_comp_succ h h' hx.not_ge,
      he,Function.iterate_succ_apply]
  have ht : ¬∃ n : ℕ, F^[n] (F x) ≤ M := by
    rintro ⟨n,hn⟩
    exact h ⟨n+1,hn⟩
  rw [entry,dif_neg h,entry,dif_neg ht]

lemma ordinary_even (h : Even x) : collatzStep x = T x := by
  rw [T,collatzStep,if_pos h,if_pos h]

lemma ordinary_odd (h : ¬Even x) :
    x < collatzStep x ∧ collatzStep (collatzStep x) = T x := by
  have he : Even (3*x+1) := by rw [Nat.even_iff] at h ⊢;omega
  have e : collatzStep x = 3*x+1 := by rw [collatzStep,if_neg h]
  rw [e,collatzStep,if_pos he,T,if_neg h]
  exact ⟨by omega,rfl⟩

lemma stable_ordinary {α : Type*} {g : ℕ → α}
    (h : ∀ x, M < x → g x = g (collatzStep x)) : Stable M g := by
  intro x hx
  rw [h x hx]
  by_cases e : Even x
  · rw [ordinary_even e]
  obtain ⟨ha,hb⟩ := ordinary_odd e
  rw [h (collatzStep x) (hx.trans ha),hb]

lemma entry_stable (M : ℕ) : Stable M (entry collatzStep M) :=
  stable_ordinary (fun _ h ↦ entry_step collatzStep h)

lemma entry_match {n : ℕ} (h : collatzStep^[n] x ≤ M) :
    entry collatzStep M x = entry T M x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hx : x ≤ M
    · rw [entry_now _ hx,entry_now _ hx]
    have hg := lt_of_not_ge hx
    rw [entry_stable M x hg,entry_step T hg]
    cases n with
    | zero => exact False.elim (hx h)
    | succ n =>
      rw [Function.iterate_succ_apply] at h
      by_cases e : Even x
      · rw [ordinary_even e] at h
        exact ih n (by omega) h
      obtain ⟨ha,hb⟩ := ordinary_odd e
      cases n with
      | zero => exact False.elim ((hg.trans ha).not_ge h)
      | succ n =>
        rw [Function.iterate_succ_apply,hb] at h
        exact ih n (by omega) h

theorem same_entry (M : ℕ) : entry collatzStep M = entry T M := by
  funext x
  by_cases h : ∃ n : ℕ, collatzStep^[n] x ≤ M
  · obtain ⟨n,hn⟩ := h
    exact entry_match hn
  push Not at h
  have h1 : entry collatzStep M x = none := entry_none.mpr h
  have h2 : entry T M x = none := entry_none.mpr fun n ↦ by
    rw [←ordinary n x]
    exact h _
  rw [h1,h2]

theorem entry_distribution (M : ℕ) :
    Converges (entry collatzStep M) ∧
    HasSum (fun y ↦ law (entry collatzStep M) {y}) 1 :=
  ⟨(entry_stable M).converges,(entry_stable M).converges.total⟩

theorem uniform_entry (ε : ℝ) (he : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ M X, (M+1)*R ≤ X →
    ∀ E : Set (Option ℕ),
      |frequency (entry collatzStep M) E X - law (entry collatzStep M) E| ≤ ε := by
  obtain ⟨R,hr,h⟩ := relative_law (α:=Option ℕ) ε he
  exact ⟨R,hr,fun M X hx ↦ h M X hx _ (entry_stable M)⟩

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.same_entry
#print axioms CollatzVisits.Transfer.entry_distribution
#print axioms CollatzVisits.Transfer.uniform_entry
