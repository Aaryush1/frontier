import PassageEntry
/-!
# Moving between ordinary and shortcut first-entry clocks
-/
open CollatzConjecture
namespace CollatzVisits.Passage
noncomputable section

variable {M x t u : ℕ} {F : ℕ → ℕ} {A : Set ℕ}

lemma has_first (h : F^[u] x ∈ A) : ∃ t ≤ u, first F A x t := by
  classical
  have h₀ : hit F A x := ⟨u,h⟩
  exact ⟨Nat.find h₀,Nat.find_min' h₀ h,Nat.find_spec h₀,fun _ h' => Nat.find_min h₀ h'⟩

lemma time_unique (h : first F A x t) (h' : first F A x u) : t = u := by
  rcases lt_trichotomy t u with ht|ht|ht
  · exact False.elim (h'.2 _ ht h.1)
  · exact ht
  exact False.elim (h.2 _ ht h'.1)

lemma before (h : ∀ j < t, M < T^[j] x) :
    ∀ k < t + odds t x, M < collatzStep^[k] x := by
  induction t with
  | zero => simp
  | succ t ih =>
    intro k hk
    by_cases h₁ : k < t + odds t x
    · exact ih (fun j hj => h j (by omega)) k h₁
    have hc := h t (by omega)
    by_cases h₂ : k = t + odds t x
    · rwa [h₂,ordinary]
    rw [odds_last] at hk
    by_cases he : Even (T^[t] x)
    · rw [if_pos he] at hk
      omega
    rw [if_neg he] at hk
    rw [show k = t + odds t x + 1 by omega,Function.iterate_succ_apply',ordinary,
        collatzStep,if_neg he]
    omega

lemma first_ordinary (h : first T (Set.Iic M) x t) :
    first collatzStep (Set.Iic M) x (t + odds t x) := by
  refine ⟨by rw [ordinary];exact h.1,?_⟩
  exact fun k hk => not_le.mpr (before (fun j hj => not_le.mp (h.2 j hj)) k hk)

lemma first_floor (h : first T (Set.Iic M) x t) (hx : M < x) :
    M+1 ≤ 2*T^[t] x := by
  cases t with
  | zero => simp;omega
  | succ t =>
    have ht : M < T^[t] x := not_le.mp (h.2 t (by omega))
    rw [Function.iterate_succ_apply']
    exact le_trans ht ((show clock T 3 from Or.inl ⟨rfl,rfl⟩).floor _)

lemma above {L j : ℕ} (hx : 2^L*(M+1) ≤ x) (hj : j ≤ L) (hf : F = T ∨ F = collatzStep) :
    M < F^[j] x := by
  have h : ∀ y, y ≤ 2*F y := by
    rcases hf with rfl|rfl
    · exact (show clock T 3 from Or.inl ⟨rfl,rfl⟩).floor
    exact (show clock collatzStep 6 from Or.inr ⟨rfl,rfl⟩).floor
  have h' := (Nat.mul_le_mul_right (M+1) (Nat.pow_le_pow_right (by decide : 0 < 2) hj)).trans hx
  clear hx hj
  induction j generalizing x with
  | zero => simp only [pow_zero,one_mul] at h';exact h'
  | succ j ih =>
    rw [pow_succ',mul_assoc] at h'
    rw [Function.iterate_succ_apply]
    exact ih (by have := h x;omega)

end
end CollatzVisits.Passage
