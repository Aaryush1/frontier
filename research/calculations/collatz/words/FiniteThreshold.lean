import FiniteArch

/-!
# A forbidden range for arithmetic-gap recurrences

Use differences of order 4s, starting at offset 2s or 2s+1. The
prescribed divisor grows faster than the archimedean bound whenever
P^21 exceeds R^13.
-/

namespace AffineGap

private lemma beats_square {A B : ℕ} (hB : 0 < B) (h : B < A) (C : ℕ) :
    ∃ s : ℕ, 0 < s ∧ C^s * B^(s*s) < A^(s*s) := by
  have hr : (1:ℚ) < (A:ℚ)/B := (one_lt_div (by positivity)).mpr (by exact_mod_cast h)
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt ((C:ℚ)+1) hr
  have hp : 0 < s := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn,pow_zero] at hs
    have : (0:ℚ) ≤ C := by positivity
    linarith
  refine ⟨s,hp,?_⟩
  have he : (C:ℚ) < ((A:ℚ)/B)^s := lt_trans (lt_add_one _) hs
  rw [div_pow,lt_div_iff₀ (by positivity)] at he
  have he' : C*B^s < A^s := by exact_mod_cast he
  have hl := Nat.pow_lt_pow_left he' hp.ne'
  rwa [mul_pow,←pow_mul,←pow_mul] at hl

private lemma offsets {m s : ℕ} (hs : 0 < s) (hm : m = 2*s ∨ m = 2*s+1) :
    42*(s*s) ≤ 4*s*(m+4*s) + tri (m+4*s+1) ∧
    tri (4*s) + tri (m+4*s+1) ≤ 26*(s*s) + 8*s ∧ m+4*s+1 ≤ 8*s := by
  have h₁ := twice_tri (4*s)
  rw [tri_succ (4*s)] at h₁
  have h₂ := twice_tri (m+4*s)
  rcases hm with rfl|rfl <;> refine ⟨?_,?_,?_⟩ <;> nlinarith

namespace Window

variable (X : Window)

def extra := X.V.natAbs^4 * 2^4 * X.cost^8 * X.R^8

private lemma comparison {L m s : ℕ} (hL : X.Valid L) (hsize : 10*s+1 ≤ L)
    (hs : 0 < s) (hm : m = 2*s ∨ m = 2*s+1)
    (hb : X.B (4*s) (m+4*s+1) ≠ 0) :
    (X.P^42)^(s*s) ≤ X.size 0 * X.extra^s * (X.R^26)^(s*s) := by
  obtain ⟨hl,hr,hc⟩ := offsets hs hm
  have h₀ := X.form_bound hL (n:=4*s) (m:=m) (by omega) hb
  have h₁ := X.arch_bound hL (4*s) m (by omega)
  calc
    _ = X.P^(42*(s*s)) := (pow_mul _ _ _).symm
    _ ≤ X.P^(4*s*(m+4*s) + tri (m+4*s+1)) := Nat.pow_le_pow_right X.pos hl
    _ = X.P^(4*s*(m+4*s)) * X.P^tri (m+4*s+1) := pow_add _ _ _
    _ ≤ X.V.natAbs^(4*s) * (X.F (4*s) m).natAbs * X.P^tri (m+4*s+1) :=
      Nat.mul_le_mul_right _ h₀
    _ = X.V.natAbs^(4*s) * ((X.F (4*s) m).natAbs * X.P^tri (m+4*s+1)) := mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ h₁
    _ ≤ X.V.natAbs^(4*s) * (X.size 0 * 2^(4*s) * X.cost^(8*s) * X.R^(26*(s*s)+8*s)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right X.cost_pos hc)) (Nat.pow_le_pow_right X.rpos hr))
    _ = _ := by unfold extra; rw [pow_mul (2:ℕ) 4 s]; ring

/-- A finite obstruction. The initial height enters just once, not raised
to a power depending on the length of the recurrence. -/
theorem finite_bound {L s : ℕ} (hL : X.Valid L) (hsize : 10*s+1 ≤ L) (hs : 0 < s) :
    (X.P^42)^(s*s) ≤ X.size 0 * X.extra^s * (X.R^26)^(s*s) := by
  by_cases h₀ : X.B (4*s) (2*s+4*s+1) = 0
  · apply X.comparison (m:=2*s+1) hL hsize hs (Or.inr rfl)
    rw [show 2*s+1+4*s+1 = 2*s+4*s+1+1 by omega]
    exact X.no_adjacent_zero hL _ _ (by omega) h₀
  exact X.comparison hL hsize hs (Or.inl rfl) h₀

end Window

theorem Data.threshold (X : Data) : X.P^21 ≤ X.R^13 := by
  by_contra! h
  have h' : X.R^26 < X.P^42 := by
    have hh := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    rwa [←pow_mul,←pow_mul] at hh
  obtain ⟨s,hs,he⟩ := beats_square (pow_pos X.rpos 26) h' (X.size 0 * X.extra)
  have hl := X.finite_bound (L:=10*s+1) (fun i _ ↦ X.step i) le_rfl hs
  have hu : X.size 0 ≤ (X.size 0)^s := by
    have hp : 0 < X.size 0 := by unfold Window.size; omega
    exact (pow_one _).symm.le.trans (Nat.pow_le_pow_right hp hs)
  rw [mul_pow] at he
  exact he.not_ge (hl.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu)))

end AffineGap
