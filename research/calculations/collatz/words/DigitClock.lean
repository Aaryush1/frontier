import DigitSeparation
import SparseCounting
import Clock

/-!
# Uniform separation on both Collatz clocks

On the ordinary clock an extra even state inserted after an odd input z
equals 3z+1. It cannot be a binary unit. Its ternary digit sum is one
greater than that of z, so a ternary bound transfers to the preceding
shortcut input.
-/

namespace CollatzAlphabet.Digits
open CollatzVisits CollatzConjecture
open CollatzPieces (tick tick_lower tick_upper tick_succ read_tick)

def Gap (f : ℕ → ℕ) (r B : ℕ) : Prop :=
  ∀ b, b = 2 ∨ b = 3 → ∀ x t, Light b r x → Light b r (f^[t] x) →
    2*t ≤ Nat.log 2 x → t ≤ B

lemma Light.pair {x y b r : ℕ} (h : Light b r x) (h' : Light b r y)
    (hb : b = 2 ∨ b = 3) : SparsePair (r+1) x y := by
  rcases hb with rfl|rfl
  · exact .inr ⟨fun he => h.1 (Nat.even_iff.mp he),h.2,h'.2⟩
  exact .inl ⟨h.2,h'.2⟩

lemma Light.inserted {x y b r : ℕ} (h : Light b r x) (h' : Light b r (3*y+1))
    (he : ¬Even y) (hb : b = 2 ∨ b = 3) : SparsePair (r+1) x y := by
  rcases hb with rfl|rfl
  · rw [Nat.even_iff] at he
    exact (h'.1 (by omega)).elim
  have hh := h'.2
  rw [weight_step (by decide : 1 < 3) (3*y+1),show (3*y+1)/3=y by omega] at hh
  exact .inl ⟨h.2,by omega⟩

lemma ordinary_pair {x t b r : ℕ} (h : Light b r x) (h' : Light b r (collatzStep^[t] x))
    (hb : b = 2 ∨ b = 3) :
    ∃ j ≤ t, t ≤ 2*j+1 ∧ SparsePair (r+1) x (T^[j] x) := by
  have aligned (j : ℕ) (hj : t = tick x j) :
      ∃ i ≤ t, t ≤ 2*i+1 ∧ SparsePair (r+1) x (T^[i] x) := by
    rw [hj,read_tick] at h'
    exact ⟨j,(tick_lower x j).trans_eq hj.symm,by have := tick_upper x j; omega,h.pair h' hb⟩
  obtain ⟨j,⟨hj,_⟩|⟨hj,_,_⟩⟩ := ordinary_represent x t
  · exact aligned j hj
  change t+1 = tick x j at hj
  cases j with
  | zero => simp at hj
  | succ j =>
    rw [tick_succ] at hj
    by_cases he : Even (T^[j] x)
    · rw [if_pos he] at hj
      exact aligned j (by omega)
    rw [if_neg he] at hj
    have ht : t = tick x j + 1 := by omega
    rw [ht,Function.iterate_succ_apply',read_tick,collatzStep,if_neg he] at h'
    exact ⟨j,by have := tick_lower x j; omega,by have := tick_upper x j;omega,h.inserted h' he hb⟩

theorem gaps (r : ℕ) : ∃ B, Gap T r B ∧ Gap collatzStep r B := by
  obtain ⟨B,hB⟩ := spacing (r+1) 1
  refine ⟨2*B+1,?_,?_⟩
  · intro b hb x t h h' ht
    have := hB x t (h.pair h' hb) (by omega)
    omega
  intro b hb x t h h' ht
  obtain ⟨j,hj,hu,hp⟩ := ordinary_pair h h' hb
  have := hB x j hp (by omega)
  omega

end CollatzAlphabet.Digits
