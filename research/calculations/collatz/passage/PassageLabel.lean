import TwinIntervals
/-!
# Labels advancing by one on the Collatz graph

Both clocks send 2x to x and 2x+1 to px+q. The parameters are
(p,q)=(3,2) on the shortcut clock and (6,4) on the ordinary one.
A label on a start above M is the label of its successor with
one time unit added. The shift need only be injective.
-/
open CollatzConjecture
namespace CollatzVisits.Passage
noncomputable section

def clock (F : ℕ → ℕ) (p : ℕ) : Prop :=
  (F = T ∧ p = 3) ∨ (F = collatzStep ∧ p = 6)

def pivot (p : ℕ) : ℕ := 2*(p/3)

structure Label {α : Type*} (F : ℕ → ℕ) (M : ℕ) (S : α → α) (l : ℕ → α) : Prop where
  inj : Function.Injective S
  step : ∀ x, M < x → l x = S (l (F x))

variable {α : Type*} {F : ℕ → ℕ} {p M x y n : ℕ} {S : α → α} {l : ℕ → α}

lemma clock.bound (h : clock F p) : 2 ≤ p ∧ p ≤ 6 ∧ pivot p < p := by
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide

lemma clock.kind (h : clock F p) : F = T ∨ F = collatzStep := by
  rcases h with ⟨h,_⟩ | ⟨h,_⟩
  · exact Or.inl h
  exact Or.inr h

lemma clock.even (h : clock F p) (x : ℕ) : F (2*x) = x := by
  have he : Even (2*x) := ⟨x,by omega⟩
  rcases h.kind with rfl | rfl
  · rw [T,if_pos he];omega
  rw [collatzStep,if_pos he];omega

lemma clock.odd (h : clock F p) (x : ℕ) : F (2*x+1) = p*x+pivot p := by
  have he : ¬ Even (2*x+1) := by rw [Nat.even_iff];omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [T,if_neg he,show pivot 3=2 by decide];omega
  rw [collatzStep,if_neg he,show pivot 6=4 by decide];omega

lemma clock.floor (h : clock F p) (x : ℕ) : x ≤ 2*F x := by
  rcases h.kind with rfl | rfl
  · by_cases he : Even x
    · exact (peel_even he).ge
    have := peel_odd he
    omega
  by_cases he : Even x
  · rw [collatzStep,if_pos he]
    rw [Nat.even_iff] at he
    omega
  rw [collatzStep,if_neg he]
  omega

lemma Label.follow (hl : Label F M S l) (hf : clock F p) (hx : 2^n*(M+1) ≤ x) :
    l x = S^[n] (l (F^[n] x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',mul_assoc] at hx
    have hp : M+1 ≤ 2^n*(M+1) :=
      le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ (by decide))
    have hs : 2^n*(M+1) ≤ F x := by have := hf.floor x;omega
    rw [hl.step x (by omega),Function.iterate_succ_apply F,
      Function.iterate_succ_apply' S,ih hs]

lemma Label.merge (hl : Label F M S l) (hf : clock F p)
    (hx : 2^n*(M+1) ≤ x) (hy : 2^n*(M+1) ≤ y) (he : F^[n] x = F^[n] y) :
    l x = l y := by rw [hl.follow hf hx,hl.follow hf hy,he]

lemma Label.double (hl : Label F M S l) (hf : clock F p) (hx : M < x) :
    l (2*x) = S (l x) := by rw [hl.step _ (by omega),hf.even]

lemma Label.odd (hl : Label F M S l) (hf : clock F p) (hx : M < x)
    (he : l (2*x) = l (2*x+1)) : l (p*x+pivot p) = l x := by
  apply hl.inj
  rw [← hl.double hf hx,he,hl.step _ (by omega : M < 2*x+1),hf.odd]

end
end CollatzVisits.Passage
