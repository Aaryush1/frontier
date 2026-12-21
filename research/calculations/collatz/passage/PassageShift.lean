import PassageLaw
import PassageEntry
/-!
# Joint shift invariance on harmonic shells

The law of a label on [X,pX), with weights 1/x, is close in total variation
to its one-step shift. For first passages, this keeps the entrance point
fixed while increasing the time by one. Infinite misses remain unchanged.
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

variable {p X : ℕ}

lemma rotate (f : ℕ → ℝ) (hp : 2 ≤ p) :
    H true f (2*X) (2*(p*X)) - H true f X (p*X) =
    H true f (p*X) (p*(2*X)) - H true f X (2*X) := by
  have h : 2*X ≤ p*X := Nat.mul_le_mul_right X hp
  rw [mul_left_comm p 2 X]
  linarith [H_add f (by omega : X ≤ 2*X) (by omega : 2*X ≤ 2*(p*X)),
    H_add f (by omega : X ≤ p*X) (by omega : p*X ≤ 2*(p*X))]

theorem label_shift (α : Type*) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n X : ℕ} {S : α → α} {l : ℕ → α} {g : α → ℝ},
    Label F M S l → clock F p → Test g → 2^n*(M+1) ≤ X →
    √((n:ℝ)+1) * |H true (g ∘ l) X (p*X) - H true (g ∘ S ∘ l) X (p*X)| ≤ C := by
  obtain ⟨C,hC,hb⟩ := dilation α
  refine ⟨2*C,by linarith,fun {F} {p M n X} {S} {l} {g} hl hf hg hx => ?_⟩
  have hlo := Nat.mul_le_mul_right X hf.bound.1
  have hhi := Nat.mul_le_mul_right X hf.bound.2.1
  have h₂ := hb hl hf (Or.inl ⟨rfl,rfl⟩) hg hx (by omega : X ≤ p*X) hhi true
  have hp := hb hl hf (Or.inr ⟨rfl,rfl⟩) hg hx (by omega : X ≤ 2*X) (by omega) true
  rw [show g ∘ id ∘ l = g ∘ l by rfl,← rotate _ hf.bound.1,abs_sub_comm] at hp
  apply le_trans (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (H true (g ∘ l) (2*X) (2*(p*X))) _) (sqrt_nonneg _))
  rw [mul_add]
  linarith

theorem label_shifts (α : Type*) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n X : ℕ} {S : α → α} {l : ℕ → α} {g : α → ℝ},
    Label F M S l → clock F p → Test g → 2^n*(M+1) ≤ X → ∀ k : ℕ,
    √((n:ℝ)+1) * |H true (g ∘ l) X (p*X) - H true (g ∘ S^[k] ∘ l) X (p*X)| ≤ C*k := by
  obtain ⟨C,hC,hb⟩ := label_shift α
  refine ⟨C,hC,fun {F} {p M n X} {S} {l} {g} hl hf hg hx k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hb hl hf (hg.pre (S^[k])) hx
    rw [Function.iterate_succ]
    apply le_trans (mul_le_mul_of_nonneg_left
      (abs_sub_le _ (H true (g ∘ S^[k] ∘ l) X (p*X)) _) (sqrt_nonneg _))
    rw [mul_add,Nat.cast_succ,mul_add,mul_one]
    exact add_le_add ih h

theorem marked_shifts : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {F : ℕ → ℕ} {p M n X : ℕ} {A : Set ℕ} {g : Entry → ℝ},
    clock F p → A ⊆ Set.Iic M → Test g → 2^n*(M+1) ≤ X → ∀ k : ℕ,
    √((n:ℝ)+1) *
      |H true (g ∘ entry F A) X (p*X) - H true (g ∘ shift^[k] ∘ entry F A) X (p*X)| ≤ C*k := by
  obtain ⟨C,hC,hb⟩ := label_shifts Entry
  exact ⟨C,hC,fun hf ha => hb (entry_label _ ha) hf⟩

end
end CollatzVisits.Passage
