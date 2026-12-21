import Alphabet

/-!
# Affine parity laws on both Collatz clocks

A word repeated back-to-back has equal input and endpoint parity. On
the ordinary clock this ensures the number of multiplications by 3 is
at most the number of halvings, including at a possible odd endpoint.
-/

namespace AffineGap
open CollatzVisits CollatzConjecture

def Trace (f : ℕ → ℕ) (x i : ℕ) := decide (Even (f^[i] x))

def Law (f : ℕ → ℕ) : Prop :=
  ∀ x l : ℕ, ∃ a b c : ℕ, l ≤ a+b ∧ a ≤ l ∧ b ≤ l ∧ c ≤ 3^l ∧
    ((Even x ↔ Even (f^[l] x)) → b ≤ a) ∧
    ∀ y : ℕ, (∀ i < l, Even (f^[i] y) ↔ Even (f^[i] x)) →
      2^a * f^[l] y = 3^b * y + c

lemma shortcut_law : Law T := by
  intro x l
  obtain ⟨b,c,hb,hc,he⟩ := CollatzPieces.affine x l
  exact ⟨l,b,c,Nat.le_add_right _ _,le_rfl,hb,hc,fun _ ↦ hb,he⟩

private def flag (x : ℕ) := if Even x then 1 else 0

private lemma ordinary_affine (x l : ℕ) :
    ∃ a b c : ℕ, a+b=l ∧ c ≤ 3^l ∧ b+flag x ≤ a+flag (collatzStep^[l] x) ∧
    ∀ y : ℕ, (∀ i < l, Even (collatzStep^[i] y) ↔ Even (collatzStep^[i] x)) →
      2^a * collatzStep^[l] y = 3^b * y + c := by
  induction l generalizing x with
  | zero => exact ⟨0,0,0,by simp⟩
  | succ l ih =>
    obtain ⟨a,b,c,hl,hc,hb,he⟩ := ih (collatzStep x)
    have tail (y : ℕ) (h : ∀ i < l+1, Even (collatzStep^[i] y) ↔ Even (collatzStep^[i] x)) :
        2^a * collatzStep^[l] (collatzStep y) = 3^b * collatzStep y + c :=
      he _ (fun i hi ↦ h (i+1) (Nat.succ_lt_succ hi))
    rw [Function.iterate_succ_apply]
    by_cases hx : Even x
    · have hfx : flag x = 1 := if_pos hx
      refine ⟨a+1,b,2*c,by omega,by rw [pow_succ];omega,by omega,?_⟩
      intro y h
      have hy : Even y := (h 0 (by omega)).mpr hx
      have hs : 2*collatzStep y = y := by
        rw [collatzStep,if_pos hy]
        rw [Nat.even_iff] at hy
        omega
      rw [Function.iterate_succ_apply,pow_succ',mul_assoc,tail y h]
      rw [mul_add,mul_left_comm 2 (3^b),hs]
    have hfx : flag x = 0 := if_neg hx
    have hos : flag (collatzStep x) = 1 := by
      apply if_pos
      rw [collatzStep,if_neg hx,Nat.even_iff]
      rw [Nat.even_iff] at hx
      omega
    have hble : (3:ℕ)^b ≤ 3^l := Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨a,b+1,c+3^b,by omega,by rw [pow_succ];omega,by omega,?_⟩
    intro y h
    have hy : ¬Even y := fun hh ↦ hx ((h 0 (by omega)).mp hh)
    rw [Function.iterate_succ_apply,tail y h,collatzStep,if_neg hy,pow_succ]
    ring

lemma ordinary_law : Law collatzStep := by
  intro x l
  obtain ⟨a,b,c,hl,hc,hb,he⟩ := ordinary_affine x l
  refine ⟨a,b,c,hl.ge,by omega,by omega,hc,?_,he⟩
  intro hs
  have hf : flag x = flag (collatzStep^[l] x) := by simp only [flag,hs]
  omega

end AffineGap
