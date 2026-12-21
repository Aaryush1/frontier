import TwinBlocks
/-!
# Dyadic lift of a finite collection of Collatz starts

A label (q,j) denotes a state 3^q x+j as a function of the still
unread high bits x. It carries a count q of odd steps. A meeting is
permanent as soon as two labels agree, so keep a finite set of labels.
-/
open Finset
namespace CollatzVisits.Windows
noncomputable section

abbrev Label := ℕ × ℕ
abbrev Family := Finset Label

def value (x : ℕ) (p : Label) := 3^p.1 * x + p.2

def record (n x : ℕ) (p : Label) : Label :=
  (p.1 + odds n (value x p), T^[n] (value x p))

def oddBit (y : ℕ) : ℕ := if Even y then 0 else 1

def child (b : ℕ) (p : Label) : Label :=
  (p.1 + oddBit (value b p), T (value b p))

def advance (b : ℕ) (B : Family) := B.image (child b)

def batch : ℕ → (Family → ℝ) → Family → ℝ
  | 0, F, B => F B
  | n+1, F, B => (batch n F (advance 0 B) + batch n F (advance 1 B)) / 2

@[simp] lemma batch_zero (F : Family → ℝ) (B : Family) : batch 0 F B = F B := rfl

lemma batch_succ (n : ℕ) (F : Family → ℝ) (B : Family) :
    batch (n+1) F B = (batch n F (advance 0 B) + batch n F (advance 1 B)) / 2 := by
  rw [batch]

lemma oddBit_le (y : ℕ) : oddBit y ≤ 1 := by unfold oddBit;split <;> decide

lemma double_even (a b : ℕ) : Even (2*a+b) ↔ Even b := by
  rw [Nat.even_iff,Nat.even_iff];omega

lemma double_step (a b : ℕ) :
    T (2*a+b) = 3^(oddBit b) * a + T b := by
  unfold oddBit
  by_cases h : Even b
  · have h1 := peel_even ((double_even a b).mpr h)
    have := peel_even h
    rw [if_pos h,pow_zero,one_mul]
    omega
  have h1 := peel_odd (mt (double_even a b).mp h)
  have := peel_odd h
  rw [if_neg h,pow_one]
  omega

lemma record_step (n x b : ℕ) (p : Label) :
    record (n+1) (2*x+b) p = record n x (child b p) := by
  have h : value (2*x+b) p = 2*(3^p.1*x) + value b p := by unfold value;ring
  have h1 : T (value (2*x+b) p) = value x (child b p) := by
    rw [h,double_step]
    simp only [value,child,pow_add]
    ring
  have h2 : (if Even (value (2*x+b) p) then 0 else 1) = oddBit (value b p) := by
    simp only [h,double_even,oddBit]
  simp only [record,odds_succ,Function.iterate_succ_apply,h2,h1]
  congr 1
  simp only [child]
  omega

lemma image_step (n x b : ℕ) (B : Family) :
    B.image (record (n+1) (2*x+b)) = (advance b B).image (record n x) := by
  rw [advance,image_image]
  exact image_congr (fun p _ => record_step n x b p)

lemma image_zero (x : ℕ) (B : Family) :
    B.image (record 0 x) = B.image (fun p => (p.1,value x p)) := by
  apply image_congr
  intro p _
  simp [record]

lemma image_zero_card (x : ℕ) (B : Family) : (B.image (record 0 x)).card = B.card := by
  rw [image_zero]
  apply card_image_of_injective
  rintro ⟨q,a⟩ ⟨s,b⟩ h
  simp only [value,Prod.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  simp [Nat.add_left_cancel h]

end
end CollatzVisits.Windows
