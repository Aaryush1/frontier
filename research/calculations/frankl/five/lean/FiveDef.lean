import «class».Maximum
import minor.MinorCodes
import cells.Trace

/-!
# Generator size five with multiplicity four

All columns are distinct in `Base`.  A maximal point has no other
point in all its rows, whereas a subordinate has at most three supports.
The row-size bound applies to generators only.
-/

namespace FranklFive
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
open FranklFour (Separate col)
variable {n : Type*} [DecidableEq n]

def SizeBound (G : Finset (Finset n)) (d : ℕ) : Prop :=
  ∀ x ∈ G, x.card ≤ d

def Multiplicity (G : Finset (Finset n)) (r : ℕ) : Prop :=
  ∀ p, (col G p).card ≤ r

structure Base (A G : Finset (Finset n)) (P : Finset n) (h : n → n) : Prop where
  uc : IsUnionClosed A
  gen : Generates A G
  rare : Rare A
  small : SizeBound G 5
  mult : Multiplicity G 4
  sep : Separate A
  pne : P.Nonempty
  psub : P ⊆ Active A
  maximal : ∀ p ∈ P, ∀ q, (∀ x ∈ G, p ∈ x → q ∈ x) → q = p
  dom : ∀ u ∈ Active A, h u ∈ P ∧ ∀ s ∈ A, u ∈ s → h u ∈ s
  triple : ∀ s ∈ A, s.Nonempty → 3 ≤ (s ∩ P).card

noncomputable section
open scoped Classical

/-- Price scaled by 34. -/
def price (G : Finset (Finset n)) (P : Finset n) (p : n) : ℚ :=
  if p ∈ P then 34 else if FranklQuartic.Shared G p then 18 else 0

lemma price_nonneg (G : Finset (Finset n)) (P : Finset n) (p : n) :
    0 ≤ price G P p := by unfold price; split_ifs <;> norm_num

lemma price_max (G : Finset (Finset n)) (P : Finset n) {p : n} (hp : p ∈ P) :
    price G P p = 34 := by simp [price,hp]

lemma price_sub (G : Finset (Finset n)) (P : Finset n) {p : n} (hp : p ∉ P) :
    price G P p = if FranklQuartic.Shared G p then 18 else 0 := by simp [price,hp]

/-- Enough total charge from each row and per-sender upper bounds. -/
structure Flow (A G : Finset (Finset n)) (P : Finset n)
    (w : n → Finset n → Finset n → ℚ) : Prop where
  outgoing : ∀ p ∈ Active A, ∀ s ∈ A, Unavailable A p s →
    price G P p ≤ ∑ t ∈ A.filter (Extends A s p), w p s t
  maximal : ∀ t ∈ A, ∀ B ∈ Blocks A t, ∀ p ∈ FranklFour.senders A t B, p ∈ P →
    FranklFour.charge A w t p ≤ 17 * (Inputs A p t).card
  minor : ∀ t ∈ A, ∀ B ∈ Blocks A t, ∀ p ∈ FranklFour.senders A t B, p ∉ P →
    FranklFour.charge A w t p ≤ price G P p / 2 *
      ((Inputs A p t).card +
        if B.card = 5 then (min (Inputs A p t).card
          (FranklFour.Minor.cap 4 (FranklFour.senders A t B).card) : ℕ)
        else (Inputs A p t).card)

end
end FranklFive
