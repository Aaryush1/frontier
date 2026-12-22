import SquareBase

/-!
# Prices and credits at multiplicity five

All the rational quantities here are scaled by 120. A maximal point is
short if some supporting generator has just three maximal points.
-/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive
open FranklQuartic (Shared)
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
  {P x y t s : Finset n} {h : n → n} {p q : n}

def Short (G : Finset (Finset n)) (P : Finset n) (p : n) : Prop :=
  p ∈ P ∧ ∃ z ∈ G, p ∈ z ∧ (z ∩ P).card = 3

def shorts (G : Finset (Finset n)) (P : Finset n) := P.filter (Short G P)
lemma mem_shorts : p ∈ shorts G P ↔ Short G P p :=
  mem_filter.trans (and_iff_right_of_imp fun e => e.1)

def price (G : Finset (Finset n)) (P : Finset n) (p : n) : ℚ :=
  if p ∈ P then (if Short G P p then 4080 else 3240)
  else if Shared G p then 240 else 0

def toll (G : Finset (Finset n)) (P : Finset n) (p : n) : ℚ :=
  if p ∈ P then (if Short G P p then 1560 else 2160)
  else if Shared G p then 720 else 0

def bonus (G : Finset (Finset n)) (P : Finset n) (p : n) : ℚ :=
  if p ∈ P then (if Short G P p then 960 else 1080)
  else if Shared G p then 240 else 0

def limit (P : Finset n) (p : n) : ℕ := if p ∈ P then 5 else 4

lemma price_nonneg (G : Finset (Finset n)) (P : Finset n) (p : n) :
    0 ≤ price G P p := by unfold price; split_ifs <;> norm_num

lemma bonus_nonneg (G : Finset (Finset n)) (P : Finset n) (p : n) :
    0 ≤ bonus G P p := by unfold bonus; split_ifs <;> norm_num

lemma toll_nonneg (G : Finset (Finset n)) (P : Finset n) (p : n) :
    0 ≤ toll G P p := by unfold toll; split_ifs <;> norm_num

lemma Base.multiplicity (c : Base A G P h) (p : n) : (col G p).card ≤ limit P p := by
  by_cases hp : p ∈ P
  · rw [limit,if_pos hp]
    exact c.mult p
  rw [limit,if_neg hp]
  by_cases e : (col G p).Nonempty
  · obtain ⟨z,hz⟩ := e
    obtain ⟨gz,pz⟩ := mem_filter.mp hz
    exact c.sub_four (act_of_point (c.gen.1 gz) pz) hp
  rw [not_nonempty_iff_eq_empty.mp e,card_empty]
  decide

structure Flow (A G : Finset (Finset n)) (P : Finset n)
    (w : n → Finset n → Finset n → ℚ) : Prop where
  outgoing : ∀ p ∈ Active A, ∀ s ∈ A, Unavailable A p s →
    price G P p ≤ ∑ t ∈ A.filter (Extends A s p), w p s t
  high : ∀ p ∈ P, ¬Short G P p → ∀ s t, w p s t = 1620
  short : ∀ p, Short G P p → ∃ z ∈ G, (z ∩ P).card = 3 ∧
    ∀ s t, w p s t = 1560 + if t ⊆ s ∪ z then 960 else 0
  minor : ∀ t ∈ A, ∀ B ∈ Blocks A t, ∀ p ∈ senders A t B, p ∉ P →
    charge A w t p ≤ price G P p / 2 *
      ((Inputs A p t).card +
        if B.card = 5 then (min (Inputs A p t).card
          (FranklFour.Minor.cap 4 (senders A t B).card) : ℕ)
        else (Inputs A p t).card)

def Source (A : Finset (Finset n)) (t : Finset n) (p : n) : Prop :=
  (Inputs A p t).Nonempty ∨ t.erase p ∈ A

def Marked (A G : Finset (Finset n)) (x t : Finset n) : Prop :=
  ∀ p ∈ x, Seen A x t p → Source A t p → 2 ≤ (fans A G t p).card

def Token (A G : Finset (Finset n)) (t : Finset n) (p : n) : Prop :=
  ∃ z ∈ G, p ∈ z ∧ z ⊆ t ∧ ¬Seen A z t p ∧ Marked A G z t

def raw (A G : Finset (Finset n)) (P : Finset n) (w : n → Finset n → Finset n → ℚ)
    (t : Finset n) (p : n) : ℚ :=
  charge A w t p - (if Locked A p t then price G P p else 0)
    + (limit P p : ℚ) * toll G P p * cellCost A p t

def rebate (A G : Finset (Finset n)) (P : Finset n) (t : Finset n) (p : n) : ℚ :=
  if Token A G t p then bonus G P p else 0

def share (A G : Finset (Finset n)) (P : Finset n) (w : n → Finset n → Finset n → ℚ)
    (x t : Finset n) (p : n) : ℚ :=
  if Seen A x t p then (raw A G P w t p - rebate A G P t p) / (fans A G t p).card else 0

def gift (A G : Finset (Finset n)) (P : Finset n) (x t : Finset n) (p : n) : ℚ :=
  if Marked A G x t ∧ ¬Seen A x t p then bonus G P p else 0

def piece (A G : Finset (Finset n)) (P : Finset n) (w : n → Finset n → Finset n → ℚ)
    (α : Finset n → n → ℚ) (x t : Finset n) (p : n) : ℚ :=
  (share A G P w x t p + gift A G P x t p) + α x p * excess A x t p - toll G P p * edges A x t p

end
end FranklSquare
#print axioms FranklSquare.Base.multiplicity
