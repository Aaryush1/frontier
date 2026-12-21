import QuarticDef

/-!
# The heavy-pivot price interface

The Option value none encodes domination by the pivot itself.
All comparisons use the selected petals with their pivot erased.
-/
namespace FranklFour.High
open Finset
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n]

def ground (S : Finset (Finset n)) := S.biUnion id

/-- The restrictions on a subordinate appearing in one of the petals. -/
def Marked (S : Finset (Finset n)) (U : Finset n) (h : n → Option n) :=
  ∀ x ∈ U, ∀ e ∈ S, x ∈ e →
    e.card = 3 ∧ (e ∩ U).card = 1 ∧ ∀ z, h x = some z → z ∈ e ∧ z ≠ x

/-- A possible trace of an unavailable input on the star. -/
def Eligible (S : Finset (Finset n)) (U : Finset n) (h : n → Option n) (s : Finset n) :=
  s ⊆ ground S ∧ (∀ e ∈ S, ¬e ⊆ s) ∧ (∀ x ∈ U, x ∈ s → ∃ z ∈ s, h x = some z)

/-- Upper bound on the amount arriving at the output trace y from these codes. -/
def load (S : Finset (Finset n)) (W : Finset n → Finset n → ℚ) (y T Q : Finset n) :=
  ∑ R ∈ T.powerset.filter (fun R ↦ R.Nonempty ∧ Q ⊆ R),
    ∑ e ∈ S.filter (fun e ↦ R ⊆ e), W (y \ R) e

structure Prices (S : Finset (Finset n)) (U : Finset n) (h : n → Option n)
    (W : Finset n → Finset n → ℚ) : Prop where
  nonneg : ∀ s, ∀ e ∈ S, 0 ≤ W s e
  total : ∀ s, (∑ e ∈ S, W s e) ≤ 1
  pay : ∀ s, Eligible S U h s → (∑ e ∈ S, W s e) = 1
  bound : ∀ y T Q, y ⊆ ground S → T ⊆ y → T.card ≤ 3 → (T ∩ U).card ≤ 1 → Q ⊆ T →
    (∀ e ∈ S, e ⊆ y → T ⊆ e) → (∀ x ∈ T ∩ U, h x = none → x ∈ Q) →
    load S W y T Q ≤ highCap (T.card+1) (Q.card+1) (T ∩ U).card (Q ∩ U).card

abbrev Point := Fin 9
abbrev Cell := Finset Point

/-- Canonical representatives of all refined shapes. Bit i of a mask denotes point i. -/
def concrete (S : Finset Cell) : Prop :=
  S = {{0,1}, {2,3}} ∨
  S = {{0,1}, {2,3,4}} ∨
  S = {{0,1}, {0,2}, {1,2}} ∨
  S = {{0,1}, {0,2}, {1,2,3}} ∨
  S = {{0,1}, {0,2,3}, {1,4,5}} ∨
  S = {{0,1}, {0,2,3}, {1,2,4}} ∨
  S = {{0,1}, {0,2,3}, {1,2,3}} ∨
  S = {{0,1,2}, {3,4,5}, {6,7,8}} ∨
  S = {{1,2,3}, {0,4,5}, {0,6,7}} ∨
  S = {{2,3,4}, {0,1,5}, {0,1,6}} ∨
  S = {{0,2,3}, {1,4,5}, {0,1,6}} ∨
  S = {{0,3,4}, {1,2,5}, {0,1,2}} ∨
  S = {{0,1,3}, {0,2,4}, {1,2,5}} ∨
  S = {{0,1,4}, {0,2,3}, {1,2,3}} ∨
  S = {{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}}

end
end FranklFour.High
