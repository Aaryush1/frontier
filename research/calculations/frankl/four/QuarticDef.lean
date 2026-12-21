import GraphQuartic

/-!
# Charges for unions of sets with at most four points

A generating family G is viewed through the points whose nonempty
incidence columns are maximal. We call their representatives P. Other
points in a generator are subordinate to some point of P in that generator.
-/
namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n]

/-- Conditions after deleting repeated columns and assuming strict rarity. -/
structure Setup (A G : Finset (Finset n)) (P : Finset n) (h : n → n) : Prop where
  uc : IsUnionClosed A
  gen : Generates A G
  rare : Rare A
  small : ∀ x ∈ G, x.card ≤ 4
  pne : P.Nonempty
  psub : P ⊆ Active A
  maximal : ∀ p ∈ P, ∀ q, (∀ x ∈ G, p ∈ x → q ∈ x) → q = p
  dom : ∀ u ∈ Active A, h u ∈ P ∧ ∀ s ∈ A, u ∈ s → h u ∈ s
  triple : ∀ s ∈ A, s.Nonempty → 3 ≤ (s ∩ P).card

def Light (G : Finset (Finset n)) (p : n) : Prop :=
  ∃ x ∈ G, ∃ y ∈ G, x.card = 4 ∧ y.card = 4 ∧ x ∩ y = {p} ∧
    G.filter (p ∈ ·) = {x,y}

def Lights (G : Finset (Finset n)) (P : Finset n) :=
  P.filter (Light G)

/-- A small selection of supports at p with p deleted. -/
structure Petals (G : Finset (Finset n)) (p : n) (S : Finset (Finset n)) : Prop where
  support : ∀ e ∈ S, p ∉ e ∧ insert p e ∈ G
  size : ∀ e ∈ S, 2 ≤ e.card ∧ e.card ≤ 3
  anti : ∀ e ∈ S, ∀ f ∈ S, e ⊆ f → e = f
  common : ∀ q, ∃ e ∈ S, q ∉ e
  shape : (S.card = 2 ∧ ∃ e ∈ S, e.card = 2) ∨ S.card = 3 ∨
    (S.card = 4 ∧ ∃ v : Finset n, v.card = 4 ∧ S = v.powersetCard 3)

def Refined (S : Finset (Finset n)) : Prop :=
  S.card = 3 → ∀ e ∈ S, ∀ f ∈ S, e.card = 2 → (e ∩ f).Nonempty

def weight (G : Finset (Finset n)) (P : Finset n) (p : n) : ℚ :=
  if p ∈ P then (if Light G p then 2/3 else 1)
  else if FranklQuartic.Shared G p then 3/5 else 0

def senders (A : Finset (Finset n)) (t B : Finset n) : Finset n :=
  (FranklTransversal.Group A t B).image Sigma.fst

def charge (A : Finset (Finset n)) (w : n → Finset n → Finset n → ℚ)
    (t : Finset n) (p : n) : ℚ :=
  ∑ s ∈ Inputs A p t, w p s t

def net (A : Finset (Finset n)) (W : n → ℚ) (w : n → Finset n → Finset n → ℚ)
    (t B : Finset n) : ℚ :=
  (∑ p ∈ senders A t B, charge A w t p) - ∑ p ∈ B ∩ Locks A t, W p

/-- Number of potentially chargeable codes at a subordinate sender,
averaged over two distinct supports when the block has size four. -/
def subCap (b a : ℕ) : ℕ :=
  if a = 1 then (if b = 4 then 5 else 2^(b-1)-1)
  else if b = 4 ∧ a = 2 then 3 else 2^(b-a)

/-- b is the block size, a the number of senders. d,r count the
subordinate points in the block and among the senders respectively. -/
def highCap (b a d r : ℕ) : ℚ :=
  if a = 1 then (b : ℚ) - 1 - (2/5) * d
  else ((b : ℚ) - (2/5) * d - (3/5) * r * subCap b a) / ((a : ℚ) - r)

/-- The separate bounds used for each type of sender. -/
structure Upper (A G : Finset (Finset n)) (P : Finset n)
    (w : n → Finset n → Finset n → ℚ) : Prop where
  light : ∀ t ∈ A, ∀ B ∈ Blocks A t, ∀ p ∈ senders A t B, p ∈ Lights G P →
    charge A w t p ≤ (1/3) * (Inputs A p t).card
  heavy : ∀ t ∈ A, ∀ B ∈ Blocks A t, ∀ p ∈ senders A t B, p ∈ P → ¬ Light G p →
    charge A w t p ≤ min ((Inputs A p t).card : ℚ)
      (highCap B.card (senders A t B).card (B \ P).card (senders A t B \ P).card)
  sub : ∀ t ∈ A, ∀ B ∈ Blocks A t, ∀ p ∈ senders A t B, p ∉ P →
    charge A w t p ≤ weight G P p *
      min ((Inputs A p t).card : ℚ) (subCap B.card (senders A t B).card : ℚ)

end
end FranklFour
