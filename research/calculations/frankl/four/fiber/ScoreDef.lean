import GraphTransversal

/-!
# A local score on a four-element generating set

The sets l, u, h give light points, the possible subordinate and its
designated dominator. A nonempty u with empty h means the subordinate
is private. All other points are heavy.
-/

namespace FranklFiber
open Finset UnionClosed FranklTransversal
open scoped Classical
noncomputable section

variable {n : Type*} [DecidableEq n]

def roots (x : Finset n) (F : Finset (Finset n)) :=
  x.filter fun p ↦ ∀ s ∈ F, s ≠ x → p ∉ s

def losses (x : Finset n) (F : Finset (Finset n)) :=
  x.filter fun p ↦ ∃ s ∈ F, p ∉ s

def deficit (F : Finset (Finset n)) (p : n) : ℚ := #(F.filter (Unavailable F p))
def locks (F : Finset (Finset n)) (p : n) : ℚ := #(F.filter (Locked F p))
def toggles (F : Finset (Finset n)) (p : n) : ℚ :=
  #(F.filter fun s ↦ p ∉ s ∧ insert p s ∈ F)

def price (l u h : Finset n) (p : n) : ℚ :=
  if p ∈ l then 2/3 else if p ∈ u then (if h = ∅ then 0 else 3/5) else 1

def flag (s : Finset n) (p : n) : ℚ := if p ∈ s then 1 else 0
def top (x : Finset n) (F : Finset (Finset n)) (p : n) : ℚ :=
  if x.erase p ∈ F then 1 else 0

def capN (b a : ℕ) : ℚ := if b=4 ∧ a=2 then 3 else 2^(b-a)

def heavyCap (B R u : Finset n) : ℚ :=
  let d : ℚ := if (B ∩ u).Nonempty then 1 else 0
  let r : ℚ := if (R ∩ u).Nonempty then 1 else 0
  if #R=1 then (#B:ℚ)-1-2/5*d
  else ((#B:ℚ) - 2/5*d - 3/5*r*capN #B #R) / ((#R:ℚ)-r)

def subCap (a : ℕ) : ℚ := if a=1 then 5 else if a=2 then 3 else if a=3 then 2 else 1

def charge (l u h B R : Finset n) (p : n) (D : ℚ) : ℚ :=
  if p ∈ l then D/3
  else if p ∈ u then (if h = ∅ then 0 else 3/5 * min D (subCap #R))
  else min D (heavyCap B R u)

def enabled (l B R : Finset n) : Prop :=
  R.Nonempty ∧ (B ∩ l).Nonempty ∧ 2 ≤ #B

def balance (x : Finset n) (F : Finset (Finset n)) (l u h : Finset n) : ℚ :=
  let B := losses x F
  let R := roots x F
  if enabled l B R then
    (∑ p ∈ R, charge l u h B R p (deficit F p)) -
      ∑ p ∈ B, if x.erase p ∈ F then 0 else price l u h p
  else 0

/-- Numerators at denominator 240. -/
def lightNum (k z : ℕ) : ℕ :=
  if z=0 then if k=1 then 10 else if k=3 then 45 else if k=4 then 30 else 0 else 0

def heavyNum (k z g : ℕ) : ℕ :=
  if z=0 then if k=1 then 30 else if k=2 then 45 else 0
  else if g=0 then 0 else if k=1 then 45 else 90

def coeff (l u h : Finset n) (p : n) : ℚ :=
  if p ∈ l then (lightNum #l #u : ℚ)/240
  else if p ∈ u then 0 else (heavyNum #l #u #h : ℚ)/240

def adjustment (x : Finset n) (F : Finset (Finset n)) (l u h : Finset n) : ℚ :=
  (∑ p ∈ x, coeff l u h p * (deficit F p - locks F p)) +
  3/4 * ∑ p ∈ l, ((1 + flag (roots x F) p)*top x F p - toggles F p)

structure Valid (x : Finset n) (F : Finset (Finset n)) (l u h : Finset n) : Prop where
  four : #x = 4
  top : x ∈ F
  sub : ∀ s ∈ F, s ⊆ x
  uc : IsUnionClosed F
  lights : l ⊆ x
  has_light : l.Nonempty
  subordinate : u ⊆ x
  guard : h ⊆ x
  ul : Disjoint u l
  hl : Disjoint h l
  hu : Disjoint h u
  ucard : #u ≤ 1
  hcard : #h ≤ #u
  priv : h = ∅ → ∀ p ∈ u, ∀ s ∈ F, p ∈ s → s = x
  dominated : ∀ p ∈ u, ∀ s ∈ F, p ∈ s → h ⊆ s
  free : ∀ p ∈ l, p ∉ roots x F → ∀ s ∈ F, insert p s ∈ F

theorem coeff_nonneg (l u h : Finset n) (p : n) : 0 ≤ coeff l u h p := by
  unfold coeff
  split_ifs <;> positivity

end
end FranklFiber
