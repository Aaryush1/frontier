import FiveRows

/-!
# Labels on a generator and the incidence coefficients

The multiplier of the excess depends on the generator and point,
independently of the output row. Units for the table are 1/60.
-/

namespace FranklFive
open Finset UnionClosed FranklGraph FranklTransversal FranklFour
open FranklQuartic (Shared)
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s u U D : Finset n} {h : n → n} {p q : n}

def priv (G : Finset (Finset n)) (x : Finset n) := x.filter fun p => ¬ Shared G p

def AllLoss (Y : Finset (Finset n)) (p : n) : Prop :=
  ∀ y ∈ Y, y.Nonempty → p ∈ y

def roots (x : Finset n) (Y : Finset (Finset n)) := x.filter (AllLoss Y)
def lost (x : Finset n) (Y : Finset (Finset n)) := x.filter (SeenIn Y)

/-- Generating-cell data needed in the finite inequality. -/
structure Valid (x : Finset n) (Y : Finset (Finset n)) (U D : Finset n) (h : n → n) : Prop where
  small : x.card ≤ 5
  many : 3 ≤ (x \ U).card
  sub : U ⊆ x
  priv : D ⊆ U
  one : D.card ≤ 1
  dom : ∀ p ∈ U, h p ∈ x \ U
  rows : ∀ y ∈ Y, y ⊆ x
  zero : ∅ ∈ Y
  meet : interClosed Y
  rare : D ⊆ roots x Y
  forces : ∀ y ∈ Y, ∀ p ∈ U, h p ∈ y → p ∈ y

lemma Base.valid (c : Base A G P h) (gx : x ∈ G) (ne : x.Nonempty)
    (ht : t ∈ outputs A x) : Valid x (rows A x t) (x \ P) (priv G x) h := by
  have comp : x \ (x \ P) = x ∩ P := by ext p;simp only [mem_sdiff,mem_inter];tauto
  refine ⟨c.small _ gx,comp.symm ▸ c.triple _ (c.gen.1 gx) ne,sdiff_subset,?_,?_,?_,
    fun _ hy => row_sub hy,row_zero ht,row_closed c.uc x t,?_,?_⟩
  · intro p hp
    obtain ⟨px,np⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨px,fun e => np (c.max_shared e)⟩
  · apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨px,np⟩ := mem_filter.mp hp
    obtain ⟨qx,nq⟩ := mem_filter.mp hq
    exact c.private_unique gx px qx np nq
  · intro p hp
    rw [comp]
    exact c.point_dom gx (mem_sdiff.mp hp).1
  · intro p hp
    obtain ⟨px,np⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨px,?_⟩
    intro y hy hy'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    refine mem_sdiff.mpr ⟨(outputs_mem.mp ht).2 px,fun ps => ?_⟩
    rw [c.private_row gx px np hs ps,sdiff_self] at hy'
    exact not_nonempty_empty hy'
  intro y hy p hpx hd
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  have px := (mem_sdiff.mp hpx).1
  have e := (c.dom p (act_of_point (c.gen.1 gx) px)).2
  exact mem_sdiff.mpr ⟨(outputs_mem.mp ht).2 px,fun ps =>
    (mem_sdiff.mp hd).2 (e s (cell_mem.mp hs).1 ps)⟩

/-- Return a table entry for the three roles, ordered ordinary
maximal, subordinate, designated dominator. -/
def coeff (d k j r : ℕ) : ℕ :=
  if k = 0 then (if d = 3 then 1620 else if d = 4 then 780 else 600)
  else if k = 1 then
    if d = 4 then (if r = 1 then 970 else if r = 2 then 910 else 460)
    else (if r = 1 then 150 else if r = 2 then 990 else 600)
  else if j = 1 then (if r = 1 then 207 else if r = 2 then 1314 else 612)
  else (if r = 2 then 1170 else 0)

def alpha (x U D : Finset n) (h : n → n) (p : n) : ℚ :=
  if D = ∅ then (coeff x.card U.card (U.image h).card
    (if p ∈ U then 1 else if p ∈ U.image h then 2 else 0) : ℚ) / 60 else 0

def multiplier (G : Finset (Finset n)) (P : Finset n) (h : n → n) (x : Finset n) :=
  alpha x (x \ P) (priv G x) h

lemma multiplier_nonneg (G : Finset (Finset n)) (P : Finset n) (h : n → n)
    (x : Finset n) (p : n) : 0 ≤ multiplier G P h x p := by
  unfold multiplier alpha
  split <;> positivity

def rate (U D : Finset n) (p : n) : ℚ :=
  if p ∈ U then (if p ∈ D then 0 else 18) else 34

def toll (U : Finset n) (p : n) : ℚ := if p ∈ U then 0 else 26

def vtop (Y : Finset (Finset n)) (p : n) : ℚ := if {p} ∈ Y then 1 else 0

def adj (x : Finset n) (Y : Finset (Finset n)) (U D : Finset n) (h : n → n) (p : n) : ℚ :=
  alpha x U D h p * spread Y p - toll U p * pairs Y p

lemma point_rate (G : Finset (Finset n)) (P : Finset n) (px : p ∈ x) :
    price G P p = rate (x \ P) (priv G x) p := by
  by_cases hp : p ∈ P
  · simp [price,rate,hp]
  by_cases h : Shared G p <;> simp [price,rate,hp,px,priv,h]

lemma point_toll (P : Finset n) (px : p ∈ x) :
    beta P p = toll (x \ P) p := by
  by_cases hp : p ∈ P <;> simp [beta,toll,hp,px]

lemma point_top (px : p ∈ x) (ht : t ∈ outputs A x) :
    cellCost A p t = vtop (rows A x t) p := by
  simp [cellCost,vtop,(outputs_mem.mp ht).2 px,row_top px ht]

lemma point_piece (P : Finset n) (h : n → n) (px : p ∈ x) (ht : t ∈ outputs A x)
    (w : n → Finset n → Finset n → ℚ) :
    piece A G P w (multiplier G P h) x t p =
      share A G P w x t p + adj x (rows A x t) (x \ P) (priv G x) h p := by
  rw [piece,adj,row_pairs px ht,row_spread ((outputs_mem.mp ht).2 px),point_toll P px,
    add_sub_assoc]
  rfl

omit [DecidableEq n] in
lemma point_visible (hn : p ∉ roots x Y) (px : p ∈ x) :
    ∃ y ∈ Y, y.Nonempty ∧ p ∉ y := by
  have h : ¬ AllLoss Y p := fun e => hn (mem_filter.mpr ⟨px,e⟩)
  unfold AllLoss at h
  push Not at h
  exact h

lemma rootless_two (c : Base A G P h) (gx : x ∈ G) (px : p ∈ x) (ht : t ∈ outputs A x)
    (nr : roots x (rows A x t) = ∅)
    (source : (Inputs A p t).Nonempty ∨ t.erase p ∈ A) : 2 ≤ (fans A G t p).card := by
  have hn : p ∉ roots x (rows A x t) := by simp [nr]
  obtain ⟨y,hy,ne,py⟩ := point_visible hn px
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  have ps : p ∈ s := by_contra fun e => py (mem_sdiff.mpr ⟨(outputs_mem.mp ht).2 px,e⟩)
  refine fan_two c gx px (outputs_mem.mp ht).2 source hs ps ?_
  rintro rfl
  exact (sdiff_nonempty.mp ne) Subset.rfl

end
end FranklFive
#print axioms FranklFive.Base.valid
