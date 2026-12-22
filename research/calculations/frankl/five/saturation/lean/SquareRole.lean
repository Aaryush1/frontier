import FiveFrame
import SquareDef
import SquareBoard

/-!
# Matching arithmetic tiles to labeled generators
-/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
open FranklQuartic (Shared)
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u : ℕ}

structure Match (v : Tile) (G : Finset (Finset n)) (P x : Finset n)
    (h : n → n) (f : n → ℕ) : Prop where
  lab : Label v.s x (x \ P) h f
  short : v.short = code f (x ∩ shorts G P)
  own : v.own = code f (priv G x)

lemma Match.low (m : Match v G P x h f) (px : p ∈ x) : f p < v.s.k ↔ p ∉ P := by
  rw [←m.lab.sub _ px,mem_sdiff,and_iff_right px]

lemma Match.fast (m : Match v G P x h f) (px : p ∈ x) :
    v.short.testBit (f p) = true ↔ Short G P p := by
  rw [m.short,m.lab.inj.at_point inter_subset_left px,mem_inter,and_iff_right px,mem_shorts]

lemma Match.private_bit (m : Match v G P x h f) (px : p ∈ x) :
    v.own.testBit (f p) = true ↔ ¬Shared G p := by
  rw [m.own,priv,m.lab.inj.at_point (filter_subset _ _) px,mem_filter,and_iff_right px]

lemma Match.price_eq (m : Match v G P x h f) (px : p ∈ x) :
    ((120 * v.price (f p) : ℕ) : ℚ) = price G P p := by
  simp only [Tile.price,Tile.maxp,m.low px,m.fast px,m.private_bit px,price]
  split_ifs <;> norm_num

lemma Match.toll_eq (m : Match v G P x h f) (px : p ∈ x) :
    ((120 * v.toll (f p) : ℕ) : ℚ) = toll G P p := by
  simp only [Tile.toll,m.low px,m.fast px,m.private_bit px,toll]
  split_ifs <;> norm_num

lemma Match.mark_eq (m : Match v G P x h f) (px : p ∈ x) :
    ((120 * v.mark (f p) : ℕ) : ℚ) = bonus G P p := by
  simp only [Tile.mark,m.low px,m.fast px,m.private_bit px,bonus]
  split_ifs <;> norm_num

lemma Match.mult_eq (m : Match v G P x h f) (px : p ∈ x) :
    v.mult (f p) = limit P p := by
  simp only [Tile.mult,m.low px,limit]
  split_ifs <;> rfl

lemma Match.top_eq (m : Match v G P x h f) (px : p ∈ x) :
    (v.top (f p) : ℚ) = (limit P p : ℚ) * toll G P p := by
  rw [Tile.top,Nat.cast_mul,m.toll_eq px,m.mult_eq px,mul_comm]

def usable (G : Finset (Finset n)) (P : Finset n) (h : n → n) (p : n) : Prop :=
  if p ∈ P then Short G P p else Short G P (h p)

lemma Match.usable_eq (m : Match v G P x h f) (c : Base A G P h) (gx : x ∈ G)
    (px : p ∈ x) : v.usable (f p) = true ↔ usable G P h p := by
  rw [Tile.usable,usable]
  by_cases hp : p ∈ P
  · rw [if_neg (mt (m.low px).mp (not_not.mpr hp)),if_pos hp,m.fast px]
  rw [if_pos ((m.low px).mpr hp),if_neg hp,←m.lab.dom _ (mem_sdiff.mpr ⟨px,hp⟩)]
  exact m.fast (mem_inter.mp (c.point_dom gx px)).1

lemma short_usable (c : Base A G P h) (gz : z ∈ G) (cz : (z ∩ P).card = 3) (pz : p ∈ z) :
    usable G P h p := by
  rw [usable]
  split
  · exact ⟨‹p ∈ P›,z,gz,pz,cz⟩
  obtain ⟨hz,hp⟩ := mem_inter.mp (c.point_dom gz pz)
  exact ⟨hp,z,gz,hz,cz⟩

lemma Match.fits (m : Match v G P x h f) (c : Base A G P h) (gx : x ∈ G)
    (gz : z ∈ G) (cz : (z ∩ P).card = 3) (yx : y ⊆ x) (yz : y ⊆ z) :
    v.fits (code f y) = true := by
  rw [Tile.fits,Bool.and_eq_true,allIdx_iff,decide_eq_true_eq]
  constructor
  · intro i hi
    obtain ⟨r,rx,rfl⟩ := m.lab.onto (mem_range.mp hi)
    rw [Bool.or_eq_true,Bool.not_eq_true',m.usable_eq c gx rx]
    by_cases hr : (code f y).testBit (f r) = true
    · exact .inr (short_usable c gz cz (yz ((m.lab.inj.at_point yx rx).mp hr)))
    exact .inl (Bool.eq_false_iff.mpr hr)
  rw [m.short,←m.lab.inj.inter yx inter_subset_left,
    m.lab.count (inter_subset_left.trans yx)]
  refine (card_le_card ?_).trans cz.le
  exact inter_subset_inter yz (inter_subset_right.trans (filter_subset _ _))

end
end FranklSquare
#print axioms FranklSquare.Match.fits
