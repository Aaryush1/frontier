import SquareCell

/-! # The coarse estimates for a price divided between visible supports -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

open FranklQuartic (Shared)

lemma max_net {k z b W a c : ℚ} (lo : 2 ≤ k) (hi : k ≤ 4)
    (hz : z ≤ 2 * b) (hb : a ≤ b) (hw : 2 * a ≤ W)
    (hc : c = W / 4 + a / 2) : (z - W) / k ≤ b - c := by
  apply (div_le_iff₀ (by linarith : 0 < k)).mpr
  by_cases h : 0 ≤ b - c
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left lo h)
    linarith only [hz,hw,hc]
  refine le_trans ?_ (mul_le_mul_of_nonpos_left hi (le_of_not_ge h))
  linarith only [hz,hb,hc]

lemma max_toggle {k z b t : ℚ} (lo : 2 ≤ k) (hz : z ≤ 2 * b)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (test : Prop) [Decidable test] (high : test → 3 ≤ k) :
    (z + t) / k ≤ b + t / 2 - (if test then t / 6 else 0) := by
  apply (div_le_iff₀ (by linarith : 0 < k)).mpr
  split
  · rename_i e
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (high e) (by linarith only [hb,ht]))
    linarith only [hz,hb]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (by linarith only [hb,ht]))
  linarith only [hz]

lemma Match.estimate (m : Match v G P x h f) (px : p ∈ x) (sh : Shared G p) :
    (v.pin (f p) : ℚ) * limit P p = price G P p ∧
    2 * (v.nominal (f p) : ℚ) ≤ price G P p ∧
    (v.pin (f p) : ℚ) + v.cut (f p) = price G P p / 4 + v.nominal (f p) / 2 ∧
    (v.single (f p) : ℚ) + toll G P p = v.pin (f p) + (limit P p : ℚ) * toll G P p / 2 ∧
    ((20 * v.toll (f p) * v.mult (f p) : ℕ) : ℚ) = (limit P p : ℚ) * toll G P p / 6 := by
  simp only [Tile.single,Tile.pin,Tile.nominal,Tile.cut,Tile.toll,Tile.mult,m.low px,
    m.fast px,m.private_bit px,price,toll,limit,sh]
  split_ifs <;> norm_num
  contradiction

lemma bid_nonneg (v : Tile) (l y i : ℕ) : 0 ≤ bid v l y i := by
  rw [bid]
  split <;> positivity

lemma rebate_nonneg (A G : Finset (Finset n)) (P t : Finset n) (p : n) :
    0 ≤ rebate A G P t p := by
  rw [rebate]
  split
  · exact bonus_nonneg _ _ _
  exact le_rfl

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.shared (px : p ∈ x) (nr : roots x (rows A x t) = ∅) : Shared G p := by
  by_contra np
  have e := d.valid.rare (mem_filter.mpr ⟨px,np⟩)
  simp [nr] at e

lemma Cell.fan_high (p : n) : (fans A G t p).card ≤ limit P p :=
  (card_le_card (fans_subset _ _ _ _)).trans (d.base.multiplicity p)

lemma Cell.fan_low (px : p ∈ x) (nr : roots x (rows A x t) = ∅)
    (src : Source A t p) : 2 ≤ (fans A G t p).card :=
  rootless_two d.base d.gx px d.ht nr src

lemma Cell.other (a : View (codes f (rows A x t)) l u) (px : p ∈ x)
    (nr : roots x (rows A x t) = ∅)
    (src : Source A t p) (na : v.alone l u (f p) = false) : 3 ≤ (fans A G t p).card := by
  by_contra! he
  have two := d.fan_low px nr src
  have tr := trial_of_two d.base d.gx px d.ht src (by omega)
  rw [trial_alone d.m.lab d.valid a tr] at na
  contradiction

lemma Cell.nominal (a : View (codes f (rows A x t)) l u)
    (px : p ∈ x) (src : (Inputs A p t).Nonempty) :
    (v.nominal (f p) : ℚ) ≤ ∑ y ∈ Rest (rows A x t), bid v l (code f y) (f p) := by
  obtain ⟨s,hs⟩ := src
  obtain ⟨hy,e⟩ := d.input px hs
  refine le_trans ?_ (single_le_sum (f:=fun y => bid v l (code f y) (f p))
    (fun _ _ => bid_nonneg _ _ _ _) hy)
  have act : eligible l (code f (t \ s)) (f p) = true := by
    have sub := rest_sub d.valid hy
    simp only [eligible,Bool.and_eq_true,bne_iff_ne,d.m.lab.inj.at_point sub px,
      ne_eq,d.m.lab.bit_row px sub]
    exact ⟨⟨e.1,e.2.1⟩,d.m.lab.unblocked d.valid a hy e⟩
  rw [bid,if_pos act,Tile.offer,Nat.cast_add]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

end
end FranklSquare
#print axioms FranklSquare.Cell.nominal
#print axioms FranklSquare.Match.estimate

