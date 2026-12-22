import SquareRow
import SquarePrices

/-! # Coarse estimates at a top toggle and a visible lock -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

def offers (v : Tile) (f : n → ℕ) (Y : Finset (Finset n)) (l : ℕ) (p : n) : ℚ :=
  ∑ y ∈ Rest Y, bid v l (code f y) (f p)

def third (v : Tile) (l u i : ℕ) : ℚ :=
  if v.alone l u i = false then ((20 * v.toll i * v.mult i : ℕ) : ℚ) else 0

lemma offers_nonneg (v : Tile) (f : n → ℕ) (Y : Finset (Finset n)) (l : ℕ) (p : n) :
    0 ≤ offers v f Y l p := sum_nonneg fun _ _ => bid_nonneg _ _ _ _

lemma third_nonneg (v : Tile) (l u i : ℕ) : 0 ≤ third v l u i := by
  rw [third]; split <;> positivity

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.at_top (a : View (codes f (rows A x t)) l u)
    (px : p ∈ x) (nr : roots x (rows A x t) = ∅) (he : t.erase p ∈ A) :
    residual A G P w x t p ≤ offers v f (rows A x t) l p +
      v.single (f p) - v.pin (f p) - third v l u (f p) := by
  have seen := sees_top d.xt px he
  have eq := d.m.estimate px (d.shared px nr)
  have src : Source A t p := Or.inr he
  have hk : (2 : ℚ) ≤ (fans A G t p).card := by exact_mod_cast d.fan_low px nr src
  have ht : 0 ≤ (limit P p : ℚ) * toll G P p :=
    mul_nonneg (Nat.cast_nonneg _) (toll_nonneg _ _ _)
  have hh : v.alone l u (f p) = false → (3:ℚ) ≤ (fans A G t p).card :=
    fun e => by exact_mod_cast d.other a px nr src e
  have hm : charge A w t p - rebate A G P t p ≤ 2 * offers v f (rows A x t) l p :=
    (sub_le_self _ (rebate_nonneg _ _ _ _ _)).trans (d.paid px a)
  have bound := max_toggle hk hm (offers_nonneg _ _ _ _ _) ht _ hh
  have e : ¬Locked A p t := fun e => e.2 he
  rw [residual,share,if_pos seen,gift,if_neg (fun h => h.2 seen),add_zero,raw,if_neg e,sub_zero,
    point_top px d.ht,vtop,if_pos ((row_top px d.ht).mpr he),mul_one,mul_one,
    add_sub_right_comm,third,eq.2.2.2.2]
  linarith only [bound,eq.2.2.2.1]

lemma Cell.at_lock (a : View (codes f (rows A x t)) l u)
    (px : p ∈ x) (nr : roots x (rows A x t) = ∅)
    (seen : Seen A x t p) (he : t.erase p ∉ A) :
    residual A G P w x t p ≤ offers v f (rows A x t) l p - v.pin (f p) -
      (if (Inputs A p t).Nonempty then (v.cut (f p) : ℚ) else 0) := by
  have eq := d.m.estimate px (d.shared px nr)
  have e : Locked A p t := ⟨d.xt px,he⟩
  rw [residual,share,if_pos seen,gift,if_neg (fun h => h.2 seen),add_zero,raw,if_pos e,
    point_top px d.ht,vtop,if_neg (mt (row_top px d.ht).mp he),mul_zero,mul_zero,sub_zero,add_zero]
  have rb := rebate_nonneg A G P t p
  by_cases src : (Inputs A p t).Nonempty
  · have hk : (2 : ℚ) ≤ (fans A G t p).card := by exact_mod_cast d.fan_low px nr (.inl src)
    have kh : ((fans A G t p).card : ℚ) ≤ 4 := by
      obtain ⟨_,hs⟩ := src
      exact_mod_cast fan_four d.base d.atop hs
    have hm : charge A w t p - rebate A G P t p ≤ 2 * offers v f (rows A x t) l p :=
      (sub_le_self _ rb).trans (d.paid px a)
    rw [sub_right_comm,if_pos src,sub_sub (offers v f (rows A x t) l p)]
    exact max_net hk kh hm (d.nominal a px src) eq.2.1 eq.2.2.1
  have lo : (0:ℚ) < (fans A G t p).card := by exact_mod_cast fan_pos d.gx px d.xt seen
  have hi : ((fans A G t p).card : ℚ) ≤ limit P p := by exact_mod_cast d.fan_high p
  have h := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℚ) (v.pin (f p)))
  rw [eq.1] at h
  rw [if_neg src,sub_zero,charge,not_nonempty_iff_eq_empty.mp src,sum_empty]
  refine le_trans (b:=- (v.pin (f p) : ℚ)) ?_ (by
    linarith only [offers_nonneg v f (rows A x t) l p])
  rw [div_le_iff₀ lo]
  linarith only [rb,h]

end
end FranklSquare
#print axioms FranklSquare.Cell.at_top
#print axioms FranklSquare.Cell.at_lock

