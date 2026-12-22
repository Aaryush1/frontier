import SquareAnchor
import SquareIncome
import SquareCoarse

/-! # Joint and independent support divisors -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

variable {j k : ℕ}

lemma compare_net {z y r s : ℚ} (hr : 0 < r) (hs : 0 < s) (hle : z ≤ y)
    (low : y ≤ 0 → r ≤ s) (high : 0 < y → 0 < z → s ≤ r) : z / r ≤ y / s := by
  rw [div_le_div_iff₀ hr hs]
  by_cases e : y ≤ 0
  · exact (mul_le_mul_of_nonneg_right hle hs.le).trans (mul_le_mul_of_nonpos_left (low e) e)
  by_cases h : 0 < z
  · exact (mul_le_mul_of_nonneg_left (high (lt_of_not_ge e) h) h.le).trans
      (mul_le_mul_of_nonneg_right hle hr.le)
  exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) hs.le).trans
    (mul_nonneg (le_of_not_ge e) hr.le)

def tipAt (v : Tile) (l i : ℕ) : ℚ :=
  if l.testBit (bit i) then (120 * v.toll i : ℕ) else 0

def netAt (v : Tile) (l j k i : ℕ) : ℚ :=
  ((v.receive l i * (60 / v.divider l j k i) : ℕ) : ℚ) -
  ((v.lock l i * (60 / v.divider l j k i) : ℕ) : ℚ)

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.ratio (a : View (codes f (rows A x t)) l l)
    (nr : roots x (rows A x t) = ∅) (r : Joint A G x t v f l j k) (px : p ∈ x) :
    share A G P w x t p ≤ ((v.receive l (f p) : ℚ) - v.lock l (f p)) /
      (v.divider l j k (f p) : ℚ) := by
  rw [share]
  split
  · rename_i seen
    have hr : (0 : ℚ) < (fans A G t p).card := by exact_mod_cast fan_pos d.gx px d.xt seen
    have hs : (0 : ℚ) < v.divider l j k (f p) := by
      exact_mod_cast (show 0 < v.divider l j k (f p) from
        (by decide : (0:ℕ) < 2).trans_le (r.bound _).1)
    refine compare_net hr hs (d.income a px seen) ?_ ?_
    · intro hy
      rw [sub_nonpos] at hy
      have h : v.receive l (f p) ≤ v.lock l (f p) := by exact_mod_cast hy
      exact_mod_cast d.link_high a r px h
    intro hy hz
    rw [sub_pos] at hy
    have h : v.lock l (f p) < v.receive l (f p) := by exact_mod_cast hy
    exact_mod_cast d.link_low a nr r px h (income_source hz)
  rename_i ns
  rw [d.force_zero a px ns,Nat.cast_zero,sub_zero]
  positivity

lemma Cell.gift_le (a : View (codes f (rows A x t)) l l) (px : p ∈ x) :
    gift A G P x t p ≤ startAt v l (f p) := by
  rw [gift]
  split
  · rename_i h
    have eq : l &&& v.s.axis (f p) = 0 := by_contra fun e => h.2 ((d.exact_seen a px).mp e)
    rw [startAt,if_pos (by rw [eq];simp),d.m.mark_eq px]
  exact start_nonneg _ _ _

lemma Cell.tip (a : View (codes f (rows A x t)) l l) (px : p ∈ x) :
    tipAt v l (f p) = toll G P p * vtop (rows A x t) p := by
  simp only [tipAt,d.exact_top a px,d.m.toll_eq px,vtop,row_top px d.ht]
  split <;> simp

lemma Cell.divided (a : View (codes f (rows A x t)) l l)
    (nr : roots x (rows A x t) = ∅) (r : Joint A G x t v f l j k) (px : p ∈ x) :
    60 * residual A G P w x t p ≤
      60 * (startAt v l (f p) - tipAt v l (f p)) + netAt v l j k (f p) := by
  have e : netAt v l j k (f p) = 60 * (((v.receive l (f p) : ℚ) - v.lock l (f p)) /
      (v.divider l j k (f p) : ℚ)) := by
    rw [netAt,Nat.cast_mul,Nat.cast_mul,r.frac]
    ring
  rw [e,d.tip a px,residual]
  linarith only [d.ratio a nr r px,d.gift_le a px]

end
end FranklSquare
#print axioms FranklSquare.Cell.divided

