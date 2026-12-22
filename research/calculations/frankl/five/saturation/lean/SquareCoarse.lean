import SquarePoint

/-! # Summing a coarse leaf of the rootless certificate -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

def extras (v : Tile) (l u y : ℕ) : ℚ :=
  ∑ i ∈ range v.s.d, (bid v l y i + singleAt v y i - cutAt v u y i)

lemma atom_sum (v : Tile) (u y : ℕ) : (v.atom u y : ℚ) = ∑ i ∈ range v.s.d, cutAt v u y i := by
  by_cases e : u &&& down y == bit y <;> simp [Tile.atom,plus_rat,cutAt,FranklFive.M.marked,e]

lemma extra_sum (v : Tile) (l u y : ℕ) :
    (v.gain l y : ℚ) - v.pay l u y = changeRow v l y + extras v l u y := by
  simp only [extras,changeRow,sum_add_distrib,sum_sub_distrib,Tile.gain,Tile.pay,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,atom_sum]
  simp [Tile.singleton,Tile.award,plus_rat,singleAt,bid]
  ring

lemma start_sum (v : Tile) (l : ℕ) :
    (v.start l : ℚ) = ∑ i ∈ range v.s.d, startAt v l i := by
  simp [Tile.start,plus_rat,startAt]

lemma bill_sum (v : Tile) (l : ℕ) :
    (v.bill l : ℚ) = ∑ i ∈ range v.s.d, billAt v l i := by
  simp [Tile.bill,plus_rat,billAt]

lemma reduce_sum (v : Tile) (l u : ℕ) (b : Bool) :
    (if b then (v.rebate l u : ℚ) else 0) = ∑ i ∈ range v.s.d, reduceAt v l u i b := by
  cases b <;> simp [Tile.rebate,plus_rat,reduceAt]

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.coarse_sum (a : View (codes f (rows A x t)) l u)
    (nr : roots x (rows A x t) = ∅) (b : Bool) :
    (∑ p ∈ x, residual A G P w x t p) ≤
      (v.start l : ℚ) - v.bill l - (if b then (v.rebate l u : ℚ) else 0) +
      ∑ y ∈ codes f (rows A x t), extras v l u y := by
  rw [start_sum,bill_sum,reduce_sum,d.m.lab.sum_rows d.valid]
  simp only [extras,d.m.lab.points]
  rw [sum_comm (s:=Rest _),←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib]
  exact sum_le_sum fun _ px => d.coarse a px nr b

lemma Cell.by_test (a : View (codes f (rows A x t)) l u)
    (nr : roots x (rows A x t) = ∅) (ha : ∀ p ∈ x, α x p = v.weight (f p))
    (b : Bool) (test : v.test b l u = true) :
    (∑ p ∈ x, piece A G P w α x t p) ≤ 0 := by
  rw [Tile.test,decide_eq_true_eq] at test
  have e : (v.start l : ℚ) + plus (bit v.s.d) (addRow l u (v.gain l) (v.pay l u)) ≤
      (v.total : ℚ) + v.bill l + plus (bit v.s.d) (subRow l (v.pay l u)) +
      (if b then (v.rebate l u : ℚ) else 0) := by
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at test ⊢ <;> exact_mod_cast test
  have cost := budget_max (d.m.lab.board d.valid) a (v.gain l) (v.pay l u)
  simp only [extra_sum,sum_add_distrib] at cost
  linarith only [d.score_rows a ha,d.coarse_sum a nr b,e,cost]

end
end FranklSquare
#print axioms FranklSquare.Cell.by_test

