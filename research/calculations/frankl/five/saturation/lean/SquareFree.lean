import SquareDivide

/-! # The complete rootless estimate -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

variable {j k : ℕ}

def allIn (v : Tile) (l j k : ℕ) :=
  plus v.s.d (fun i => v.receive l i * (60 / v.divider l j k i))

def allOut (v : Tile) (l j k : ℕ) :=
  plus v.s.d (fun i => v.lock l i * (60 / v.divider l j k i))

lemma tip_sum (v : Tile) (l : ℕ) : (v.tips l : ℚ) = ∑ i ∈ range v.s.d, tipAt v l i := by
  simp [Tile.tips,tipAt,plus_rat]

lemma net_sum (v : Tile) (l j k : ℕ) :
    (allIn v l j k : ℚ) - allOut v l j k = ∑ i ∈ range v.s.d, netAt v l j k i := by
  rw [allIn,allOut,plus_rat,plus_rat,←sum_sub_distrib]
  rfl

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.all_rows (a : View (codes f (rows A x t)) l l) :
    (∑ y ∈ codes f (rows A x t), changeRow v l y) =
      (v.benefit l : ℚ) - v.costs l := by
  have b := d.m.lab.board d.valid
  rw [Tile.benefit,Tile.costs,full_rows b a (fun y => 2 * v.mass y),
    full_rows b a (fun y => v.total + v.border l y),←sum_sub_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [changeRow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,sub_add_eq_sub_sub]

lemma Cell.divided_sum (a : View (codes f (rows A x t)) l l)
    (nr : roots x (rows A x t) = ∅) (r : Joint A G x t v f l j k) :
    60 * (∑ p ∈ x, residual A G P w x t p) ≤
      60 * ((v.start l : ℚ) - v.tips l) + ((allIn v l j k : ℚ) - allOut v l j k) := by
  rw [start_sum,tip_sum,net_sum,d.m.lab.points,d.m.lab.points,d.m.lab.points,←sum_sub_distrib,
    mul_sum,mul_sum,←sum_add_distrib]
  exact sum_le_sum fun _ px => d.divided a nr r px

lemma Cell.by_close (a : View (codes f (rows A x t)) l u)
    (nr : roots x (rows A x t) = ∅) (ha : ∀ p ∈ x, α x p = v.weight (f p))
    (j : ℕ) (ok : v.close l u j = true) :
    (∑ p ∈ x, piece A G P w α x t p) ≤ 0 := by
  have eq : l = u := by
    simp only [Tile.close,Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.1.1.1
  subst u
  obtain ⟨k,r,hk⟩ := d.pick a nr ok
  rw [Tile.fixedTest,decide_eq_true_eq] at hk
  have t' : 60 * ((v.start l : ℚ) + v.benefit l) + allIn v l j k ≤
      60 * ((v.total : ℚ) + v.costs l + v.tips l) + allOut v l j k := by
    unfold allIn allOut
    exact_mod_cast hk
  linarith only [d.score_rows a ha,d.all_rows a,d.divided_sum a nr r,t']

lemma Cell.free (nr : roots x (rows A x t) = ∅)
    (ha : ∀ p ∈ x, α x p = v.weight (f p)) (check : RootlessChecked v) :
    (∑ p ∈ x, piece A G P w α x t p) ≤ 0 :=
  check ⟨d.m.lab.board d.valid,d.m.lab.no_root d.valid nr,d.m.lab.admitted d.valid,
    fun _ _ a => d.by_test a nr ha,fun _ _ a => d.by_close a nr ha⟩

end
end FranklSquare
#print axioms FranklSquare.Cell.free

