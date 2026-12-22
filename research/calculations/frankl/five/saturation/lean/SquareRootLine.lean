import SquareRootCost
import SquareLoad

/-! # Summing a rooted panel -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

lemma panel_eq (g : Panel) (b : Bool) (l y : ℕ) :
    ((g.gain b y : ℚ) - g.pay l y) = g.load b + (g.c : ℚ) * changeRow g.v l y := by
  simp only [Panel.gain,Panel.pay,changeRow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

variable (d : Cell A G P h w x t v f)
include d
variable {k : ℕ}
variable (r : Rooted A G x t v f k)
include r

lemma Cell.root_term (px : p ∈ x) (b : Bool) :
    (k : ℚ) * residual A G P w x t p ≤
      (Proper (rows A x t) x).card * ((panel v f x (rows A x t) k).loadAt b (f p) : ℚ) +
      (panel v f x (rows A x t) k).inAt b (f p) -
      (panel v f x (rows A x t) k).outAt (f p) := by
  have vv : (panel v f x (rows A x t) k).v = v := rfl
  have cc : (panel v f x (rows A x t) k).c = k := rfl
  simp only [residual,←d.unit r px,Panel.inAt,Panel.outAt,Nat.cast_add,Nat.cast_mul,
    vv,cc,d.m.mult_eq px]
  have hg := mul_le_mul_of_nonneg_left (d.gift_paid r px) (Nat.cast_nonneg (α:=ℚ) k)
  linarith only [d.root_share r px,d.load r px b,hg]

lemma Cell.root_sum (b : Bool) :
    (k : ℚ) * (∑ p ∈ x, residual A G P w x t p) ≤
      (Proper (rows A x t) x).card * ((panel v f x (rows A x t) k).load b : ℚ) +
      (panel v f x (rows A x t) k).initial b -
      plus v.s.d (panel v f x (rows A x t) k).outAt := by
  have vv : (panel v f x (rows A x t) k).v = v := rfl
  simp only [Panel.load,Panel.initial,vv,d.m.lab.sum_points]
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  exact sum_le_sum fun _ px => d.root_term r px b

lemma Cell.core :
    ((Proper (rows A x t) x).card : ℚ) + (panel v f x (rows A x t) k).core =
      (codes f (rows A x t)).card := by
  rw [codes,card_image_of_injOn (d.m.lab.inject d.valid)]
  simp only [Panel.core,panel,d.m.lab.count FranklFive.M.roots_sub]
  exact_mod_cast proper_size d.valid r.ny r.nr

lemma Cell.by_panel (ha : ∀ p ∈ x, α x p = v.weight (f p))
    (b : Bool) (a : View (codes f (rows A x t)) l u)
    (pass : (panel v f x (rows A x t) k).test b l u = true) :
    (∑ p ∈ x, piece A G P w α x t p) ≤ 0 := by
  let g := panel v f x (rows A x t) k
  have vv : g.v = v := rfl
  have cc : g.c = k := rfl
  have hp : (0:ℚ) < k := by exact_mod_cast (show 0 < k from r.bounds.pos)
  have cost := budget_max (d.m.lab.board d.valid) a (g.gain b) (g.pay l)
  have te : (g.initial b : ℚ) + plus (bit v.s.d) (addRow l u (g.gain b) (g.pay l)) ≤
      (g.fixed b : ℚ) + plus (bit v.s.d) (subRow l (g.pay l)) := by
    change g.test b l u = true at pass
    rw [Panel.test,decide_eq_true_eq,vv] at pass
    exact_mod_cast pass
  simp only [panel_eq,vv,cc,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at cost
  rw [Panel.fixed,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,vv,cc] at te
  have core := congrArg (fun z => z * (g.load b : ℚ)) (d.core r)
  have score := mul_le_mul_of_nonneg_left (d.score_rows a ha) hp.le
  have res := d.root_sum r b
  refine nonpos_of_mul_nonpos_right ?_ hp
  linarith only [cost,te,core,score,res]

lemma Cell.root (ha : ∀ p ∈ x, α x p = v.weight (f p)) (check : RootedChecked v) :
    (∑ p ∈ x, piece A G P w α x t p) ≤ 0 :=
  Panel.apply (d.framed r) r.bounds check (fun b _ _ a => d.by_panel r ha b a)

end
end FranklSquare
#print axioms FranklSquare.Cell.root

