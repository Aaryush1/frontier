import SquareCell

/-! # Uniform accounting for spread and toggle edges -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

def step (v : Tile) (l y i : ℕ) : ℚ :=
  if neighbor l y i then (120 * v.toll i : ℕ) else 0

def changeAt (v : Tile) (l y i : ℕ) : ℚ :=
  2 * (if y.testBit i then (v.weight i : ℚ) else 0) - v.weight i - step v l y i

def changeRow (v : Tile) (l y : ℕ) : ℚ :=
  2 * (v.mass y : ℚ) - v.total - v.border l y

def residual (A G : Finset (Finset n)) (P : Finset n) (w : n → Finset n → Finset n → ℚ)
    (x t : Finset n) (p : n) : ℚ :=
  share A G P w x t p + gift A G P x t p - toll G P p * vtop (rows A x t) p

lemma change_sum (v : Tile) (l y : ℕ) :
    changeRow v l y = ∑ i ∈ range v.s.d, changeAt v l y i := by
  simp only [changeRow,changeAt,step,sum_sub_distrib,←mul_sum,Tile.mass,Tile.total,Tile.border,
    plus_rat,Nat.cast_ite,Nat.cast_zero]

lemma mass_spread (m : Match v G P x h f) (ok : Valid x Y U D h) (px : p ∈ x) :
    (∑ y ∈ Rest Y, 2 * (if (code f y).testBit (f p) then (v.weight (f p) : ℚ) else 0)) -
      (∑ _ ∈ Rest Y, (v.weight (f p) : ℚ)) - v.weight (f p) =
        (v.weight (f p) : ℚ) * spread Y p := by
  have eq : (∑ y ∈ Rest Y, if (code f y).testBit (f p) then (v.weight (f p) : ℚ) else 0) =
      ∑ y ∈ Rest Y, if p ∈ y then (v.weight (f p) : ℚ) else 0 := by
    refine sum_congr rfl ?_
    intro y hy
    simp only [m.lab.inj.at_point (rest_sub ok hy) px]
  rw [←mul_sum,eq,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,spread_count ok]
  ring

lemma border_steps (m : Match v G P x h f) (ok : Valid x Y (x \ P) D h)
    (a : View (codes f Y) l u) (px : p ∈ x) :
    (∑ y ∈ Rest Y, step v l (code f y) (f p)) + toll G P p * vtop Y p ≤
      toll G P p * pairs Y p := by
  have eq : (∑ y ∈ Rest Y, step v l (code f y) (f p)) =
      (((Rest Y).filter (counted f l p)).card : ℚ) * ((120 * v.toll (f p) : ℕ) : ℚ) := by
    rw [←nsmul_eq_mul,←sum_const,sum_filter]
    simp [step,counted]
  rw [eq,m.toll_eq px,mul_comm _ (toll G P p),←mul_add]
  exact mul_le_mul_of_nonneg_left (m.lab.edge_card ok a px) (toll_nonneg G P p)

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.score_point (a : View (codes f (rows A x t)) l u)
    (ha : ∀ p ∈ x, α x p = v.weight (f p)) (px : p ∈ x) :
    piece A G P w α x t p ≤ residual A G P w x t p - v.weight (f p) +
      ∑ y ∈ Rest (rows A x t), changeAt v l (code f y) (f p) := by
  rw [piece,ha p px,←row_spread (d.xt px),←row_pairs px d.ht,residual]
  simp only [changeAt,sum_sub_distrib]
  linarith only [mass_spread d.m d.valid px,border_steps d.m d.valid a px]

lemma Cell.score_rows (a : View (codes f (rows A x t)) l u)
    (ha : ∀ p ∈ x, α x p = v.weight (f p)) :
    (∑ p ∈ x, piece A G P w α x t p) ≤
      (∑ p ∈ x, residual A G P w x t p) - v.total +
      ∑ y ∈ codes f (rows A x t), changeRow v l y := by
  rw [d.m.lab.sum_rows d.valid,Tile.total,d.m.lab.sum_points]
  simp only [change_sum,d.m.lab.points]
  rw [sum_comm (s:=Rest _),←sum_sub_distrib,←sum_add_distrib]
  exact sum_le_sum fun _ px => d.score_point a ha px

end
end FranklSquare
#print axioms FranklSquare.Cell.score_rows

