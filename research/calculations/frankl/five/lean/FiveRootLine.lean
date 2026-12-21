import FiveRootPoint
import FiveFreeSum

/-! # Passing from points to row sums in rooted cells -/

namespace FranklFive.M
open Finset
noncomputable section
open scoped Classical

namespace Frame
variable (t : Frame)

def headAt (narrow : Bool) (i : ℕ) : ℚ :=
  4 * (t.unitAt i : ℚ) + t.saveAt narrow i

def fixedAt (narrow : Bool) (i : ℕ) : ℚ :=
  ((t.outAt i : ℚ) + t.c * (t.unitAt i : ℚ)) +
    t.core * (t.loadAt narrow i : ℚ) + t.scalar * (t.s.cost i : ℚ)

def rowAt (narrow : Bool) (l y i : ℕ) : ℚ :=
  (t.loadAt narrow i : ℚ) + 2 * (t.scalar : ℚ) *
    (if y.testBit i then (t.s.cost i : ℚ) else 0) -
    (t.scalar * (t.s.cost i : ℚ) + t.c * borderAt t.s l y i)

lemma initial_eq (narrow : Bool) : (t.initial narrow : ℚ) =
    ∑ i ∈ range t.s.d, t.headAt narrow i := by
  simp [initial,plus_rat,headAt]

lemma fixed_eq (narrow : Bool) : (t.fixed narrow : ℚ) =
    ∑ i ∈ range t.s.d, t.fixedAt narrow i := by
  simp only [fixed,fixedAt,Nat.cast_add,Nat.cast_mul,load,Shape.total,plus_rat,
    sum_add_distrib,mul_sum]

lemma row_eq (narrow : Bool) (l y : ℕ) :
    (t.gain narrow y : ℚ) - t.pay l y = ∑ i ∈ range t.s.d, t.rowAt narrow l y i := by
  simp only [gain,pay,rowAt,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mass_eq,border_eq,
    load,Shape.total,plus_rat,sum_sub_distrib,sum_add_distrib,mul_sum]

end Frame

variable {n : Type*} [DecidableEq n] {x U D : Finset n} {Y : Finset (Finset n)}
  {h : n → n} {f : n → ℕ} {s : Shape} {p : n} {c l u : ℕ} {narrow : Bool}

lemma Label.root_point (lab : Label s x U h f) (v : Valid x Y U D h) (px : p ∈ x)
    (ny : (Rest Y).Nonempty) (nr : (roots x Y).Nonempty)
    (full : narrow = true → (lost x Y).card = 5) (a : View (codes f Y) l u) :
    60 * (rootLine x Y U D p + c * adj x Y U D h p) ≤
      (frame s f x Y D c).headAt narrow (f p) +
      (∑ y ∈ Rest Y, (frame s f x Y D c).rowAt narrow l (code f y) (f p)) -
      (frame s f x Y D c).fixedAt narrow (f p) := by
  have k := lab.ask_le (c:=c) v px full
  have b := mul_le_mul_of_nonneg_left (lab.border_le v a px) (Nat.cast_nonneg c)
  rw [mul_add,mul_sum] at b
  have m := congrArg (fun z : ℚ => z * ((frame s f x Y D c).loadAt narrow (f p) : ℚ))
    (lab.core_eq (c:=c) v ny nr)
  simp only [Frame.headAt,Frame.rowAt,Frame.fixedAt,lab.out_eq v px ny nr,lab.unit_eq v px ny nr,
    sum_add_distrib,sum_sub_distrib]
  rw [sum_const,nsmul_eq_mul]
  rw [rootLine,adj]
  dsimp only [frame] at *
  have q := lab.root_spread (c:=c) v px
  dsimp only [frame] at q
  linarith only [k,b,m,q]

lemma Label.root_rows (lab : Label s x U h f) (v : Valid x Y U D h)
    (ny : (Rest Y).Nonempty) (nr : (roots x Y).Nonempty)
    (full : narrow = true → (lost x Y).card = 5) (a : View (codes f Y) l u) :
    60 * rootScore x Y U D h c ≤ ((frame s f x Y D c).initial narrow : ℚ) +
      (∑ y ∈ codes f Y, (((frame s f x Y D c).gain narrow y : ℚ) -
        (frame s f x Y D c).pay l y)) - (frame s f x Y D c).fixed narrow := by
  rw [Frame.initial_eq,Frame.fixed_eq,lab.sum_rows v]
  simp only [Frame.row_eq,frame,lab.points]
  rw [sum_comm,←sum_add_distrib,←sum_sub_distrib,rootScore,mul_sum]
  exact sum_le_sum fun _ px => lab.root_point v px ny nr full a

end
end FranklFive.M
#print axioms FranklFive.M.Label.root_rows
