import FiveBudget

/-!
# Rooted arithmetic

The common intersection, union, possible private bit and divisor are
recorded explicitly. A leaf uses either the number of proper rows
or the four-point cap to bound the payment for a second support.
-/

namespace FranklFive.M
open FranklFour.Minor

def Shape.count (s : Shape) (y : ℕ) := plus s.d fun i => if y.testBit i then 1 else 0

structure Frame where
  s : Shape
  a : ℕ
  r : ℕ
  b : ℕ
  c : ℕ

namespace Frame
variable (t : Frame)

def core := if t.s.count t.r = 1 then 1 else 0

def scalar := if t.a = 0 then t.c else 0

def rateAt (i : ℕ) := if i < t.s.k then (if t.a.testBit i then 0 else 540) else 1020

def weightAt (i : ℕ) := if t.r.testBit i then t.rateAt i else 0

def spareAt (i : ℕ) := if i < t.s.k then t.weightAt i else 0

def loadAt (narrow : Bool) (i : ℕ) :=
  t.weightAt i + if narrow then 0 else t.spareAt i

def saveAt (narrow : Bool) (i : ℕ) :=
  if narrow then t.spareAt i * cap 4 (t.s.count t.r) else 0

def unitAt (i : ℕ) := if t.r = bit i then t.s.edge i else 0

def outAt (i : ℕ) := if t.b.testBit i && t.r != bit i then 2 * t.rateAt i else 0

def load (narrow : Bool) := plus t.s.d (t.loadAt narrow)

def initial (narrow : Bool) :=
  plus t.s.d (fun i => 4 * t.unitAt i + t.saveAt narrow i)

def fixed (narrow : Bool) :=
  plus t.s.d (fun i => t.outAt i + t.c * t.unitAt i) +
    t.core * t.load narrow + t.scalar * t.s.total

def gain (narrow : Bool) (y : ℕ) := t.load narrow + 2 * t.scalar * t.s.mass y

def pay (l y : ℕ) := t.scalar * t.s.total + t.c * t.s.border l y

def test (narrow : Bool) (l u : ℕ) :=
  (!narrow || t.s.count t.b == 5) && decide (t.initial narrow +
    plus (bit t.s.d) (addRow l u (t.gain narrow) (t.pay l)) ≤
      t.fixed narrow + plus (bit t.s.d) (subRow l (t.pay l)))

def edgeCase (l u : ℕ) :=
  !(subset l u) || someIdx t.s.d fun i => t.b.testBit i && ((u &&& t.s.axis i) == 0)

def run (t : Frame) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, tree, l, u =>
    let y := splitY tree
    if y = 0 then t.edgeCase l u || t.test (tree == 32) l u else
      t.run fuel (left tree) (t.s.meet l y) u &&
      t.run fuel (right tree) l (u ^^^ bit y)

def domain := stamp (bit t.s.d) fun y =>
  if t.s.compat y && subset t.r y && subset y t.b then bit y else 0

def key := t.a * 2048 + t.r * 64 + t.b * 2 + t.c / 2

def go (plan : ℕ → ℕ) := t.run 33 (plan t.key) (bit t.r) t.domain

end Frame

def Shape.verify (s : Shape) (plan : ℕ → ℕ) :=
  allIdx (bit s.d) fun r =>
    if r != 0 && s.compat r then allIdx (bit s.d) fun b =>
      if subset r b && s.compat b then allIdx (s.k+1) fun a =>
        if subset a r then
          Frame.go ⟨s,a,r,b,1⟩ plan &&
          (a != 0 || s.count b == 5 || Frame.go ⟨s,a,r,b,3⟩ plan)
        else true
      else true
    else true

end FranklFive.M
