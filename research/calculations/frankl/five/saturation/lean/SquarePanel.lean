import SquareMachine

/-!
# Rooted search for a nonempty common deficit

The panel records the intersection, the union and the common support
count. The search at a leaf may upper-bound the short surcharge by
the number of proper rows or by the number of codes on an admissible
short generator.
-/

namespace FranklSquare
open FranklFive.M

structure Panel where
  v : Tile
  r : ℕ
  b : ℕ
  c : ℕ

namespace Panel
variable (t : Panel)

def frame : Frame := ⟨t.v.s,t.v.own,t.r,t.b,1⟩

def core := if t.v.s.count t.r = 1 then 1 else 0

def width := (plus t.v.s.d fun i =>
  if t.b.testBit i && t.v.usable i && !t.v.short.testBit i then 1 else 0)
  + min 3 (t.v.s.count (t.b &&& t.v.short))

def cap := if t.v.fits t.r then FranklFour.Minor.cap t.width (t.v.s.count t.r) else 0

def rateAt (i : ℕ) :=
  if i < t.v.s.k then 120 * t.v.price i else if t.v.short.testBit i then 1560 else 1620

def loadAt (narrow : Bool) (i : ℕ) :=
  if t.r.testBit i then t.rateAt i + if !narrow && t.v.short.testBit i then 960 else 0
  else 0

def saveAt (narrow : Bool) (i : ℕ) :=
  if t.r.testBit i && narrow && t.v.short.testBit i then 960 * t.cap else 0

def unitAt (i : ℕ) := if t.r = bit i then 120 * t.v.toll i else 0

def giftAt (i : ℕ) := if 1 < t.c ∧ t.b.testBit i = false then 120 * t.v.mark i else 0

def deductAt (i : ℕ) :=
  (if t.b.testBit i && t.r != bit i then 120 * t.v.price i else 0)
  + if t.b.testBit i && !t.r.testBit i then 120 * t.v.mark i else 0

def inAt (narrow : Bool) (i : ℕ) :=
  t.v.mult i * t.unitAt i + t.saveAt narrow i + t.c * t.giftAt i

def outAt (i : ℕ) := t.deductAt i + t.c * t.unitAt i

def load (narrow : Bool) := plus t.v.s.d (t.loadAt narrow)

def initial (narrow : Bool) := plus t.v.s.d (t.inAt narrow)

def fixed (narrow : Bool) :=
  plus t.v.s.d t.outAt + t.core * t.load narrow + t.c * t.v.total

def gain (narrow : Bool) (y : ℕ) := t.load narrow + 2 * t.c * t.v.mass y

def pay (l y : ℕ) := t.c * t.v.total + t.c * t.v.border l y

def test (narrow : Bool) (l u : ℕ) :=
  decide (t.initial narrow + plus (bit t.v.s.d) (addRow l u (t.gain narrow) (t.pay l)) ≤
      t.fixed narrow + plus (bit t.v.s.d) (subRow l (t.pay l)))

def run (t : Panel) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, tree, l, u =>
    let y := splitY tree
    if y = 0 then t.frame.edgeCase l u || t.test (tree != 0) l u else
      t.run fuel (left tree) (t.v.s.meet l y) u &&
      t.run fuel (right tree) l (u ^^^ bit y)

def key := t.r * 128 + t.b * 4 + (t.c - 1)

def go (plan : ℕ → ℕ) := t.run 33 (plan t.key) (bit t.r) t.frame.domain

end Panel

def Tile.blank (v : Tile) :=
  decide (plus v.s.d (fun i => 120 * v.mark i) ≤ v.total)

def Tile.verify (v : Tile) (plan : ℕ → ℕ) :=
  v.blank && allIdx (bit v.s.d) fun r =>
    if r != 0 && v.s.compat r && subset v.own r then allIdx (bit v.s.d) fun b =>
      if subset r b && v.s.compat b then
        Panel.go ⟨v,r,b,1⟩ plan &&
        (v.own != 0 || v.s.count b == 5 ||
          (Panel.go ⟨v,r,b,2⟩ plan && Panel.go ⟨v,r,b,3⟩ plan && Panel.go ⟨v,r,b,4⟩ plan))
      else true
    else true

def RootedChecked (v : Tile) := ∃ plan, v.verify plan = true

end FranklSquare
