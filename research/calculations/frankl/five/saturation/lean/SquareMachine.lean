import FiveRootMachine
import FivePoint
import FiveBudget

/-!
# Arithmetic of multiplicity-five cells

All price and incidence coefficients here are in units of 1/120.
A tile records a label shape, its short and private flags, and a
packed list of nonnegative integer coefficients. The list gives one
entry per point and is fixed across all outputs of a generator.
-/

namespace FranklSquare
open FranklFive.M

structure Tile where
  s : Shape
  short : ℕ
  own : ℕ
  digits : ℕ

namespace Tile

variable (v : Tile)

def weight (i : ℕ) := 120 * ((v.digits >>> (5*i)) % 32)
def total := plus v.s.d v.weight
def mass (y : ℕ) := plus v.s.d fun i => if y.testBit i then v.weight i else 0
def maxp (i : ℕ) := if v.short.testBit i then 34 else 27
def price (i : ℕ) := if i < v.s.k then (if v.own.testBit i then 0 else 2) else v.maxp i
def toll (i : ℕ) := if i < v.s.k then (if v.own.testBit i then 0 else 6)
  else if v.short.testBit i then 13 else 18
def mark (i : ℕ) := if i < v.s.k then (if v.own.testBit i then 0 else 2)
  else if v.short.testBit i then 8 else 9
def mult (i : ℕ) := if i < v.s.k then 4 else 5
def top (i : ℕ) := 120 * v.toll i * v.mult i

def usable (i : ℕ) := if i < v.s.k then v.short.testBit (v.s.guard i) else v.short.testBit i
def fits (y : ℕ) := (allIdx v.s.d fun i => !y.testBit i || v.usable i) &&
    decide (v.s.count (y &&& v.short) ≤ 3)

def border (l y : ℕ) := plus v.s.d fun i =>
  if neighbor l y i then 120 * v.toll i else 0

def sample (l u i w : ℕ) := w.testBit i && allIdx (bit v.s.d) fun y =>
  let z := y ^^^ (y &&& w)
  !l.testBit y || ((y.testBit i || y &&& w == 0) && (z == 0 || u.testBit z))

def alone (l u i : ℕ) := someIdx (bit v.s.d) (v.sample l u i)
def low (l i : ℕ) := if v.alone l l i then 2 else 3

/- The following estimates are used only when there is no common
nonempty deficit, so no point is private. -/

def pin (i : ℕ) := if i < v.s.k then 60 else if v.short.testBit i then 816 else 648

def nominal (i : ℕ) := if i < v.s.k then 120 else if v.short.testBit i then 780 else 810

def offer (y i : ℕ) := v.nominal i + if v.short.testBit i && v.fits y then 480 else 0

def cut (i : ℕ) := if i < v.s.k then 60 else if v.short.testBit i then 594 else 567

def single (i : ℕ) := v.pin i + 60 * v.toll i * (v.mult i - 2)

def rebate (l u : ℕ) := plus v.s.d fun i =>
  if l.testBit (bit i) && !v.alone l u i then 20 * v.toll i * v.mult i else 0

def start (l : ℕ) := plus v.s.d fun i =>
  if l &&& v.s.axis i == 0 then 120 * v.mark i else 0

def bill (l : ℕ) := plus v.s.d fun i =>
  if l &&& v.s.axis i != 0 then v.pin i else 0

def singleton (y : ℕ) := plus v.s.d fun i =>
  if y = bit i then v.single i else 0

def award (l y : ℕ) := plus v.s.d fun i =>
  if eligible l y i then v.offer y i else 0

def atom (u y : ℕ) :=
  if u &&& down y == bit y then
    plus v.s.d fun i => if y.testBit i && y != bit i then v.cut i else 0
  else 0

def gain (l y : ℕ) := 2 * v.mass y + v.singleton y + v.award l y
def pay (l u y : ℕ) := v.total + v.atom u y + v.border l y

def test (stronger : Bool) (l u : ℕ) :=
  decide (v.start l + plus (bit v.s.d) (addRow l u (v.gain l) (v.pay l u)) ≤
    v.total + v.bill l + plus (bit v.s.d) (subRow l (v.pay l u)) +
      (if stronger then v.rebate l u else 0))

end Tile
end FranklSquare
