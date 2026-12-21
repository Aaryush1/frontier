import FiveMarks

/-!
# Finite certificate arithmetic for marked deficit families

Each point i has code 2^i. A row is the bit mask of its points. A family
of nonempty rows is the bit mask of its row codes. All computations below
use ordinary natural numbers and no native evaluation.
-/

namespace FranklFive.M
open Finset

structure Shape where
  d : ℕ
  k : ℕ
  j : ℕ

def bit (i : ℕ) := 2^i

def plus : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => plus n f + f n

def stamp : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => stamp n f ||| f n

def someIdx : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n+1, f => f n || someIdx n f

def allIdx : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && allIdx n f

def subset (x y : ℕ) := (x &&& y) == x

def down (y : ℕ) := stamp (y+1) fun z =>
  if z != 0 && subset z y then bit z else 0

def blk (l y i : ℕ) := (l &&& down (y ^^^ bit i)) == 0

def Shape.guard (s : Shape) (i : ℕ) := s.k + i % s.j

def Shape.compat (s : Shape) (y : ℕ) := allIdx s.k fun i =>
  !y.testBit (s.guard i) || y.testBit i

def Shape.full (s : Shape) := stamp (bit s.d) fun y =>
  if y != 0 && s.compat y then bit y else 0

def Shape.axis (s : Shape) (i : ℕ) := stamp (bit s.d) fun y =>
  if y.testBit i then bit y else 0

def Shape.noneAt (s : Shape) (i : ℕ) := stamp (bit s.d) fun y =>
  if y != 0 && !y.testBit i then bit y else 0

def Shape.cost (s : Shape) (i : ℕ) :=
  coeff s.d s.k s.j (if i < s.k then 1 else if i < s.k + s.j then 2 else 0)

def Shape.mass (s : Shape) (y : ℕ) := plus s.d fun i => if y.testBit i then s.cost i else 0
def Shape.total (s : Shape) := plus s.d s.cost

def Shape.pin (s : Shape) (i : ℕ) := if i < s.k then 360 else 510
def Shape.edge (s : Shape) (i : ℕ) := if i < s.k then 0 else 1560
def Shape.send (s : Shape) (i : ℕ) := if i < s.k then 540 else 510
def Shape.cut (s : Shape) (i : ℕ) := if i < s.k then 180 else 340

def Shape.singleton (s : Shape) (y : ℕ) := plus s.d fun i =>
  if y = bit i then s.pin i + s.edge i else 0

def Shape.award (s : Shape) (l y : ℕ) := plus s.d fun i =>
  if y.testBit i && y != bit i && blk l y i then s.send i else 0

def Shape.atom (s : Shape) (u y : ℕ) :=
  if u &&& down y == bit y then
    plus s.d fun i => if y.testBit i && y != bit i then s.cut i else 0
  else 0

def Shape.border (s : Shape) (l y : ℕ) := plus s.d fun i =>
  if l.testBit (y ^^^ bit i) && (y.testBit i || !l.testBit y) then s.edge i else 0

def Shape.gain (s : Shape) (l y : ℕ) := 2*s.mass y + s.singleton y + s.award l y
def Shape.pay (s : Shape) (l u y : ℕ) := s.total + s.atom u y + s.border l y

def Shape.act (s : Shape) (l u y : ℕ) :=
  if l.testBit y then s.gain l y else if u.testBit y then s.gain l y - s.pay l u y else 0

def Shape.due (s : Shape) (l u y : ℕ) :=
  if l.testBit y then s.pay l u y else 0

def Shape.debit (s : Shape) (l : ℕ) := plus s.d fun i =>
  if l &&& s.axis i != 0 then s.pin i else 0

def Shape.coupon (s : Shape) (l u : ℕ) := someIdx s.d fun i =>
  decide (s.k ≤ i) && l.testBit (bit i) && someIdx (bit s.d) fun y =>
    l.testBit y && y.testBit i && blk u y i &&
      someIdx s.d fun j => decide (s.k ≤ j) && i != j && y.testBit j

def Shape.test (s : Shape) (l u : ℕ) :=
  let g := plus (bit s.d) (s.act l u)
  let b := s.total + s.debit l + plus (bit s.d) (s.due l u)
  decide (g ≤ b) || (decide (g ≤ b + 510) && s.coupon l u)

def Shape.meet (s : Shape) (l y : ℕ) := l ||| bit y ||| stamp (bit s.d) fun z =>
  if l.testBit z && z &&& y != 0 then bit (z &&& y) else 0

def Shape.edgeCase (s : Shape) (l u : ℕ) :=
  !(subset l u) || someIdx s.d fun i => (u &&& s.noneAt i) == 0

def splitY (code : ℕ) := code % 32
def shift (code : ℕ) := (code >>> 5) % 262144
def left (code : ℕ) := (code >>> 23) &&& (bit (shift code) - 1)
def right (code : ℕ) := (code >>> 23) >>> shift code

def Shape.run (s : Shape) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, code, l, u =>
    let y := splitY code
    if y = 0 then s.edgeCase l u || s.test l u else
      s.run fuel (left code) (s.meet l y) u &&
      s.run fuel (right code) l (u ^^^ bit y)

end FranklFive.M
