import SquareMachine

/-!
# Rootless certificate execution

A basic leaf can use the sum of independent upper bounds on rows. A
stronger leaf also captures a third support at some singleton deficits.
At a fully determined leaf a designated sender may bind the denominators
of all points lost in one of its inputs.
-/

namespace FranklSquare.Tile
open FranklFive.M

variable (v : Tile)

def hits (l p i : ℕ) :=
  someIdx (bit v.s.d) fun y => l.testBit y && eligible l y p && y.testBit i

def touched (l i : ℕ) :=
  someIdx v.s.d fun p => v.hits l p i

def optional (l i : ℕ) := v.touched l i && !v.hits l i i

def fees (l i : ℕ) := plus (bit v.s.d) fun y =>
  if l.testBit y && eligible l y i then 2 * v.offer y i else 0

def receive (l i : ℕ) := v.fees l i + if l.testBit (bit i) then v.top i else 0

def lock (l i : ℕ) :=
  (if l &&& v.s.axis i != 0 && !l.testBit (bit i) then 120 * v.price i else 0)
    + if v.optional l i then 120 * v.mark i else 0

def high (l i : ℕ) := if v.touched l i then 4 else v.mult i

def chain (l a i : ℕ) := decide (a < v.s.d) && v.hits l a i

def divider (l a c i : ℕ) :=
  if v.chain l a i then c else
    if v.receive l i ≤ v.lock l i then v.high l i else v.low l i

def benefit (l : ℕ) := plus (bit v.s.d) fun y =>
  if l.testBit y then 2 * v.mass y else 0

def costs (l : ℕ) := plus (bit v.s.d) fun y =>
  if l.testBit y then v.total + v.border l y else 0

def tips (l : ℕ) := plus v.s.d fun i =>
  if l.testBit (bit i) then 120 * v.toll i else 0

def fixedTest (l a c : ℕ) :=
  decide (60 * (v.start l + v.benefit l) +
    plus v.s.d (fun i => v.receive l i * (60 / v.divider l a c i)) ≤
    60 * (v.total + v.costs l + v.tips l) +
    plus v.s.d (fun i => v.lock l i * (60 / v.divider l a c i)))

def close (l u a : ℕ) :=
  l == u && (!v.alone l l a || v.fixedTest l a 2) &&
    v.fixedTest l a 3 && v.fixedTest l a 4

def leaf (tree l u : ℕ) :=
  if tree = 0 then v.test false l u else
  if tree = 32 then v.test true l u else
  if tree = 64 then v.s.edgeCase l u else
  v.close l u (tree / 32 - 3)

def run (v : Tile) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, tree, l, u =>
    let y := splitY tree
    if y = 0 then v.leaf tree l u else
    v.run fuel (left tree) (v.s.meet l y) u && v.run fuel (right tree) l (u ^^^ bit y)

end FranklSquare.Tile
