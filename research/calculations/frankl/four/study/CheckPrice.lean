import study.Prices

/-!
# An elementary checker for tenths on at most nine points

Bit i denotes the i-th point of Fin 9. A table has one column per
petal, with four bits for each input trace in increasing numerical order.
-/
namespace FranklFour.High.Tab

structure Table where
  petals : List ℕ
  cols : ℕ → ℕ
  need : ℕ
  ban : ℕ

def fieldMask (r : Table) := r.petals.foldr (fun e a ↦ e ||| a) 0

def atoms : List ℕ := [1,2,4,8,16,32,64,128,256]

def sub (s t : ℕ) := s &&& t == s

def pop (t : ℕ) := (t &&& 1) + (t >>> 1 &&& 1) + (t >>> 2 &&& 1) +
  (t >>> 3 &&& 1) + (t >>> 4 &&& 1) + (t >>> 5 &&& 1) +
  (t >>> 6 &&& 1) + (t >>> 7 &&& 1) + (t >>> 8 &&& 1)

def pieces : ℕ → ℕ → List ℕ
  | 0, _ => [0]
  | i+1, t =>
    let a := pieces i t
    if t &&& (2^i) == 0 then a else a ++ a.map (fun z ↦ (2^i) ||| z)

def sets := pieces 9

def dom (r : Table) (x : ℕ) :=
  r.petals.foldr (fun e a ↦ if sub x e then e &&& a else a) (511 ^^^ x)

def potential (r : Table) (x : ℕ) :=
  r.petals.all fun e ↦ !(sub x e) || pop e == 3

def admissible (s x d : ℕ) := (s &&& x == 0) || (s &&& d != 0)

def price (r : Table) (s e : ℕ) := (r.cols e >>> (4*s)) &&& 15

def possible (r : Table) (s : ℕ) :=
  (r.petals.all fun e ↦ !(sub e s)) &&
    (atoms.all fun x ↦ !(sub x r.need) || admissible s x (dom r x))

def inputs (r : Table) :=
  (sets (fieldMask r)).all fun s ↦
    !(possible r s) || (r.petals.map (price r s)).sum == 10

def amount (r : Table) (s R : ℕ) :=
  (r.petals.map (fun e ↦ if sub R e then price r s e else 0)).sum

def limit (k j u v : ℕ) : ℕ :=
  if k == 0 then 0 else
  if k == 1 then (if u == 0 || j == 1 then 10 else 6) else
  if k == 2 then
    (if j == 0 then (if u == 0 then 20 else 16) else
     if j == 1 then (if u == 0 then 15 else if v == 0 then 13 else 14) else 10)
  else
    (if j == 0 then (if u == 0 then 30 else 26) else
     if j == 1 then (if u == 0 then 20 else 18) else
     if j == 2 then (if u == 0 then 13 else 12) else 10)

def codes (t q : ℕ) := (sets t).filter (fun R ↦ R != 0 && sub q R)

def received (r : Table) (y x d R : ℕ) :=
  let s := y ^^^ R
  if admissible s x d then amount r s R else 0

def valid (r : Table) (t q x : ℕ) :=
  sub (r.need &&& t) x &&
  (x == 0 || ((r.ban &&& x == 0) && potential r x && (sub x q || dom r x != 0)))

def checkX (r : Table) (t q x : ℕ) :=
  !(valid r t q x) ||
  let d := dom r x
  let cap := limit (pop t) (pop q) (pop x) (pop (x &&& q))
  let cs := codes t q
  (sets (fieldMask r ^^^ t)).all fun z ↦
    let y := t ||| z
    ((cs.map (received r y x d)).sum ≤ cap : Bool)

def checkT (r : Table) (t : ℕ) : Bool :=
  decide (3 < pop t) || (sets t).all fun q ↦
    checkX r t q 0 && (atoms.all fun x ↦ !(sub x t) || checkX r t q x)

def good (r : Table) := inputs r && (sets (fieldMask r)).all (checkT r)

end FranklFour.High.Tab
