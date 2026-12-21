import fiber.ScoreDef

/-!
# A small integer certificate for nonempty roots

A proper trace omits every root. Its remaining omitted points belong to
the variable coordinates Q = losses ∖ roots. Count each of L, H and U in
these two disjoint classes. This leaves at most three variable points,
and hence at most eight choices for a proper trace.

All costs are in units of 1/240. Multiplication by `den` clears the last
denominator, in the cap on a heavy point. The certificate uses only
natural number computations and Lean kernel reduction.
-/

namespace FranklFiber
structure Counts where
  k : ℕ
  t : ℕ
  z : ℕ
  g : ℕ
  lr : ℕ
  hr : ℕ
  ur : ℕ
  lq : ℕ
  hq : ℕ
  uq : ℕ
  f : ℕ

namespace Counts
variable (c : Counts)

def a := c.lr + c.hr + c.ur
def d := c.lq + c.hq + c.uq
def b := c.a + c.d
def ton := if c.a = 1 then 1 else 0
def den := if c.a = 1 then 1 else c.a - c.ur
def active := 0 < c.lr+c.lq ∧ 2 ≤ c.b
instance : Decidable c.active := by unfold active; infer_instance
def cl := lightNum c.k c.z
def ch := heavyNum c.k c.z c.g
def penalty := 180 - 2*c.cl
def cap := if c.b = 4 ∧ c.a = 2 then 3 else 2^c.d
def sub := if c.a = 1 then 5 else if c.a = 2 then 3 else if c.a = 3 then 2 else 1
def num :=
  240*c.b - (96*(c.ur+c.uq) + if c.a = 1 then 240 else 144*c.ur*c.cap)

def weight :=
  160*(c.lq+(1-c.ton)*c.lr) + 240*(c.hq+(1-c.ton)*c.hr) +
  144*c.g*(c.uq+(1-c.ton)*c.ur)

def cost :=
  c.den*(80*c.lr*(c.f-c.ton) + 144*c.g*c.ur*min (c.f-c.ton) c.sub) +
  c.hr * min (c.den*240*(c.f-c.ton)) c.num

def pos (mh : ℕ) :=
  c.den*(2*c.cl*c.lr*c.f + 2*c.ch*(c.hr*c.f+mh) + 180*c.ton*c.lr) +
  if c.active then c.cost else 0

def neg (ml : ℕ) :=
  c.den*((c.cl*c.k+c.ch*c.t)*(c.f+1) + c.penalty*ml +
  if c.active then c.weight else 0)

def low := max c.lq (c.f-2^(c.hq+c.uq))
def limited := 0 < c.g ∧ c.hr+c.hq = c.t ∧ 0 < c.uq
instance : Decidable c.limited := by unfold limited; infer_instance
def high :=
  min (c.hq*(c.f-1))
    (min (c.hq*2^(c.d-1))
      (min ((c.hq-1)*(c.f-1)+2^(c.lq+c.uq))
        (if c.limited then (c.hq-1)*2^(c.d-1)+2^(c.d-2) else c.hq*2^(c.d-1))))

structure Admissible : Prop where
  four : c.k + c.t + c.z = 4
  light : 0 < c.k
  subord : c.z ≤ 1
  dom : c.g ≤ min c.t c.z
  lc : c.lr + c.lq ≤ c.k
  hc : c.hr + c.hq ≤ c.t
  uc : c.ur + c.uq ≤ c.z
  rt : 0 < c.a
  top : 0 < c.f
  free : c.ur = c.z ∨ (0 < c.g ∧ c.hr < c.t)
  rows : c.f ≤ 2^c.d

private def check (m : ℕ) (P : ℕ → Bool) : Bool :=
  match m with
  | 0 => P 0
  | n+1 => P (n+1) && check n P

private theorem extract {m i : ℕ} {P : ℕ → Bool} (ht : check m P = true)
    (hi : i ≤ m) : P i = true := by
  induction m with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; exact ht
  | succ n ih =>
    rw [check, Bool.and_eq_true] at ht
    rcases hi.eq_or_lt with h | h
    · simpa [h] using ht.1
    · exact ih ht.2 (Nat.le_of_lt_succ h)

private def run (k : ℕ) : Bool :=
  check (min 1 (4-k)) fun z =>
  let t := 4-k-z
  check (min t z) fun g =>
  check k fun lr =>
  check t fun hr =>
  check z fun ur =>
  if 0 < lr+hr+ur ∧ (ur=z ∨ (0<g ∧ hr<t)) then
    check (k-lr) fun lq =>
    check (t-hr) fun hq =>
    check (z-ur) fun uq =>
    check (2^(lq+hq+uq)-1) fun i =>
      let q : Counts := ⟨k,t,z,g,lr,hr,ur,lq,hq,uq,i+1⟩
      decide (q.pos q.high ≤ q.neg q.low)
  else true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem runs {k : ℕ} (hk : k ∈ [1,2,3,4]) : run k = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> decide +kernel

theorem certificate (ok : c.Admissible) : c.pos c.high ≤ c.neg c.low := by
  rcases c with ⟨k,t,z,g,lr,hr,ur,lq,hq,uq,f⟩
  rcases ok with ⟨h4,hk,hz,hg,hlr,hhr,hur,har,hf,hp,hrows⟩
  simp only [a, d] at *
  have ht : t = 4-k-z := by omega
  subst t
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hf)
  have hh := runs (k:=k) (by simp; omega)
  unfold run at hh
  have h1 := extract hh (i:=z) (by omega)
  have h2 := extract h1 hg
  have h3 := extract h2 (i:=lr) (by omega)
  have h4' := extract h3 (i:=hr) (by omega)
  have h5 := extract h4' (i:=ur) (by omega)
  dsimp only at h5
  rw [if_pos ⟨har,hp⟩] at h5
  have h6 := extract h5 (i:=lq) (by omega)
  have h7 := extract h6 (i:=hq) (by omega)
  have h8 := extract h7 (i:=uq) (by omega)
  exact of_decide_eq_true (extract h8 (i:=i) (by omega))

theorem holds (ok : c.Admissible) {ml mh : ℕ} (hl : c.low ≤ ml) (hh : mh ≤ c.high) :
    c.pos mh ≤ c.neg ml := by
  refine le_trans ?_ ((c.certificate ok).trans ?_)
  · unfold pos
    gcongr
  · unfold neg
    gcongr

end Counts
end FranklFiber
