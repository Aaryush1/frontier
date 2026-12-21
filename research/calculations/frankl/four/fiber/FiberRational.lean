import fiber.FiberNumbers

/-! # Clearing the denominators in the local score -/

namespace FranklFiber.Counts
noncomputable section
variable (c : Counts)

def delta : ℚ := (c.f:ℚ)-c.ton
def hcap : ℚ :=
  if c.a=1 then (c.b:ℚ)-1-2/5*(c.ur+c.uq)
  else ((c.b:ℚ)-2/5*(c.ur+c.uq)-3/5*c.ur*c.cap) / ((c.a:ℚ)-c.ur)

def earned : ℚ :=
  c.lr*(c.delta/3) + c.hr*min c.delta c.hcap + c.ur*(c.g*(3/5)*min c.delta c.sub)

def paid : ℚ :=
  (c.lq+(1-(c.ton:ℚ))*c.lr)*(2/3) +
  (c.hq+(1-(c.ton:ℚ))*c.hr) +
  (c.uq+(1-(c.ton:ℚ))*c.ur)*(c.g*(3/5))

def net : ℚ := if c.active then c.earned - c.paid else 0

def extra (ml mh : ℕ) : ℚ :=
  (c.cl:ℚ)/240 * (2*(c.lr*c.f+(ml:ℚ))-c.k*(c.f+1:ℚ)) +
  (c.ch:ℚ)/240 * (2*(c.hr*c.f+(mh:ℚ))-c.t*(c.f+1:ℚ)) + 3/4*(c.ton*c.lr-(ml:ℚ))

theorem ton_le : c.ton ≤ 1 := by unfold ton; split <;> omega

theorem den_pos (ok : c.Admissible) : 0 < c.den := by
  have h := ok.rt
  have h' := ok.uc
  have h'' := ok.subord
  unfold den
  split <;> omega

private theorem cast_sub_le (m n : ℕ) : (m:ℚ)-n ≤ ((m-n:ℕ):ℚ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show m ≤ m-n+n by omega)

theorem scaled_cap (ok : c.Admissible) :
    c.den * (240:ℚ) * c.hcap ≤ c.num := by
  unfold num
  refine le_trans ?_ (cast_sub_le _ _)
  by_cases ha : c.a = 1
  · simp only [den,hcap,if_pos ha]
    push_cast
    exact le_of_eq (by ring)
  have hur : c.ur < c.a := by
    have h := ok.rt
    have h' := ok.uc
    have h'' := ok.subord
    omega
  have he : (c.a:ℚ) - c.ur ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hur.ne')
  simp only [den,hcap,if_neg ha,Nat.cast_sub hur.le]
  push_cast
  apply le_of_eq
  field_simp
  ring

theorem scaled_min (ok : c.Admissible) :
    c.den * (240:ℚ) * min c.delta c.hcap ≤ (min (c.den*240*(c.f-c.ton)) c.num : ℕ) := by
  rw [Nat.cast_min, mul_min_of_nonneg _ _ (by positivity)]
  exact min_le_min (by
    have hl : c.ton ≤ c.f := c.ton_le.trans ok.top
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hl,delta,le_refl]) (c.scaled_cap ok)

theorem scaled_earned (ok : c.Admissible) :
    c.den * (240:ℚ) * c.earned ≤ c.cost := by
  have a := mul_le_mul_of_nonneg_left (c.scaled_min ok) (Nat.cast_nonneg (α:=ℚ) c.hr)
  have hl : c.ton ≤ c.f := c.ton_le.trans ok.top
  unfold cost earned
  simp only [Nat.cast_mul,Nat.cast_min,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hl] at a ⊢
  unfold delta at *
  linarith only [a]

theorem scaled_paid :
    (240:ℚ)*c.paid = c.weight := by
  unfold paid weight
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub c.ton_le,Nat.cast_one]
  ring

theorem scaled_extra (ok : c.Admissible) (ml mh : ℕ) :
    c.den * (240:ℚ) * (c.net+c.extra ml mh) ≤ (c.pos mh:ℚ) - c.neg ml := by
  have hl : 2*c.cl ≤ 180 := by
    unfold cl lightNum
    split_ifs <;> decide
  unfold pos neg net extra penalty
  split
  next _ =>
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_sub hl,Nat.cast_one]
    have ew := congrArg (fun x : ℚ ↦ (c.den:ℚ) * x) c.scaled_paid
    linarith only [ew,c.scaled_earned ok]
  next _ =>
    push_cast
    rw [Nat.cast_sub hl]
    push_cast
    exact le_of_eq (by ring)

theorem net_nonpos (ok : c.Admissible) {ml mh : ℕ}
    (hl : c.low ≤ ml) (hh : mh ≤ c.high) :
    c.net + c.extra ml mh ≤ 0 := by
  have h := c.holds ok hl hh
  have hp : 0 < (c.den:ℚ)*240 := mul_pos (by exact_mod_cast c.den_pos ok) (by norm_num)
  apply nonpos_of_mul_nonpos_right _ hp
  exact (c.scaled_extra ok ml mh).trans (sub_nonpos.mpr (by exact_mod_cast h))

end
end FranklFiber.Counts
