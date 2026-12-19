import FormalConjectures.OEIS.«179524»
/-! # The weighted congruence for A179524 via a finite telescoping pair

We take the first two moments of the binomial columns, then shift an auxiliary
parameter from zero to (p-1)/2. Only the two endpoint terms survive. For prior
work on this conjecture see PALOMAR-2026-12-04-000074.
-/
open Finset
namespace SunPlus
variable {R : Type*} [CommRing R]

def B (R : Type*) [CommRing R] (r n : ℕ) : R := (n.choose r:R)^2
def T (R : Type*) [CommRing R] (p r : ℕ) : R := ∑ n ∈ range p, B R r n
def M (R : Type*) [CommRing R] (p r : ℕ) : R := ∑ n ∈ range p, (n:R) * B R r n

lemma choose_step (n r : ℕ) :
    ((r:R)+1) * (n.choose (r+1):R) = ((n:R)-r) * n.choose r := by
  by_cases hr : r ≤ n
  · have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq n r)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add_one,Nat.cast_sub hr] at h
    linear_combination h
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < r+1),Nat.choose_eq_zero_of_lt (by omega : n < r)]
    simp

lemma B_step (r n : ℕ) :
    ((r:R)+1)^2 * B R (r+1) n = ((n:R)-r)^2 * B R r n := by
  unfold B
  rw [← mul_pow, choose_step n r, mul_pow]

lemma unit_p {p : ℕ} (hp : p.Prime) (hz : (p:R)^2=0) {n : ℕ} (hl : 0 < n) (hu : n < p) :
    IsUnit (n:R) := by
  have h := ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hl hu)).symm.pow_right 2).cast
    (R:=R)
  rwa [Nat.cast_pow,hz,isCoprime_zero_right] at h

lemma step2 (k : ℕ) :
    ((k:R)+1) * (Nat.centralBinom (k+1):R) = 2*(2*k+1) * (Nat.centralBinom k:R) := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ k)
  push_cast at h
  rw [h]

lemma product (n k : ℕ) :
    (n.choose k:R)^2 * ((n-k).choose k:R)^2 =
    (n.choose (2*k):R)^2 * (Nat.centralBinom k:R)^2 := by
  have h := Nat.choose_mul (n:=n) (k:=2*k) (s:=k) (by omega)
  rw [show 2*k-k=k by omega] at h
  rw [← mul_pow, ← mul_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← h]
  rfl

lemma expand_sum (p m : ℕ) (hm : p=2*m+1) (u : ℕ → R) :
    (∑ n ∈ range p, u n * (OeisA179524.a n:R)) =
    ∑ k ∈ range (m+1), ((-4:R)^k * (Nat.centralBinom k:R)^2) *
      ∑ n ∈ range p, u n * B R (2*k) n := by
  simp only [OeisA179524.a, Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_ofNat, Int.cast_natCast, mul_sum]
  rw [sum_comm (s:=range (m+1))]
  apply sum_congr rfl
  intro n hn
  rw [mem_range] at hn
  let g := fun k => (-4:R)^k * (Nat.centralBinom k:R)^2 * (u n * B R (2*k) n)
  trans ∑ k ∈ range (n+1), g k
  · apply sum_congr rfl
    intro k _
    dsimp only [g,B]
    rw [mul_assoc ((-4:R)^k),product]
    ring
  · have e (j : ℕ) (hj : n < 2*j) : g j = 0 := by
      simp [g, B,Nat.choose_eq_zero_of_lt hj]
    rcases le_total n m with h|h
    · refine sum_subset (range_mono (by omega)) ?_
      intro j _ hj
      rw [mem_range] at hj
      exact e j (by omega)
    · symm
      refine sum_subset (range_mono (by omega)) ?_
      intro j _ hj
      rw [mem_range] at hj
      exact e j (by omega)

end SunPlus

namespace SunPlus
variable {R : Type*} [CommRing R]

lemma B_next (r n : ℕ) :
    (((n:R)+1)-r)^2 * B R r (n+1) = ((n:R)+1)^2 * B R r n := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq n r)
  push_cast at h
  rw [mul_comm _ ((r:R)+1), choose_step (n+1) r,Nat.cast_add_one] at h
  rw [B,B, ← mul_pow, ← h,mul_pow]

lemma sweep (p r : ℕ) (hz : (p:R)^2=0) (f : R → R) :
    ∑ n ∈ range p, ((((n:R)+1)^2*f (n+1) - ((n:R)-r)^2*f n)*B R r n) = 0 := by
  let F := fun n : ℕ => ((n:R)-r)^2 * B R r n * f n
  have he (n : ℕ) :
      (((n:R)+1)^2*f (n+1) - ((n:R)-r)^2*f n)*B R r n = F (n+1)-F n := by
    dsimp only [F]
    rw [Nat.cast_add_one,B_next]
    ring
  have h0 : F 0 = 0 := by unfold F B; cases r <;> simp
  have hp : F p = 0 := by
    cases p with
    | zero => exact h0
    | succ p =>
      unfold F
      rw [Nat.cast_add_one, B_next]
      rw [Nat.cast_add_one] at hz
      rw [hz,zero_mul,zero_mul]
  simp only [he, sum_range_sub,h0,hp,sub_zero]

lemma recur (p r : ℕ) (hp : p.Prime) (hz : (p:R)^2=0) (hr : r+1 < p) :
    2*(2*(r:R)+3)*T R p (r+1) = (r+1)*T R p r := by
  have hu := unit_p hp hz (show 0 < r+1 by omega) hr
  rw [Nat.cast_add_one] at hu
  apply sub_eq_zero.mp
  apply (hu.pow 2).mul_left_cancel
  rw [mul_zero,← sweep p r hz (fun x => 2*x-3*(r+1))]
  simp only [T,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  linear_combination 2*(2*(r:R)+3)*B_step (R:=R) r n

lemma moment (p r : ℕ) (hp : p.Prime) (hz : (p:R)^2=0) (hr : r+1 < p) :
    2*M R p r = ((r:R)-1)*T R p r := by
  have hu := unit_p hp hz (show 0 < r+1 by omega) hr
  rw [Nat.cast_add_one] at hu
  apply sub_eq_zero.mp
  apply hu.mul_left_cancel
  rw [mul_zero,← sweep p r hz (fun _ => 1)]
  simp only [T,M,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  ring

def X (R : Type*) [CommRing R] (p k : ℕ) :=
  (-4:R)^k*(Nat.centralBinom k:R)^2*T R p (2*k)

lemma X_step (p k : ℕ) (hp : p.Prime) (hz : (p:R)^2=0) (hk : 2*k+2 < p) :
    ((k:R)+1)*(4*k+3)*(4*k+5)*X R p (k+1) = -8*(2*k+1)^3*X R p k := by
  have h1 := recur p (2*k) hp hz (by omega)
  have h2 := recur p (2*k+1) hp hz hk
  push_cast at h1 h2
  have h : 2*(4*(k:R)+3)*(4*k+5)*T R p (2*k+2) =
      ((k:R)+1)*(2*k+1)*T R p (2*k) := by
    linear_combination (4*(k:R)+3)*h2 + ((k:R)+1)*h1
  have hu := unit_p hp hz (show 0 < k+1 by omega) (by omega)
  rw [Nat.cast_add_one] at hu
  apply hu.mul_left_cancel
  have e := congrArg (fun x : R => x^2) (step2 (R:=R) k)
  rw [X, X, pow_succ (-4:R) k, show 2*(k+1)=2*k+2 by omega]
  linear_combination -4*(-4:R)^k*(4*k+3)*(4*k+5)*T R p (2*k+2)*e -
    8*(-4:R)^k*(2*k+1)^2*(Nat.centralBinom k:R)^2*h

end SunPlus

namespace SunPlus

def step (p k t : ℕ) : ZMod (p^2) :=
  -(4*k+1-2*t)*(2*k+1+2*t)*(((2*t+1:ZMod (p^2))^2)⁻¹)
def V (p k t : ℕ) : ZMod (p^2) :=
  X (ZMod (p^2)) p k * ∏ i ∈ range t, step p k i
def F (p k t : ℕ) : ZMod (p^2) := (20*k+7+2*t) * V p k t
def left (p k t : ℕ) : ZMod (p^2) := 2*k*(4*k-2*t-1)*(4*k-2*t+1) * V p k t
def right (p k t : ℕ) : ZMod (p^2) := -16*(2*k+1)^2*(2*k+1+2*t)*V p k t

lemma V_succ (p k t : ℕ) : V p k (t+1) = V p k t * step p k t := by
  rw [V,V,prod_range_succ,mul_assoc]

lemma adjacent (p k t : ℕ) (hp : p.Prime) (hk : 2*k+2 < p) :
    left p (k+1) t = right p k t := by
  induction t with
  | zero =>
    have h := X_step p k hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)) hk
    simp only [left, right, V, range_zero, prod_empty, mul_one, Nat.cast_add_one,Nat.cast_zero]
    linear_combination 2*h
  | succ t ih =>
    unfold left right at *
    rw [V_succ,V_succ,step,step]
    push_cast at ih ⊢
    linear_combination -(4*(k:ZMod (p^2))+1-2*t)*(2*k+3+2*(t:ZMod (p^2)))*
      (((2*t+1:ZMod (p^2))^2)⁻¹)*ih

lemma shift_t (p k t : ℕ) (hp : p.Prime) (ht : 2*t+1 < p) :
    (2*t+1:ZMod (p^2))^2*(F p k (t+1)-F p k t)=right p k t - left p k t := by
  have hu := unit_p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
    (show 0 < 2*t+1 by omega) ht
  push_cast at hu
  have h := ZMod.mul_inv_of_unit _ (hu.pow 2)
  rw [F,F,V_succ,step,left,right,Nat.cast_add_one]
  linear_combination -(4*(k:ZMod (p^2))+1-2*t)*(2*k+1+2*(t:ZMod (p^2)))*
    (20*(k:ZMod (p^2))+9+2*t)*V p k t*h

lemma diagonal (p m t : ℕ) (hp : p.Prime) (hm : p=2*m+1) (ht : t ≤ m) :
    (∑ k ∈ range (m+1), F p k t) = ∑ k ∈ range (m+1), F p k 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hu := unit_p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
      (show 0 < 2*t+1 by omega) (by omega)
    push_cast at hu
    refine Eq.trans ?_ (ih (by omega))
    apply sub_eq_zero.mp
    apply (hu.pow 2).mul_left_cancel
    rw [mul_zero, ← sum_sub_distrib, mul_sum]
    simp only [shift_t p _ t hp (by omega),sum_sub_distrib]
    rw [sum_range_succ (fun k => right p k t), sum_range_succ' (fun k => left p k t)]
    have he : left p 0 t=0 := by simp [left]
    have hf : right p m t=0 := by
      have h := congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
      push_cast at h
      rw [right,← h, ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)]
      ring
    rw [he,hf,add_zero,add_zero,sub_eq_zero]
    exact sum_congr rfl fun k hk => (adjacent p k t hp (by rw [mem_range] at hk; omega)).symm

end SunPlus

namespace CubeSum

def red (p : ℕ) := ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self _ (by decide)) (ZMod p)

lemma mul_p (p : ℕ) (hp : p.Prime) (a b : ZMod (p^2)) (h : red p a = red p b) :
    (p:ZMod (p^2))*a = (p:ZMod (p^2))*b := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [← sub_eq_zero, ← map_sub, ← ZMod.natCast_zmod_val (a-b),map_natCast,
    ZMod.natCast_eq_zero_iff] at h
  rw [← sub_eq_zero, ← mul_sub, ← ZMod.natCast_zmod_val (a-b)]
  obtain ⟨x,hx⟩ := h
  rw [hx,Nat.cast_mul,← mul_assoc,← pow_two, ZMod.natCast_pow_eq_zero_of_le p (le_refl 2),zero_mul]

end CubeSum

namespace SunPlus
variable {R : Type*} [CommRing R]

lemma pfirst (p m r : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hr : r < m) :
    T (ZMod p) p r = 0 := by
  induction r with
  | zero => simp [T,B]
  | succ r ih =>
    have h := recur p r hp (by simp : (p:ZMod p)^2 =0) (by omega)
    rw [ih (by omega),mul_zero] at h
    have hu := unit_p hp (by simp : (p:ZMod p)^2 =0)
      (show 0 < 2*r+3 by omega) (by omega)
    have hv := unit_p hp (by simp : (p:ZMod p)^2 =0)
      (show 0 < 2 by decide) (by omega)
    push_cast at hu hv
    exact (hv.mul hu).mul_left_cancel (h.trans (mul_zero _).symm)

lemma interior (p m k : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hk : 0 < k) (ht : k < m) :
    F p k m = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let A := fun t : ℕ => -(4*(k:ZMod (p^2))+1-2*t)
  let D := fun t : ℕ => 2*(k:ZMod (p^2))+1+2*t
  have e : (p:ZMod (p^2))=2*m+1 := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
  have hd : (p:ZMod (p^2)) ∣ ∏ t ∈ range m, D t := by
    have hj : m-k ∈ range m := mem_range.mpr (by omega)
    refine dvd_trans ?_ (dvd_prod_of_mem D hj)
    dsimp only [D]
    rw [Nat.cast_sub (by omega : k ≤ m)]
    exact dvd_of_eq (by linear_combination e)
  have hrest : (p:ZMod (p^2)) ∣ X (ZMod (p^2)) p k * ∏ t ∈ range m, A t := by
    by_cases hl : 2*k < m
    · apply dvd_mul_of_dvd_left
      unfold X
      apply dvd_mul_of_dvd_right
      have ht' : CubeSum.red p (T (ZMod (p^2)) p (2*k))=0 := by
        simp only [T,B,map_sum,map_pow,map_natCast]
        exact pfirst p m (2*k) hp hm hl
      rw [← ZMod.natCast_zmod_val (T (ZMod (p^2)) p (2*k)),map_natCast,ZMod.natCast_eq_zero_iff] at ht'
      rw [← ZMod.natCast_zmod_val (T (ZMod (p^2)) p (2*k))]
      exact Nat.cast_dvd_cast ht'
    · apply dvd_mul_of_dvd_right
      have hj : 2*k-m ∈ range m := mem_range.mpr (by omega)
      refine dvd_trans ?_ (dvd_prod_of_mem A hj)
      dsimp only [A]
      rw [dvd_neg,Nat.cast_sub (by omega : m ≤ 2*k)]
      push_cast
      exact dvd_of_eq (by linear_combination e)
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := hrest
  have hz : V p k m=0 := by
    unfold V step
    rw [prod_mul_distrib,prod_mul_distrib,← mul_assoc,← mul_assoc,hb,ha,mul_mul_mul_comm,
      ← pow_two,ZMod.natCast_pow_eq_zero_of_le p (le_refl 2),zero_mul,zero_mul]
  rw [F,hz,mul_zero]

end SunPlus

namespace SunPlus

lemma first (p m t : ℕ) (hp : p.Prime) (hm : p=2*m+1) (ht : t ≤ m) :
    (2*(t:ZMod (p^2))-1)*V p 0 t = -(p:ZMod (p^2)) := by
  induction t with
  | zero => simp [V,X,T,B]
  | succ t ih =>
    have hu := unit_p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
      (show 0 < 2*t+1 by omega) (by omega)
    push_cast at hu
    have h := ZMod.mul_inv_of_unit _ (hu.pow 2)
    rw [V_succ,step,Nat.cast_zero,Nat.cast_succ]
    linear_combination ih (by omega) + (2*(t:ZMod (p^2))-1)*V p 0 t*h

lemma zero_sum (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    F p 0 m = 3*p := by
  have hz := ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)
  have h := first p m m hp hm le_rfl
  have he := congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
  push_cast at he
  have hx := unit_p hp hz (show 0 < 2 by decide) (by have := hp.two_le; omega)
  push_cast at hx
  have e : (2-(p:ZMod (p^2)))*V p 0 m = p := by
    linear_combination -h - V p 0 m *he
  have ep : 2 * V p 0 m = p := by
    apply hx.mul_left_cancel
    linear_combination ((p:ZMod (p^2))+2)*e + (V p 0 m+1)*hz
  apply hx.mul_left_cancel
  rw [F,Nat.cast_zero]
  linear_combination (7+2*(m:ZMod (p^2)))*ep - (p:ZMod (p^2))*he + hz

end SunPlus

namespace CubeSum

lemma minus_four (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (k : ℕ) (hk : k ≤ m) :
    (-4:ZMod p)^k * m.choose k = (Nat.centralBinom k:ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq m k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show k ≤ m by omega), Nat.cast_succ] at h
    have h0 := congrArg (Nat.cast : ℕ → ZMod p) hm
    rw [ZMod.natCast_self] at h0
    push_cast at h0
    have hb := congrArg (Nat.cast : ℕ → ZMod p) (Nat.succ_mul_centralBinom_succ k)
    push_cast at hb
    have he : ((k:ZMod p)+1) ≠ 0 := by
      rw [← Nat.cast_succ, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    apply mul_left_cancel₀ he
    rw [pow_succ]
    linear_combination (-4:ZMod p)^k*(-4)*h - hb +
      2*(2*(k:ZMod p)+1)*ih (by omega) + 2*(-4:ZMod p)^k*(m.choose k:ZMod p)*h0

end CubeSum

namespace SunPlus
open CubeSum

lemma reflect_step (p s i : ℕ) (hp : p.Prime) (hm : p=2*(s+1)+1) (hi : i < s) :
    let D := fun j : ℕ => 2*((j+1:ℕ):ZMod p)+1
    D i * red p (step p (s+1) (i+1)) = -D (s-1-i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have e := congrArg (Nat.cast : ℕ → ZMod p) hm
  rw [ZMod.natCast_self] at e
  have hu := unit_p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
    (show 0 < 2*(i+1)+1 by omega) (by omega)
  push_cast at hu e
  have h := congrArg (red p) (ZMod.mul_inv_of_unit _ (hu.pow 2))
  dsimp only
  rw [Nat.cast_succ (s-1-i),Nat.cast_sub (by omega : i ≤ s-1),Nat.cast_sub (by omega : 1 ≤ s)]
  simp only [step,map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat,map_natCast,map_one] at h ⊢
  push_cast at h ⊢
  let z := red p (((2*((i:ZMod (p^2))+1)+1)^2)⁻¹)
  have hh : (2*((i:ZMod p)+1)+1)^2 * z = 1 := h
  change _ * (-(4*((s:ZMod p)+1)+1-2*((i:ZMod p)+1))*
    (2*((s:ZMod p)+1)+1+2*((i:ZMod p)+1))*z) = _
  linear_combination 2*((i:ZMod p)+1)*hh +
    ((2*((i:ZMod p)+1)+1)*z*(4*((s:ZMod p)+1)+1+2*((i:ZMod p)+1))-1)*e

lemma reflect_prod (p s : ℕ) (hp : p.Prime) (hm : p=2*(s+1)+1) :
    red p (∏ i ∈ range s, step p (s+1) (i+1)) = (-1:ZMod p)^s := by
  let _ : Fact p.Prime := ⟨hp⟩
  let D := fun j : ℕ => 2*((j+1:ℕ):ZMod p)+1
  have h : (∏ i ∈ range s, D i) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i hi
    rw [mem_range] at hi
    have hu := unit_p hp (by simp : (p:ZMod p)^2=0)
      (show 0 < 2*(i+1)+1 by omega) (by omega)
    rw [Nat.cast_add_one,Nat.cast_mul,Nat.cast_ofNat] at hu
    exact hu.ne_zero
  apply mul_left_cancel₀ h
  rw [map_prod, ← prod_mul_distrib]
  trans ∏ i ∈ range s, -D (s-1-i)
  · exact prod_congr rfl fun i hi => reflect_step p s i hp hm (mem_range.mp hi)
  · rw [prod_neg,prod_range_reflect,card_range,mul_comm]

end SunPlus

namespace SunPlus
open CubeSum

lemma T_last (p m : ℕ) (hm : p=2*m+1) :
    T (ZMod (p^2)) p (2*m) = 1 := by
  rw [T,show range p = range (2*m+1) by rw [hm],sum_range_succ]
  have zero (n : ℕ) (hn : n ∈ range (2*m)) : B (ZMod (p^2)) (2*m) n = 0 := by
    simp [B,Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
  rw [sum_eq_zero zero]
  simp [B]

lemma X_last (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    red p (X (ZMod (p^2)) p m) = (-1:ZMod p)^m := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2:ZMod p) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by have := hp.two_le; omega))
  have h : (-4:ZMod p)^m = (-1:ZMod p)^m := by
    rw [show (-4:ZMod p)=(-1)*2^2 by norm_num, mul_pow, ← pow_mul,show 2*m=p-1 by omega,
      ZMod.pow_card_sub_one_eq_one h2,mul_one]
  rw [X,T_last p m hm,mul_one,map_mul,map_pow,map_neg,map_ofNat,map_pow,map_natCast,
    ← minus_four p m hp hm m le_rfl,Nat.choose_self,Nat.cast_one,mul_one,h,
    ← pow_mul,mul_comm m 2,pow_mul,neg_sq,one_pow,one_pow,mul_one]

lemma V_last (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    V p m m = -(p:ZMod (p^2)) := by
  have h1 : step p m 0 = (p:ZMod (p^2)) := by
    have h := congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
    push_cast at h
    have h1 : (1:ZMod (p^2))⁻¹ = 1 := by simpa only [one_mul] using ZMod.mul_inv_of_unit (1:ZMod (p^2)) isUnit_one
    simp only [step,Nat.cast_zero,mul_zero,sub_zero,add_zero,zero_add,one_pow,h1,mul_one]
    have hz := ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)
    linear_combination (2*(p:ZMod (p^2))+4*m+1)*h - 2*hz
  cases m with
  | zero => have := hp.two_le; omega
  | succ s =>
    rw [V,prod_range_succ',h1,← mul_assoc,mul_comm,← mul_neg_one]
    apply mul_p p hp
    rw [map_mul,X_last p (s+1) hp hm,reflect_prod p s hp hm,map_neg,map_one,pow_succ]
    rw [mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_sq, one_pow, one_pow,one_mul]

lemma last_sum (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    F p m m = 4*p := by
  have h := congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
  push_cast at h
  rw [F,V_last p m hp hm]
  linear_combination 11*(p:ZMod (p^2))*h - 11*ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)

end SunPlus

namespace SunPlus
open CubeSum
lemma last_pair (p m : ℕ) (hm : p=2*m+1) :
    M (ZMod (p^2)) p (2*m) = (2*(m:ZMod (p^2)))*T (ZMod (p^2)) p (2*m) := by
  rw [M,T, mul_sum,show range p = range (2*m+1) by rw [hm], sum_range_succ, sum_range_succ]
  have zero (n : ℕ) (hn : n ∈ range (2*m)) : B (ZMod (p^2)) (2*m) n = 0 := by
    simp [B,Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
  rw [sum_eq_zero (fun n hn => mul_eq_zero_of_right _ (zero n hn)),
    sum_eq_zero (fun n hn => mul_eq_zero_of_right _ (zero n hn))]
  push_cast
  rfl

def piece (p k : ℕ) : ZMod (p^2) :=
  (-4:ZMod (p^2))^k * (Nat.centralBinom k:ZMod (p^2))^2 *
  (20*M (ZMod (p^2)) p (2*k)+17*T (ZMod (p^2)) p (2*k))

lemma pieces (p m : ℕ) [hp : Fact p.Prime] (hm : p=2*m+1) :
    (∑ k ∈ range (m+1), piece p k) = (∑ k ∈ range (m+1), F p k 0) +
      10*(p:ZMod (p^2))*(legendreSym p (-1):ZMod (p^2)) := by
  rw [sum_range_succ,sum_range_succ,add_assoc]
  congr 1
  · apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    have h := moment p (2*k) hp.out (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)) (by omega)
    push_cast at h
    simp only [piece,F,V,range_zero,prod_empty,mul_one,X,Nat.cast_zero]
    linear_combination 10*(-4:ZMod (p^2))^k*(Nat.centralBinom k:ZMod (p^2))^2*h
  · have h : (p:ZMod (p^2))*X (ZMod (p^2)) p m = (p:ZMod (p^2))*(legendreSym p (-1):ZMod (p^2)) := by
      apply mul_p p hp.out
      rw [X_last p m hp.out hm,map_intCast,legendreSym.eq_pow,show p/2=m by omega]
      push_cast
      rfl
    have e := congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
    push_cast at e
    simp only [piece,F,V,range_zero,prod_empty,mul_one,X,Nat.cast_zero,last_pair p m hm]
    rw [X] at h
    linear_combination 10*h - 10*(-4:ZMod (p^2))^m*(Nat.centralBinom m:ZMod (p^2))^2*
      T (ZMod (p^2)) p (2*m)*e

lemma evaluate (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    ∑ k ∈ range (m+1), F p k 0 = 7*p := by
  have hm0 : 0 < m := by have := hp.two_le; omega
  rw [← diagonal p m m hp hm le_rfl,sum_range_succ,last_sum p m hp hm]
  have e : ∑ k ∈ range m, F p k m = F p 0 m := by
    exact sum_eq_single_of_mem 0 (mem_range.mpr hm0)
      (fun k hk hn => interior p m k hp hm (Nat.pos_of_ne_zero hn) (mem_range.mp hk))
  rw [e,zero_sum p m hp hm]
  ring

lemma five (p m : ℕ) [hp : Fact p.Prime] (hm : p=2*m+1) :
    (∑ n ∈ range p, ((20*(n:ℤ)+17)*OeisA179524.a n)) ≡
      (p:ℤ)*(10*legendreSym p (-1)+7) [ZMOD (p:ℤ)^2] := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat]
  rw [expand_sum p m hm (fun n => 20*(n:ZMod (p^2))+17)]
  trans ∑ k ∈ range (m+1), piece p k
  · apply sum_congr rfl
    intro k _
    simp only [piece,M,T,mul_sum,← sum_add_distrib,add_mul,mul_assoc]
  · rw [pieces p m hm,evaluate p m hp.out hm]
    ring
end SunPlus

namespace OpenProblemsAttempt
theorem solution (p : ℕ) [hp : Fact p.Prime] (_hp2 : p ≠ 2) :
    (∑ k ∈ Finset.range p, ((20 * (k : ℤ) + 17) * OeisA179524.a k)) ≡
      (p : ℤ) * (10 * legendreSym p (-1) + 7) [ZMOD (p : ℤ) ^ 2] := by
  have hh := hp.out.eq_two_or_odd.resolve_left _hp2
  exact SunPlus.five p (p/2) (by omega)
end OpenProblemsAttempt

