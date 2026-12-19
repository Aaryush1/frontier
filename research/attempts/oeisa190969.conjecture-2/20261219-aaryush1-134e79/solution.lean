import FormalConjectures.OEIS.«190969»

/-!
# A190969, conjecture 2 of Zhi-Wei Sun

This proof uses finite Clausen, Landen and Pfaff identities at three
different indices. First we obtain two deformation identities for
nilpotent variables. A degree bound and coefficient reflection remove
the nilpotence restriction. We then specialize at a quadratic element
whose minimal polynomial splits modulo p.

A newer Formal Conjectures snapshot credits a previous Lean proof
at PALOMAR-2026-12-04-000075. The derivation here is independent.
-/

open Finset

namespace CentralSquare

variable {R : Type*} [CommRing R]

def D (n : ℕ) (a : R) : R :=
  ∑ k ∈ range (n+1), (n.choose k : R) * (n+k).choose k * a^k

def E (n : ℕ) (t : R) : R :=
  ∑ k ∈ range (n+1), (n.choose k : R) * (n+k).choose k * (2*k).choose k * t^k

end CentralSquare

namespace CentralSquare

def dc (R : Type*) [CommRing R] (n k : ℕ) : R :=
  (n.choose k : R) * (n+k).choose k

def ec (R : Type*) [CommRing R] (n k : ℕ) : R :=
  dc R n k * (2*k).choose k

variable {R : Type*} [CommRing R]

lemma bm_up (R : Type*) [CommRing R] (n k : ℕ) :
    ((n : R)+1) * n.choose k = ((n : R)+1-k) * (n+1).choose k := by
  by_cases h : k ≤ n+1
  · have h₁ := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_succ_eq n k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h, Nat.cast_add, Nat.cast_one] at h₁
    simpa only [mul_comm] using h₁
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k), Nat.choose_eq_zero_of_lt (by omega : n+1 < k)]
    simp

lemma bm_diag (R : Type*) [CommRing R] (n k : ℕ) :
    ((n : R)+1) * n.choose k = ((k : R)+1) * (n+1).choose (k+1) := by
  have h₁ := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq n k)
  push_cast at h₁
  simpa only [mul_comm] using h₁

lemma dc_up (R : Type*) [CommRing R] (n k : ℕ) :
    ((n : R)+k+1) * dc R n k = ((n : R)+1-k) * dc R (n+1) k := by
  have h := bm_up R (n+k) k
  rw [Nat.cast_add] at h
  unfold dc
  rw [show n+1+k=n+k+1 by omega]
  linear_combination (n.choose k : R)*h + ((n+k+1).choose k : R)*bm_up R n k

lemma dc_diag (R : Type*) [CommRing R] (n k : ℕ) :
    ((n : R)+k+1) * ((n : R)+k+2) * dc R n k =
      ((k : R)+1)^2 * dc R (n+1) (k+1) := by
  have h := bm_up R (n+k) k
  have h' := bm_diag R (n+k+1) k
  push_cast at h h'
  unfold dc
  rw [show n+1+(k+1)=n+k+1+1 by omega]
  linear_combination ((n:R)+k+2) * (n.choose k : R) * h +
    ((n:R)+k+2) * ((n+k+1).choose k : R) * bm_diag R n k +
    ((k:R)+1) * ((n+1).choose (k+1) : R) * h'

lemma ec_up (R : Type*) [CommRing R] (n k : ℕ) :
    ((n : R)+k+1) * ec R n k = ((n : R)+1-k) * ec R (n+1) k := by
  unfold ec
  rw [← mul_assoc, dc_up, mul_assoc]

lemma cb_step (R : Type*) [CommRing R] (k : ℕ) :
    ((k : R)+1) * ((2*(k+1)).choose (k+1) : R) =
    2 * (2*(k : R)+1) * (2*k).choose k := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ k)
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.centralBinom] using h

lemma ec_diag (R : Type*) [CommRing R] (n k : ℕ) :
    2 * (2*(k:R)+1) * ((n : R)+k+1) * ((n : R)+k+2) * ec R n k =
      ((k : R)+1)^3 * ec R (n+1) (k+1) := by
  unfold ec
  linear_combination 2*(2*(k:R)+1)*((2*k).choose k : R)*dc_diag R n k -
    ((k:R)+1)^2 * dc R (n+1) (k+1) * cb_step R k

section domain
variable [IsDomain R] [CharZero R]

lemma dc_rec (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n k : ℕ) :
    ((n:R)+2) * dc R (n+2) (k+1) + ((n:R)+1) * dc R n (k+1) =
      (2*(n:R)+3) * (dc R (n+1) (k+1) + 2 * dc R (n+1) k) := by
  have h₁ := dc_up R (n+1) (k+1)
  have h₂ := dc_up R n (k+1)
  have h₃ := dc_diag R (n+1) k
  push_cast at h₁ h₂ h₃
  apply mul_left_cancel₀ (show ((n:R)+k+3)*((n:R)+k+2) ≠ 0 by exact_mod_cast
    (show (n+k+3)*(n+k+2) ≠ 0 by positivity))
  linear_combination (- (2*(n:R)+3)*((n:R)+k+2) + ((n:R)+1)*((n:R)+1-((k:R)+1)))*h₁ +
    ((n:R)+k+3)*((n:R)+1)*h₂ - 2*(2*(n:R)+3)*h₃

end domain
end CentralSquare

namespace CentralSquare
section domain
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

set_option maxHeartbeats 2500000 in
omit [CharZero R] in
private lemma collapse (a b x y z w u v : R)
    (hn : (a+b+1)*(a+b)*(a+b-1)*(2*(2*b-1)) ≠ 0)
    (h₁ : (a+b+1)*y = (a+1-b)*x)
    (h₂ : (a+b)*z = (a-b)*y)
    (h₃ : (a+b-1)*w = (a-1-b)*z)
    (h₄ : 2*(2*b-1)*(a+b)*(a+b+1)*u = b^3*x)
    (h₅ : (a+b-1)*v = (a+1-b)*u) :
    (2*a-1)*(a+1)^2*x + (2*a-1)*(3*a^2-1)*z + 4*(4*a^2-1)*(2*a-1)*v =
    (2*a+1)*(3*a^2-1)*y + 4*(4*a^2-1)*(2*a+1)*u + (2*a+1)*(a-1)^2*w := by
  apply mul_left_cancel₀ hn
  linear_combination
    2*(2*b-1)*(-(a+b)*(a+b-1)*(2*a+1)*(3*a^2-1) +
      ((a+b-1)*(2*a-1)*(3*a^2-1) - (2*a+1)*(a-1)^2*(a-1-b))*(a-b))*h₁ +
    2*(2*b-1)*(a+b+1)*
      ((a+b-1)*(2*a-1)*(3*a^2-1) - (2*a+1)*(a-1)^2*(a-1-b))*h₂ -
    2*(2*b-1)*(a+b+1)*(a+b)*(2*a+1)*(a-1)^2*h₃ +
    4*(4*a^2-1)*(- (a+b-1)*(2*a+1)+(2*a-1)*(a+1-b))*h₄ +
    2*(2*b-1)*(a+b+1)*(a+b)*4*(4*a^2-1)*(2*a-1)*h₅

set_option maxHeartbeats 1000000 in
lemma ec_rec (R : Type*) [CommRing R] [IsDomain R] [CharZero R] (n k : ℕ) :
    let a := (n:R)+2
    (2*a-1)*(a+1)^2 * ec R (n+3) (k+1) + (2*a-1)*(3*a^2-1) * ec R (n+1) (k+1) +
       4*(4*a^2-1)*(2*a-1) * ec R (n+1) k =
    (2*a+1)*(3*a^2-1) * ec R (n+2) (k+1) + 4*(4*a^2-1)*(2*a+1) * ec R (n+2) k +
       (2*a+1)*(a-1)^2 * ec R n (k+1) := by
  have h₁ := ec_up R (n+2) (k+1)
  have h₂ := ec_up R (n+1) (k+1)
  have h₃ := ec_up R n (k+1)
  have h₄ := ec_diag R (n+2) k
  have h₅ := ec_up R (n+1) k
  push_cast at h₁ h₂ h₃ h₄ h₅
  apply collapse ((n:R)+2) ((k:R)+1)
  · ring_nf
    norm_cast
    positivity
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₃
  · linear_combination h₄
  · linear_combination h₅

end domain
end CentralSquare

namespace CentralSquare

variable {R : Type*} [CommRing R]

lemma dc_sum (n : ℕ) (a : R) (N : ℕ) (h : n < N) :
    (∑ k ∈ range N, dc R n k * a^k) = D n a := by
  unfold D
  symm
  refine sum_subset (range_mono h) ?_
  intro k _ hk
  have : n < k := by simp at hk; omega
  simp [Nat.choose_eq_zero_of_lt this]

lemma ec_sum (n : ℕ) (a : R) (N : ℕ) (h : n < N) :
    (∑ k ∈ range N, ec R n k * a^k) = E n a := by
  unfold E
  symm
  refine sum_subset (range_mono h) ?_
  intro k _ hk
  have : n < k := by simp at hk; omega
  simp [Nat.choose_eq_zero_of_lt this]

lemma dc_tail (n : ℕ) (a : R) (N : ℕ) (h : n ≤ N) :
    (∑ k ∈ range N, dc R n (k+1) * a^(k+1)) = D n a - 1 := by
  rw [eq_sub_iff_add_eq, ← dc_sum n a (N+1) (by omega), sum_range_succ']
  simp [dc]

lemma ec_tail (n : ℕ) (a : R) (N : ℕ) (h : n ≤ N) :
    (∑ k ∈ range N, ec R n (k+1) * a^(k+1)) = E n a - 1 := by
  rw [eq_sub_iff_add_eq, ← ec_sum n a (N+1) (by omega), sum_range_succ']
  simp [ec, dc]

variable [IsDomain R] [CharZero R]

set_option maxHeartbeats 700000 in
lemma D_rec (n : ℕ) (a : R) :
    ((n:R)+2) * D (n+2) a + ((n:R)+1) * D n a =
      (2*(n:R)+3) * (1+2*a) * D (n+1) a := by
  have h : ∑ k ∈ range (n+2),
      (((n:R)+2) * (dc R (n+2) (k+1)*a^(k+1)) +
       ((n:R)+1) * (dc R n (k+1)*a^(k+1)) -
       (2*(n:R)+3) * (dc R (n+1) (k+1)*a^(k+1)) -
       (2*(n:R)+3)*2*a * (dc R (n+1) k*a^k)) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    simp only [pow_succ]
    linear_combination a^k*a * dc_rec R n k
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  rw [dc_tail _ _ _ (by omega), dc_tail _ _ _ (by omega), dc_tail _ _ _ (by omega),
      dc_sum _ _ _ (by omega)] at h
  linear_combination h

set_option maxHeartbeats 1400000 in
lemma E_rec (n : ℕ) (x : R) :
    let a := (n:R)+2
    let q := (4*a^2-1)*(1+4*x) - a^2
    (2*a-1)*(a+1)^2 * E (n+3) x + (2*a-1)*q * E (n+1) x =
      (2*a+1)*q * E (n+2) x + (2*a+1)*(a-1)^2 * E n x := by
  let a := (n:R)+2
  have h : ∑ k ∈ range (n+3),
      ((2*a-1)*(a+1)^2 * (ec R (n+3) (k+1) * x^(k+1)) +
       (2*a-1)*(3*a^2-1) * (ec R (n+1) (k+1) * x^(k+1)) +
       4*(4*a^2-1)*(2*a-1)*x * (ec R (n+1) k * x^k) -
       (2*a+1)*(3*a^2-1) * (ec R (n+2) (k+1) * x^(k+1)) -
       4*(4*a^2-1)*(2*a+1)*x * (ec R (n+2) k * x^k) -
       (2*a+1)*(a-1)^2 * (ec R n (k+1) * x^(k+1))) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    have he := ec_rec R n k
    dsimp only at he
    simp only [pow_succ]
    unfold a
    linear_combination x^k*x * he
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h
  rw [ec_tail _ _ _ (by omega), ec_tail _ _ _ (by omega), ec_tail _ _ _ (by omega),
      ec_tail _ _ _ (by omega), ec_sum _ _ _ (by omega), ec_sum _ _ _ (by omega)] at h
  dsimp only
  unfold a at h
  linear_combination h

end CentralSquare

namespace CentralSquare

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 900000 in
private lemma square_step (a b U V W Y : R)
    (h₁ : (b+1)*U + b*W = (2*b+1)*(1+2*a)*V)
    (h₂ : b*V + (b-1)*Y = (2*b-1)*(1+2*a)*W) :
    let q := (4*b^2-1)*(1+4*(a*(1+a))) - b^2
    (2*b-1)*(b+1)^2 * U^2 + (2*b-1)*q * W^2 =
      (2*b+1)*q * V^2 + (2*b+1)*(b-1)^2 * Y^2 := by
  dsimp only
  linear_combination
    (2*b-1)*((b+1)*U+(2*b+1)*(1+2*a)*V-b*W)*h₁ -
    (2*b+1)*((b-1)*Y+(2*b-1)*(1+2*a)*W-b*V)*h₂

set_option maxHeartbeats 1500000 in
theorem clausen_domain [IsDomain R] [CharZero R] (n : ℕ) (a : R) :
    D n a ^ 2 = E n (a * (1+a)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [D, E]
    | 1 => norm_num [D, E, sum_range_succ, Nat.choose]; ring
    | 2 => norm_num [D, E, sum_range_succ, Nat.choose]; ring
    | n+3 =>
      have h := square_step a ((n:R)+2) (D (n+3) a) (D (n+2) a) (D (n+1) a) (D n a)
        (by have h₁ := D_rec (n+1) a; push_cast at h₁; linear_combination h₁)
        (by linear_combination D_rec n a)
      dsimp only at h
      rw [ih (n+1) (by omega), ih (n+2) (by omega), ih n (by omega)] at h
      have he := E_rec n (a * (1+a))
      dsimp only at he
      have hn : (2*((n:R)+2)-1)*((n:R)+2+1)^2 ≠ 0 := by
        ring_nf
        norm_cast
        positivity
      exact mul_left_cancel₀ hn (add_right_cancel (h.trans he.symm))

/-- Finite Clausen identity, proved over the integral polynomial ring and
then specialized. This also works when the target has zero divisors. -/
theorem clausen (n : ℕ) (a : R) :
    D n a ^ 2 = E n (a * (1+a)) := by
  let f := Polynomial.eval₂RingHom (Int.castRingHom R) a
  have h := congrArg f (clausen_domain n (Polynomial.X : Polynomial ℤ))
  have hx : f Polynomial.X = a := Polynomial.eval₂_X _ _
  simpa only [D, E, map_pow, map_sum, map_add, map_mul, map_natCast, map_one, hx] using h

end CentralSquare

namespace CentralSquare

variable {R : Type*} [CommRing R]

def H (m : ℕ) (a : R) : R :=
  ∑ k ∈ range (m+1), (m.choose k : R)^2 * a^k

section Polynomial
open Polynomial

lemma coeff_linear (m k : ℕ) (z : R) (hk : k ≤ m) :
    ((C z * X + 1)^m).coeff k = z^k * (m.choose k : R) := by
  rw [add_pow, finsetSum_coeff]
  have he (j : ℕ) : (C z * X)^j * 1^(m-j) * (m.choose j : R[X]) =
      C (z^j * (m.choose j:R)) * X^j := by
    rw [one_pow, mul_one, map_mul, map_pow, C_eq_natCast, mul_pow]
    ring
  simp_rw [he, coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem k (mem_range_succ_iff.mpr hk)]
  · simp
  · intro j hj h
    simp [Ne.symm h]

lemma landen (m : ℕ) (z : R) :
    H m (z^2) =
      ∑ k ∈ range (m+1), (m.choose k : R) * ((2*k).choose k : R) *
        z^k * ((1-z)^2)^(m-k) := by
  trans (((C z * X + 1)^m) * ((X + C z)^m)).coeff m
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, H]
    apply sum_congr rfl
    intro i hi
    have h := mem_range_succ_iff.mp hi
    rw [coeff_linear m i z h, coeff_X_add_C_pow, Nat.sub_sub_self h, Nat.choose_symm h]
    ring
  · rw [← mul_pow, show (C z * X + 1) * (X + C z) =
          C z * (X+1)^2 + C ((1-z)^2) * X by simp only [map_pow, map_sub, map_one]; ring,
        add_pow, finsetSum_coeff]
    apply sum_congr rfl
    intro k hk
    have h := mem_range_succ_iff.mp hk
    have he : (C z * (X+1)^2)^k * (C ((1-z)^2) * X)^(m-k) * (m.choose k:R[X]) =
        C ((m.choose k : R) * z^k * ((1-z)^2)^(m-k)) * ((X+1)^(2*k) * X^(m-k)) := by
      rw [mul_pow, mul_pow, map_mul, map_mul, C_eq_natCast, pow_mul]
      simp only [map_pow]
      ring
    rw [he, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega), Nat.sub_sub_self h,
      coeff_X_add_one_pow]
    ring

end Polynomial

end CentralSquare

namespace CentralSquare

variable {R : Type*} [CommRing R]

open Polynomial in
lemma pfaff (m : ℕ) (z : R) :
    D m z = ∑ k ∈ range (m+1), (m.choose k:R)^2 * z^k * (1+z)^(m-k) := by
  trans (((X+C z)^m) * ((X + C (1+z))^m)).coeff m
  · rw [map_add, map_one, add_comm (1 : R[X]), ← add_assoc, add_pow (X+C z) 1, mul_sum, finsetSum_coeff, D]
    apply sum_congr rfl
    intro k hk
    rw [one_pow, mul_one, ← mul_assoc, ← pow_add, ← C_eq_natCast, coeff_mul_C,
      coeff_X_add_C_pow, Nat.add_sub_cancel_left, Nat.choose_symm_add]
    ring
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← sum_range_reflect (fun k => (m.choose k:R)^2 * z^k * (1+z)^(m-k))]
    apply sum_congr rfl
    intro k hk
    have h := mem_range_succ_iff.mp hk
    rw [Nat.add_sub_cancel, coeff_X_add_C_pow, coeff_X_add_C_pow, Nat.sub_sub_self h, Nat.choose_symm h]
    ring

lemma D_flip (m : ℕ) (a : R) :
    D m (-1-a) = (-1)^m * D m a := by
  rw [pfaff, pfaff, mul_sum, ← sum_range_reflect (fun k =>
       (m.choose k:R)^2 * (-1-a)^k * (1+(-1-a))^(m-k))]
  apply sum_congr rfl
  intro k hk
  have h := mem_range_succ_iff.mp hk
  rw [Nat.add_sub_cancel, Nat.sub_sub_self h, Nat.choose_symm h,
      show -1-a = (-1)*(1+a) by ring, show 1+(-1)*(1+a) = (-1)*a by ring,
      mul_pow, mul_pow]
  rw [show (-1:R)^m = (-1)^k * (-1)^(m-k) by rw [← pow_add, Nat.add_sub_of_le h]]
  ring

lemma D_recip (m : ℕ) {u w : R} (h : u*w=1) :
    D m (-u) = (-u)^m * H m (1-w) := by
  rw [pfaff, H, mul_sum, ← sum_range_reflect (fun k =>
       (-u)^m*((m.choose k:R)^2 * (1-w)^k))]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range_succ_iff.mp hk
  have he : 1 + -u = (-u)*(1-w) := by linear_combination -h
  rw [Nat.add_sub_cancel, Nat.choose_symm hk', he, mul_pow]
  rw [show (-u)^m = (-u)^k * (-u)^(m-k) by rw [← pow_add, Nat.add_sub_of_le hk']]
  ring

end CentralSquare

open Finset
namespace SunLift
open CentralSquare

variable {R : Type} [CommRing R]

def N (p : ℕ) := (p^3-1)/2
def M (p m : ℕ) := p^3-1-m

def Q (r a b : ℕ) (z : R) : R :=
  ∑ i ∈ range r, (a.choose i:R) * (b.choose i:R) * z^i

def hQ (m a b : ℕ) (z v : R) : R :=
  ∑ i ∈ range (m+1), (a.choose i:R) * (b.choose i:R) * z^i * v^(m-i)

def hW (p m : ℕ) (z v : R) : R :=
  hQ m m (N p) z v * hQ m (M p m) (N p) z v - (hQ m (N p) (N p) z v)^2

def Wd (p m : ℕ) (z : R) : R := hW p m z 1

def hDelta (p m : ℕ) (z v : R) : R :=
  ∑ i ∈ range (m+1), (((m.choose i:R) * ((M p m).choose i:R) -
    ((N p).choose i:R)^2) * ((2*i).choose i:R)) * z^i * v^(m-i)

def delta (p m : ℕ) (t : R) : R := hDelta p m (-t) 1
def T (p m : ℕ) (z : R) : R := hDelta p m (-z) ((1-z)^2)

def baseE (p m : ℕ) (t : R) : R :=
  ∑ i ∈ range (m+1), ((N p).choose i:R)^2 * ((2*i).choose i:R) * (-t)^i

end SunLift

namespace SunLift
open CentralSquare
variable {R : Type} [CommRing R]

lemma eqN (p m : ℕ) (hm : p=2*m+1) : 2*N p+1 = p^3 := by
  have h : p^3=2*(4*m^3+6*m^2+3*m)+1 := by rw [hm]; ring
  unfold N
  omega

lemma eqM (p m : ℕ) (hm : p=2*m+1) : m+M p m+1 = p^3 := by
  have h : p ≤ p^3 := Nat.le_self_pow (by decide : 3 ≠ 0) _
  unfold M
  omega

lemma small_unit (p : ℕ) (hp : p.Prime) (hz : (p:R)^3=0)
    (i : ℕ) (hi : 0 < i) (hl : i < p) : IsUnit (i:R) := by
  have h := ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hl)).symm.pow_right 3).cast
    (R:=R)
  rwa [Nat.cast_pow,hz,isCoprime_zero_right] at h

lemma unit_two (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0) :
    IsUnit (2:R) := by
  have := hp.two_le
  simpa using small_unit p hp hz 2 (by omega) (by omega)

lemma choose_step (n i : ℕ) :
    ((i:R)+1)*n.choose (i+1) = ((n:R)-i)*n.choose i := by
  by_cases hi : i ≤ n
  · have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq n i)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_add_one] at h
    simpa only [mul_comm] using h
  rw [Nat.choose_eq_zero_of_lt (by omega : n < i+1), Nat.choose_eq_zero_of_lt (by omega : n < i)]
  simp

lemma choose_diff (n i : ℕ) (t : R) (ht : 2*(n:R)+1=t) :
    2*((i:R)+1)*(n.choose (i+1):R) = (t-2*i-1)*n.choose i := by
  linear_combination 2*choose_step (R:=R) n i + (n.choose i:R)*ht

lemma three_rows (p m : ℕ) (hm : p=2*m+1) (hz : (p:R)^3=0) :
    2*(m:R)+1=p ∧ 2*(M p m:R)+1 = -(p:R) ∧ 2*(N p:R)+1 = 0 := by
  have h1 := congrArg (Nat.cast : ℕ → R) hm
  have h2 := congrArg (Nat.cast : ℕ → R) (eqN p m hm)
  have h3 := congrArg (Nat.cast : ℕ → R) (eqM p m hm)
  push_cast at h1 h2 h3
  rw [hz] at h2 h3
  exact ⟨h1.symm, by linear_combination 2*h3 + h1, h2⟩

lemma central_N (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (i : ℕ) (hi : i < p) :
    (-4:R)^i * ((N p).choose i:R) = ((2*i).choose i:R) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs := choose_diff (N p) i 0 (three_rows p m hm hz).2.2
    have hc := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ i)
    push_cast at hc
    have hu : IsUnit ((i:R)+1) := by simpa using small_unit p hp hz (i+1) (by omega) hi
    apply hu.mul_left_cancel
    rw [pow_succ]
    change _ = ((i:R)+1)*((i+1).centralBinom:R)
    rw [hc]
    change _ = 2*(2*(i:R)+1)*((2*i).choose i:R)
    rw [← ih (by omega)]
    linear_combination -2*(-4:R)^i * hs

lemma mirror (p : ℕ) (hp : p.Prime) (hz : (p:R)^3=0)
    (n a : ℕ) (ha : n+a+1=p^3) (i : ℕ) (hi : i < p) :
    (a.choose i:R) = (-1)^i * ((n+i).choose i:R) := by
  have h := congrArg (Nat.cast : ℕ → R) ha
  push_cast at h
  rw [hz] at h
  induction i with
  | zero => simp
  | succ i ih =>
    have hu : IsUnit ((i:R)+1) := by simpa using small_unit p hp hz (i+1) (by omega) hi
    apply hu.mul_left_cancel
    have he := bm_diag R (n+i) i
    rw [Nat.cast_add] at he
    rw [choose_step, ih (by omega), pow_succ, ← Nat.add_assoc]
    linear_combination ((-1:R)^i * ((n+i).choose i:R))*h - (-1:R)^i*he

lemma closeness (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (i : ℕ) (hi : i < p) :
    (p:R) ∣ (m.choose i:R) - ((N p).choose i:R) ∧
    (p:R)^2 ∣ (m.choose i:R) + ((M p m).choose i:R) - 2*((N p).choose i:R) := by
  induction i with
  | zero => simp; ring_nf; simp
  | succ i ih =>
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih (by omega)
    obtain ⟨h₁,h₂,h₃⟩ := three_rows p m hm hz
    have ha := choose_diff (N p) i _ h₃
    have hb := choose_diff m i _ h₁
    have hc := choose_diff (M p m) i _ h₂
    have hs : IsUnit ((i:R)+1) := by simpa using small_unit p hp hz (i+1) (by omega) hi
    have h := (unit_two p m hp hm hz).mul hs
    constructor
    · apply h.dvd_mul_left.mp
      exact ⟨(m.choose i:R)-(2*(i:R)+1)*u, by linear_combination hb-ha-(2*(i:R)+1)*hu⟩
    · apply h.dvd_mul_left.mp
      refine ⟨2*u-(2*(i:R)+1)*v, ?_⟩
      linear_combination hb+hc-2*ha+2*(p:R)*hu-(2*(i:R)+1+p)*hv - v*hz

end SunLift

namespace SunLift
variable {R : Type} [CommRing R]

lemma vanish {p x y : R} (hz : p^3=0) (hx : p ∣ x) (hy : p^2 ∣ y) : x*y=0 := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  rw [mul_mul_mul_comm, ← pow_succ', hz, zero_mul]

lemma vanish₂ {p x y : R} (hz : p^3=0) (hx : p^2 ∣ x) (hy : p^2 ∣ y) : x*y=0 :=
  vanish hz ((dvd_pow_self _ (by decide : 2≠0)).trans hx) hy

lemma high_div (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (i : ℕ) (hi : i < p) (hl : m < i) : (p:R) ∣ ((N p).choose i:R) := by
  have hd := (closeness p m hp hm hz i hi).1
  rwa [Nat.choose_eq_zero_of_lt hl, Nat.cast_zero, zero_sub, dvd_neg] at hd

lemma delta_div (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (i : ℕ) (hi : i < p) :
    (p:R)^2 ∣ (m.choose i:R)*((M p m).choose i:R) - ((N p).choose i:R)^2 := by
  obtain ⟨hd,he⟩ := closeness p m hp hm hz i hi
  rw [show (m.choose i:R)*((M p m).choose i:R)-((N p).choose i:R)^2 =
    (m.choose i:R)*((m.choose i:R)+((M p m).choose i:R)-2*((N p).choose i:R)) -
    ((m.choose i:R)-((N p).choose i:R))^2 by ring]
  exact dvd_sub (dvd_mul_of_dvd_right he _) (pow_dvd_pow_of_dvd hd _)

lemma delta_dvd (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0) (z : R) :
    (p:R)^2 ∣ delta p m z := by
  unfold delta hDelta
  apply dvd_sum
  intro i hi
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (delta_div p m hp hm hz i (by have := mem_range.mp hi; omega)) _) _) _

lemma Q_prefix (p m : ℕ) (hm : p=2*m+1) (a : ℕ) (z : R) :
    Q p m a z = Q (m+1) m a z := by
  symm
  apply sum_subset (range_mono (by omega))
  intro i hi h
  rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at h; omega : m < i),
    Nat.cast_zero, zero_mul, zero_mul]

lemma Q_H (p m : ℕ) (hm : p=2*m+1) (z : R) : Q p m m z = CentralSquare.H m z := by
  rw [Q_prefix p m hm, Q, CentralSquare.H]
  simp only [sq]

def U (p m : ℕ) (z : R) := Q p m (N p) z - Q p (N p) (N p) z
def V (p m : ℕ) (z : R) :=
  Q p m (N p) z + Q p (M p m) (N p) z - 2 * Q p (N p) (N p) z
def Y (p m : ℕ) (z : R) := Q p m m z - 2 * Q p m (N p) z + Q p (N p) (N p) z

lemma moment_dvd (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0) (z : R) :
    (p:R) ∣ U p m z ∧ (p:R)^2 ∣ V p m z ∧ (p:R)^2 ∣ Y p m z := by
  simp only [U,V,Y,Q,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine ⟨dvd_sum ?_,dvd_sum ?_,dvd_sum ?_⟩
  · intro i hi
    rw [← sub_mul, ← sub_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (closeness p m hp hm hz i
      (mem_range.mp hi)).1 _) _
  · intro i hi
    obtain ⟨u,hu⟩ := (closeness p m hp hm hz i (mem_range.mp hi)).2
    exact ⟨u*((N p).choose i:R)*z^i, by linear_combination ((N p).choose i:R)*z^i*hu⟩
  · intro i hi
    have hd := (closeness p m hp hm hz i (mem_range.mp hi)).1
    convert dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) (z^i) using 1
    ring

lemma row_identities (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0) (z : R) :
    let P := Q p (N p) (N p) z
    Q p m m z = P+2*U p m z+Y p m z ∧
    Q p (M p m) (M p m) z = P-2*U p m z+2*V p m z+Y p m z ∧
    Q p m (M p m) z = P+V p m z-Y p m z := by
  dsimp only
  constructor
  · unfold U Y
    ring
  simp only [U,V,Y,Q,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine ⟨sum_congr rfl ?_, sum_congr rfl ?_⟩
  · intro i hi
    obtain ⟨hd,he⟩ := closeness p m hp hm hz i (mem_range.mp hi)
    have hbc : (p:R) ∣ ((M p m).choose i:R) - (m.choose i:R) := by
      have h := dvd_sub ((dvd_pow_self _ (by decide : 2≠0)).trans he) (dvd_mul_of_dvd_right hd (2:R))
      convert h using 1
      ring
    linear_combination z^i * vanish hz hbc he
  · intro i hi
    obtain ⟨hd,he⟩ := closeness p m hp hm hz i (mem_range.mp hi)
    linear_combination z^i * vanish hz hd he

end SunLift

namespace SunLift

variable {R : Type} [CommRing R]

lemma Q_scale (m a b : ℕ) (z v : R) :
    hQ m a b (z*v) v = v^m * Q (m+1) a b z := by
  rw [hQ, Q, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [mul_pow]
  conv_rhs => rw [show v^m = v^i * v^(m-i) by
    rw [← pow_add,Nat.add_sub_of_le (mem_range_succ_iff.mp hi)]]
  ring

lemma W_expand (p m : ℕ) (z : R) :
    Wd p m z = Q (m+1) m (N p) z * Q (m+1) (M p m) (N p) z -
    Q (m+1) (N p) (N p) z ^ 2 := by
  simp only [Wd,hW,hQ,Q,one_pow,mul_one]

lemma W_scale (p m : ℕ) (z v : R) :
    hW p m (z*v) v = v^(2*m) * Wd p m z := by
  rw [hW, Q_scale, Q_scale, Q_scale, W_expand]
  ring

lemma T_scale (p m : ℕ) (z t : R) (ht : t*(1-z)^2=z) :
    T p m z = ((1-z)^2)^m * delta p m t := by
  rw [T, delta, hDelta, hDelta, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [one_pow,mul_one,show -z = -t*(1-z)^2 by rw [neg_mul,ht],mul_pow]
  conv_rhs => rw [show ((1-z)^2)^m = ((1-z)^2)^i * ((1-z)^2)^(m-i) by
    rw [← pow_add,Nat.add_sub_of_le (mem_range_succ_iff.mp hi)]]
  ring

lemma W_full (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0) (z : R) :
    Wd p m z = Q p m (N p) z * Q p (M p m) (N p) z - Q p (N p) (N p) z ^ 2 := by
  let α := Q p (N p) (N p) z - Q (m+1) (N p) (N p) z
  have hα : (p:R)^2 ∣ α := by
    unfold α Q
    rw [← sum_sdiff_eq_sub (range_mono (show m+1 ≤ p by omega))]
    refine dvd_sum ?_
    intro i hi
    simp only [mem_sdiff,mem_range] at hi
    have h := high_div p m hp hm hz i hi.1 (by omega)
    rw [← sq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h 2) _
  have hC : Q p (M p m) (N p) z - Q (m+1) (M p m) (N p) z = 2*α := by
    unfold α Q
    rw [← sum_sdiff_eq_sub (range_mono (show m+1 ≤ p by omega)),
      ← sum_sdiff_eq_sub (range_mono (show m+1 ≤ p by omega)), mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [mem_sdiff,mem_range] at hi
    have he := (closeness p m hp hm hz i hi.1).2
    rw [Nat.choose_eq_zero_of_lt (by omega : m < i), Nat.cast_zero, zero_add] at he
    linear_combination z^i * vanish hz (high_div p m hp hm hz i hi.1 (by omega)) he
  have hv := vanish hz (moment_dvd p m hp hm hz z).1 hα
  have hsq := vanish₂ hz hα hα
  unfold U α at hv
  unfold α at hsq hC
  rw [W_expand, ← Q_prefix p m hm]
  linear_combination -Q p m (N p) z * hC - 2*hv - hsq

lemma W_formula (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0) (z : R) :
    Wd p m z = Q p (N p) (N p) z * V p m z - U p m z ^ 2 := by
  rw [W_full p m hp hm hz]
  obtain ⟨hu,hv,_⟩ := moment_dvd p m hp hm hz z
  have h := vanish hz hu hv
  unfold U V at h ⊢
  linear_combination h

lemma W_dvd (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0) (z : R) :
    (p:R)^2 ∣ Wd p m z := by
  rw [W_formula p m hp hm hz]
  obtain ⟨hu,hv,_⟩ := moment_dvd p m hp hm hz z
  exact dvd_sub (dvd_mul_of_dvd_right hv _) (pow_dvd_pow_of_dvd hu _)

lemma W_identity (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0) (z : R) :
    4*Wd p m z = (Q p m m z * Q p (M p m) (M p m) z - Q p (N p) (N p) z ^ 2) +
      (Q p m (M p m) z ^ 2 - Q p (N p) (N p) z ^ 2) := by
  obtain ⟨ha,hb,hc⟩ := row_identities p m hp hm hz z
  rw [W_formula p m hp hm hz, ha,hb,hc]
  obtain ⟨hu,hv,hy⟩ := moment_dvd p m hp hm hz z
  linear_combination -4*vanish hz hu hv - 2*vanish₂ hz hy hy - vanish₂ hz hv hv

end SunLift

namespace SunLift
open CentralSquare
variable {R : Type} [CommRing R]

lemma range_cut (n p : ℕ) (f : ℕ → R) (ha : ∀ i, n < i → f i = 0)
    (hb : ∀ i, p ≤ i → f i = 0) :
    (∑ i ∈ range (n+1), f i) = ∑ i ∈ range p, f i := by
  rcases le_total (n+1) p with h|h
  · apply sum_subset (range_mono h)
    intro i _ hi
    exact ha i (by simp only [mem_range] at hi; omega)
  · symm
    apply sum_subset (range_mono h)
    intro i _ hi
    exact hb i (by simp only [mem_range] at hi; omega)

lemma nil_HQ (p n : ℕ) (z : R) (h : z^p=0) : H n z = Q p n n z := by
  rw [H, range_cut n p]
  · simp only [Q,sq]
  · intro i hi
    simp [Nat.choose_eq_zero_of_lt hi]
  · intro i hi
    rw [pow_eq_zero_of_le hi h, mul_zero]

lemma nil_DQ (p : ℕ) (hp : p.Prime) (hz : (p:R)^3=0)
    (n a : ℕ) (ha : n+a+1=p^3) (z : R) (h : z^p=0) :
    D n (-z) = Q p n a z := by
  rw [D, range_cut n p]
  · apply sum_congr rfl
    intro i hi
    rw [mirror p hp hz n a ha i (mem_range.mp hi), neg_pow]
    ring
  · intro i hi
    simp [Nat.choose_eq_zero_of_lt hi]
  · intro i hi
    rw [neg_pow,pow_eq_zero_of_le hi h,mul_zero,mul_zero]

lemma nil_mirror (p : ℕ) (hp : p.Prime) (hz : (p:R)^3=0)
    (n a : ℕ) (ha : n+a+1=p^3) (z : R) (h : z^p=0) :
    D a z = D n z := by
  have h' : (-z)^p=0 := by rw [neg_pow,h,mul_zero]
  have ha' : a+n+1=p^3 := by rw [Nat.add_comm a n,ha]
  nth_rw 1 [← neg_neg z]
  nth_rw 2 [← neg_neg z]
  rw [nil_DQ p hp hz n a ha _ h',nil_DQ p hp hz a n ha' _ h', Q, Q]
  apply sum_congr rfl
  intro i hi
  rw [mul_comm (a.choose i:R)]

lemma main_DQ (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0) (z : R) :
    D m (-z) = Q p m (M p m) z := by
  rw [Q_prefix p m hm, D, Q]
  apply sum_congr rfl
  intro i hi
  rw [mirror p hp hz m _ (eqM p m hm) i (by have := mem_range.mp hi; omega), neg_pow]
  ring

lemma base_delta (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0) (z : R) :
    E m z - baseE p m z = delta p m z := by
  rw [E, baseE, delta, hDelta, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [mirror p hp hz m _ (eqM p m hm) i (by have := mem_range.mp hi; omega),
    neg_pow,one_pow]
  have hs : ((-1:R)^i)^2 = 1 := by
    rw [← pow_mul,mul_comm i 2,pow_mul,neg_sq,one_pow,one_pow]
  linear_combination -((m.choose i:R)*((m+i).choose i:R)*((2*i).choose i:R)*z^i)*hs

lemma base_nil (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (z : R) (h : z^p=0) : E (N p) z = baseE p m z := by
  have ha : N p + N p + 1 = p^3 := by rw [← two_mul,eqN p m hm]
  rw [E, range_cut (N p) p]
  · trans ∑ i ∈ range p, ((N p).choose i:R)^2*((2*i).choose i:R)*(-z)^i
    · apply sum_congr rfl
      intro i hi
      rw [neg_pow]
      have hs : ((-1:R)^i)^2 = 1 := by
        rw [← pow_mul,mul_comm i 2,pow_mul,neg_sq,one_pow,one_pow]
      linear_combination -(((N p).choose i:R)*((2*i).choose i:R)*(-1:R)^i*z^i) *
        mirror p hp hz (N p) (N p) ha i (mem_range.mp hi) -
        ((N p).choose i:R)*((N p+i).choose i:R)*((2*i).choose i:R)*z^i*hs
    · symm
      apply sum_subset (range_mono (by omega))
      intro i hi hl
      simp only [mem_range] at hi hl
      have hc : (p:R) ∣ ((2*i).choose i:R) :=
        Nat.cast_dvd_cast (hp.dvd_choose hi (by omega) (by omega))
      have hd := high_div p m hp hm hz i hi (by omega)
      rw [mul_comm _ ((2*i).choose i:R),vanish hz hc (pow_dvd_pow_of_dvd hd 2),zero_mul]
  · intro i hi
    simp [Nat.choose_eq_zero_of_lt hi]
  · intro i hi
    rw [pow_eq_zero_of_le hi h,mul_zero]

lemma pair_clausen (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (z : R) (hzp : z^p=0) :
    Q p m (M p m) z ^ 2 - Q p (N p) (N p) z ^ 2 = delta p m (-z*(1-z)) := by
  have ha : N p + N p + 1 = p^3 := by rw [← two_mul,eqN p m hm]
  have hn : (-z*(1-z))^p=0 := by rw [mul_pow,neg_pow,hzp,mul_zero,zero_mul]
  rw [← main_DQ p m hp hm hz, ← nil_DQ p hp hz _ _ ha _ hzp,
    clausen, clausen, ← sub_eq_add_neg,base_nil p m hp hm hz _ hn,
    base_delta p m hp hm hz]

end SunLift

namespace SunLift
open CentralSquare
variable {R : Type} [CommRing R]

lemma pref_mod (p : ℕ) (hp : p.Prime) (z : R) (hzp : z^p=0) : (p:R) ∣ (1-z)^p-1 := by
  have h := hp.dvd_add_pow_sub_pow_of_dvd (-z) 1 (r:=(p:R))
    (by rw [neg_pow,hzp,mul_zero]; exact dvd_zero _) (dvd_mul_right _ _)
  rwa [add_comm, ← sub_eq_add_neg, one_pow] at h

lemma pref_shrink (p m : ℕ) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (x y : R) (hu : IsUnit x) (hx : (p:R) ∣ x^p-1) (hy : (p:R)^2 ∣ y) :
    x^(p^3-1)*y = x^(2*m)*y := by
  have hd : (p:R) ∣ x^(p^3) - x^p := by
    have h₁ := hx.trans (sub_dvd_pow_sub_pow _ _ (p^2))
    rw [← pow_mul,one_pow,show p*p^2=p^3 by ring] at h₁
    simpa only [sub_sub_sub_cancel_right] using dvd_sub h₁ hx
  apply hu.mul_left_cancel
  rw [← mul_assoc, ← mul_assoc _ _ y, ← pow_succ', ← pow_succ', ← hm,
    Nat.sub_add_cancel (show 1 ≤ p^3 from Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega)))]
  exact sub_eq_zero.mp (by rw [← sub_mul]; exact vanish hz hd hy)

lemma pfaff_inverse (n : ℕ) (z t : R) (ht : t*(1-z)=z) :
    H n z = (1-z)^n * D n t := by
  rw [H,pfaff,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hu : (1+t)*(1-z)=1 := by linear_combination ht
  rw [show (1-z)^n = (1-z)^i*(1-z)^(n-i) by
    rw [← pow_add,Nat.add_sub_of_le (mem_range_succ_iff.mp hi)]]
  calc
    _ = (n.choose i:R)^2*(t*(1-z))^i*((1+t)*(1-z))^(n-i) := by rw [ht,hu,one_pow,mul_one]
    _ = _ := by rw [mul_pow,mul_pow]; ring

lemma pair_pfaff (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (z : R) (hzp : z^p=0) :
    Q p m m z * Q p (M p m) (M p m) z - Q p (N p) (N p) z ^ 2 = T p m z := by
  have hu := IsNilpotent.isUnit_one_sub (show IsNilpotent z from ⟨p,hzp⟩)
  obtain ⟨t,ht⟩ := (hu.dvd : (1-z) ∣ z)
  have ht' : t*(1-z)=z := by rw [mul_comm,← ht]
  have htp : t^p=0 := by
    apply (hu.pow p).mul_right_cancel
    rw [zero_mul, ← mul_pow, ht', hzp]
  have ht2 : t*(1+t)*(1-z)^2=z := by
    rw [pow_two, mul_mul_mul_comm t, ht']
    have h : (1+t)*(1-z)=1 := by linear_combination ht'
    rw [h,mul_one]
  have htp2 : (t*(1+t))^p=0 := by rw [mul_pow,htp,zero_mul]
  rw [← nil_HQ p _ _ hzp, ← nil_HQ p _ _ hzp, ← nil_HQ p _ _ hzp,
    pfaff_inverse m z t ht', pfaff_inverse (M p m) z t ht', pfaff_inverse (N p) z t ht',
    nil_mirror p hp hz m _ (eqM p m hm) t htp,mul_mul_mul_comm,
    ← pow_add, ← sq, mul_pow, ← pow_mul, show m+M p m=p^3-1 by have := eqM p m hm; omega,
    show N p * 2=p^3-1 by have := eqN p m hm; omega, ← mul_sub, clausen, clausen,
    base_nil p m hp hm hz _ htp2, base_delta p m hp hm hz,
    pref_shrink p m hm hz _ _ hu (pref_mod p hp z hzp) (delta_dvd p m hp hm hz _),
    T_scale p m z _ ht2, pow_mul]
  
end SunLift

namespace SunLift
open CentralSquare
variable {R : Type} [CommRing R]

lemma landen_Q (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (x w : R) (hw : w*(1-x)^2 = -4*x) (hu : ∀ i, p ≤ i → i ≤ n → x^i = 0) :
    H n (x^2) = ((1-x)^2)^n * Q p n (N p) w := by
  rw [landen, range_cut n p]
  · rw [Q,mul_sum]
    apply sum_congr rfl
    intro i hi
    by_cases h : i ≤ n
    · rw [← central_N p m hp hm hz i (mem_range.mp hi)]
      calc
        _ = (n.choose i:R)*((N p).choose i:R)*(-4*x)^i*((1-x)^2)^(n-i) := by
          rw [mul_pow]; ring
        _ = _ := by
          rw [← hw,mul_pow]
          conv_rhs => rw [show ((1-x)^2)^n=((1-x)^2)^i*((1-x)^2)^(n-i) by
            rw [← pow_add, Nat.add_sub_of_le h]]
          ring
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < i)]
  · intro i hi
    simp [Nat.choose_eq_zero_of_lt hi]
  · intro i hi
    by_cases h : i ≤ n
    · rw [hu i hi h,mul_zero,zero_mul]
    · simp [Nat.choose_eq_zero_of_lt (by omega : n < i)]

lemma pair_landen (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (x : R) (hxp : x^p=0) :
    Q p m m (x^2) * Q p (M p m) (M p m) (x^2) - Q p (N p) (N p) (x^2) ^ 2 =
    hW p m (-4*x) ((1-x)^2) := by
  have hu := (IsNilpotent.isUnit_one_sub (show IsNilpotent x from ⟨p,hxp⟩)).pow 2
  obtain ⟨w,hw⟩ := (hu.dvd : (1-x)^2 ∣ -4*x)
  have hw' : w*(1-x)^2 = -4*x := by rw [mul_comm,← hw]
  have hx : (x^2)^p=0 := by rw [← pow_mul,mul_comm 2 p,pow_mul,hxp,zero_pow (by decide : 2≠0)]
  have hL (n : ℕ) := landen_Q p m n hp hm hz x w hw' (fun i hi _ => pow_eq_zero_of_le hi hxp)
  have hv : (p:R) ∣ ((1-x)^2)^p-1 := by
    have h := (pref_mod p hp x hxp).trans (sub_dvd_pow_sub_pow _ _ 2)
    rwa [one_pow,← pow_mul,mul_comm p 2,pow_mul] at h
  rw [← nil_HQ p _ _ hx, ← nil_HQ p _ _ hx, ← nil_HQ p _ _ hx, hL, hL, hL,
    mul_mul_mul_comm, ← pow_add, mul_pow _ _ 2, ← pow_mul _ _ 2,
    show m+M p m=p^3-1 by have := eqM p m hm; omega,
    show N p * 2=p^3-1 by have := eqN p m hm; omega, ← mul_sub,
    ← W_full p m hp hm hz, pref_shrink p m hm hz _ _ hu hv (W_dvd p m hp hm hz _), ← hw',
    W_scale]

lemma first_nil (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (z : R) (hzp : z^p=0) :
    4*Wd p m z = delta p m (-z*(1-z)) + T p m z := by
  rw [W_identity p m hp hm hz, pair_pfaff p m hp hm hz z hzp, pair_clausen p m hp hm hz z hzp,
    add_comm]

lemma second_nil (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (x : R) (hxp : x^p=0) :
    T p m (x^2) = hW p m (-4*x) ((1-x)^2) := by
  have hx : (x^2)^p=0 := by rw [← pow_mul,mul_comm 2 p,pow_mul,hxp,zero_pow (by decide : 2≠0)]
  rw [← pair_pfaff p m hp hm hz _ hx, pair_landen p m hp hm hz x hxp]

end SunLift

namespace SunLift
open Polynomial
variable {R : Type} [CommRing R]

def Pal (n : ℕ) (f : R[X]) : Prop := f.natDegree ≤ n ∧ f.reflect n = f

namespace Pal
variable {n k : ℕ} {f g : R[X]}

lemma mul (hf : Pal n f) (hg : Pal k g) : Pal (n+k) (f*g) :=
  ⟨natDegree_mul_le_of_le hf.1 hg.1, by rw [reflect_mul f g hf.1 hg.1,hf.2,hg.2]⟩

lemma sub (hf : Pal n f) (hg : Pal n g) : Pal n (f-g) :=
  ⟨natDegree_sub_le _ _ |>.trans (max_le hf.1 hg.1), by rw [reflect_sub,hf.2,hg.2]⟩

lemma pow (hf : Pal n f) (i : ℕ) : Pal (i*n) (f^i) := by
  induction i with
  | zero =>
    rw [zero_mul,pow_zero]
    exact ⟨by simp, by rw [reflect_one, pow_zero]⟩
  | succ i ih =>
    rw [Nat.succ_mul,pow_succ]
    exact ih.mul hf

lemma nat (a : ℕ) : Pal 0 (a:R[X]) :=
  ⟨by simp, by rw [← C_eq_natCast,reflect_C,pow_zero,mul_one]⟩

lemma minus (hf : Pal n f) : Pal n (-f) :=
  ⟨by rw [natDegree_neg]; exact hf.1, by rw [reflect_neg,hf.2]⟩

lemma sum (s : Finset ℕ) (u : ℕ → R[X]) (hu : ∀ i ∈ s, Pal n (u i)) :
    Pal n (∑ i ∈ s, u i) := by
  refine ⟨natDegree_sum_le_of_forall_le s u (fun i hi => (hu i hi).1), ?_⟩
  ext j
  rw [coeff_reflect,finsetSum_coeff,finsetSum_coeff]
  apply sum_congr rfl
  intro i hi
  rw [← coeff_reflect, (hu i hi).2]

lemma hmono (hf : Pal n f) (hg : Pal n g) (m i : ℕ) (hi : i ≤ m)
    {r : R[X]} (hr : Pal 0 r) : Pal (m*n) (r*f^i*g^(m-i)) := by
  have h := (hr.mul (hf.pow i)).mul (hg.pow (m-i))
  rwa [zero_add, ← Nat.add_mul, Nat.add_sub_of_le hi] at h

lemma self_X (i : ℕ) : Pal (i+i) ((X:R[X])^i) := by
  constructor
  · exact natDegree_pow_le.trans (by have := natDegree_X_le (R:=R); nlinarith)
  · rw [reflect_monomial, revAt_le (by omega), Nat.add_sub_cancel]

lemma anti_sq (i : ℕ) : Pal (i+i) ((1-(X:R[X])^i)^2) := by
  have hh : (1-(X:R[X])^i).natDegree ≤ i := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (by simp) (natDegree_pow_le.trans (by have := natDegree_X_le (R:=R); nlinarith))
  have ha : reflect i (1-(X:R[X])^i) = -(1-X^i) := by
    rw [reflect_sub,reflect_one,reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero]
    ring
  rw [sq]
  exact ⟨natDegree_mul_le_of_le hh hh, by rw [reflect_mul _ _ hh hh,ha,neg_mul_neg]⟩

lemma hQ_pal (m a b : ℕ) (hf : Pal n f) (hg : Pal n g) :
    Pal (m*n) (hQ m a b f g) := by
  apply sum
  intro i hi
  exact hmono hf hg m i (mem_range_succ_iff.mp hi) ((nat _).mul (nat _))

lemma hW_pal (p m : ℕ) (hf : Pal n f) (hg : Pal n g) :
    Pal (m*n+m*n) (hW p m f g) := by
  rw [hW,sq]
  exact ((hQ_pal _ _ _ hf hg).mul (hQ_pal _ _ _ hf hg)).sub
    ((hQ_pal _ _ _ hf hg).mul (hQ_pal _ _ _ hf hg))

lemma hDelta_pal (p m : ℕ) (hf : Pal n f) (hg : Pal n g) :
    Pal (m*n) (hDelta p m f g) := by
  apply sum
  intro i hi
  apply hmono hf hg m i (mem_range_succ_iff.mp hi)
  apply mul (k:=0)
  · exact ((nat _).mul (nat _)).sub ((nat _).pow 2)
  · exact nat _

lemma pal_landen (p m : ℕ) :
    Pal (4*m) (T p m ((X:R[X])^2) - hW p m (-4*X) ((1-X)^2)) := by
  apply sub
  · rw [T, Nat.mul_comm 4 m]
    exact hDelta_pal p m (self_X 2).minus (anti_sq 2)
  · have hx : Pal 2 (X:R[X]) := by simpa using (self_X (R:=R) 1)
    have hv : Pal 2 ((1-X:R[X])^2) := by simpa using (anti_sq (R:=R) 1)
    have hh : Pal 0 (-4:R[X]) := (nat 4).minus
    rw [show 4*m=m*2+m*2 by omega]
    exact hW_pal p m (hh.mul hx) hv

end Pal

end SunLift

namespace SunLift
open Polynomial
variable {R : Type} [CommRing R]

lemma hmono_le {d m i : ℕ} {r z v : R[X]} (hr : r.natDegree ≤ 0)
    (hz : z.natDegree ≤ d) (hv : v.natDegree ≤ d) (hi : i ≤ m) :
    (r*z^i*v^(m-i)).natDegree ≤ m*d := by
  have h := natDegree_mul_le_of_le (natDegree_mul_le_of_le hr
    (natDegree_pow_le_of_le i hz)) (natDegree_pow_le_of_le (m-i) hv)
  rwa [zero_add,← Nat.add_mul,Nat.add_sub_of_le hi] at h

lemma hdelta_le (p m : ℕ) {z v : R[X]} (hz : z.natDegree ≤ 2) (hv : v.natDegree ≤ 2) :
    (hDelta p m z v).natDegree ≤ m*2 := by
  unfold hDelta
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply hmono_le _ hz hv (mem_range_succ_iff.mp hi)
  apply natDegree_mul_le_of_le (m:=0) (n:=0)
  · apply natDegree_sub_le_of_le (m:=0) (n:=0)
    · exact natDegree_mul_le_of_le (m:=0) (n:=0) (by simp) (by simp)
    · exact natDegree_pow_le_of_le 2 (m:=0) (by simp)
  · simp

lemma Q_le (a b m : ℕ) : (Q (m+1) a b (X:R[X])).natDegree ≤ m := by
  unfold Q
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hd : (((a.choose i:R[X]) * (b.choose i:R[X]))).natDegree ≤ 0 :=
    natDegree_mul_le_of_le (m:=0) (n:=0) (by simp) (by simp)
  apply (natDegree_mul_le_of_le hd
    (natDegree_pow_le_of_le i (natDegree_X_le (R:=R)))).trans
  simpa using mem_range_succ_iff.mp hi

def relA (p m : ℕ) (z : R) := 4*Wd p m z - (delta p m (-z*(1-z)) + T p m z)
def relB (p m : ℕ) (x : R) := T p m (x^2) - hW p m (-4*x) ((1-x)^2)

lemma degree_A (p m : ℕ) : (relA p m (X:R[X])).natDegree ≤ 2*m := by
  have hw : (Wd p m (X:R[X])).natDegree ≤ 2*m := by
    rw [W_expand, two_mul]
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le_of_le (Q_le ..) (Q_le ..))
      (by rw [sq]; exact natDegree_mul_le_of_le (Q_le ..) (Q_le ..)))
  have hX := natDegree_X_le (R:=R)
  have hX' : (1-(X:R[X])).natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (max_le (by simp) hX)
  have hmain : (4*Wd p m (X:R[X])).natDegree ≤ 2*m :=
    natDegree_mul_le.trans (by rw [natDegree_ofNat,zero_add]; exact hw)
  refine (natDegree_sub_le _ _).trans (max_le hmain ((natDegree_add_le _ _).trans ?_))
  rw [mul_comm 2 m]
  have ha : (-(-(X:R[X])*(1-X))).natDegree ≤ 2 := by
    rw [natDegree_neg,neg_mul,natDegree_neg]
    exact natDegree_mul_le_of_le hX hX'
  have hb : (-(X:R[X])).natDegree ≤ 2 := by rw [natDegree_neg]; omega
  exact max_le (hdelta_le p m ha (v:=1) (by simp))
    (hdelta_le p m hb (natDegree_pow_le_of_le 2 hX'))

lemma map_A {S : Type} [CommRing S] (f : R →+* S) (p m : ℕ) (z : R) :
    f (relA p m z) = relA p m (f z) := by
  simp only [relA, Wd, hW, hQ, delta, T, hDelta, map_sub, map_add, map_mul,
    map_sum, map_neg, map_pow, map_natCast, map_one, map_ofNat]

lemma map_B {S : Type} [CommRing S] (f : R →+* S) (p m : ℕ) (z : R) :
    f (relB p m z) = relB p m (f z) := by
  simp only [relB, hW, hQ, T, hDelta, map_sub, map_mul,
    map_sum, map_neg, map_pow, map_natCast, map_one, map_ofNat]

lemma low_coeff_zero {p : ℕ} {f : R[X]} (h : X^p ∣ f) {i : ℕ} (hi : i<p) :
    f.coeff i = 0 := by
  obtain ⟨g,rfl⟩ := h
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma nil_characteristic (p : ℕ) (hs : (p:R)^3=0) :
    (p:AdjoinRoot ((X:R[X])^p))^3=0 := by
  have h := congrArg ((AdjoinRoot.mk ((X:R[X])^p)).comp C) hs
  simpa only [map_pow, map_natCast, map_zero] using h

lemma nil_X (p : ℕ) :
    (AdjoinRoot.mk ((X:R[X])^p) X)^p=0 := by
  rw [← map_pow,AdjoinRoot.mk_eq_zero]

lemma extend_delta (p m : ℕ) (hm : p=2*m+1)
    (h : ∀ {R : Type} [CommRing R], (p:R)^3=0 → ∀ z : R, z^p=0 →
      4*Wd p m z = delta p m (-z*(1-z)) + T p m z)
    {S : Type} [CommRing S] (hs : (p:S)^3=0) (z : S) :
    4*Wd p m z = delta p m (-z*(1-z)) + T p m z := by
  have hd : (X:S[X])^p ∣ relA p m X := by
    rw [← AdjoinRoot.mk_eq_zero, map_A, relA, sub_eq_zero]
    exact h (nil_characteristic p hs) _ (nil_X _)
  have he : relA p m (X:S[X]) = 0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i < p
    · exact low_coeff_zero hd hi
    · exact coeff_eq_zero_of_natDegree_lt ((degree_A p m).trans_lt (by omega))
  have hv := congrArg (evalRingHom z) he
  rw [map_A, show evalRingHom z X = z from eval_X, map_zero, relA, sub_eq_zero] at hv
  exact hv

lemma extend_landen (p m : ℕ) (hm : p=2*m+1)
    (h : ∀ {R : Type} [CommRing R], (p:R)^3=0 → ∀ x : R, x^p=0 →
      T p m (x^2) = hW p m (-4*x) ((1-x)^2))
    {S : Type} [CommRing S] (hs : (p:S)^3=0) (x : S) :
    T p m (x^2) = hW p m (-4*x) ((1-x)^2) := by
  have hd : (X:S[X])^p ∣ relB p m X := by
    rw [← AdjoinRoot.mk_eq_zero, map_B, relB, sub_eq_zero]
    exact h (nil_characteristic p hs) _ (nil_X _)
  have hp : Pal (4*m) (relB p m (X:S[X])) := Pal.pal_landen p m
  have he : relB p m (X:S[X]) = 0 := by
    ext i
    rw [coeff_zero]
    by_cases hi : i < p
    · exact low_coeff_zero hd hi
    by_cases hj : i ≤ 4*m
    · rw [← hp.2, coeff_reflect, revAt_le hj]
      exact low_coeff_zero hd (by omega)
    · exact coeff_eq_zero_of_natDegree_lt (hp.1.trans_lt (by omega))
  have hv := congrArg (evalRingHom x) he
  rw [map_B, show evalRingHom x X = x from eval_X, map_zero, relB, sub_eq_zero] at hv
  exact hv

end SunLift

namespace SunLift
open CentralSquare
variable {R : Type} [CommRing R]

lemma split_seven (p m : ℕ) [Fact p.Prime] (hm : p=2*m+1)
    (h7 : p%7 ∈ ({1,2,4}:Finset ℕ)) :
    (-7 : ZMod p)^m = 1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  simp only [mem_insert,mem_singleton] at h7
  have hres : legendreSym 7 p = 1 := by
    have hn : (p:ZMod 7) ≠ 0 := by
      rw [← ZMod.natCast_mod p 7]
      rcases h7 with h|h|h <;> rw [h] <;> decide
    rw [legendreSym.eq_one_iff' 7 hn, ← ZMod.natCast_mod p 7]
    rcases h7 with h|h|h
    · rw [h]; exact ⟨1,by decide⟩
    · rw [h]; exact ⟨3,by decide⟩
    · rw [h]; exact ⟨2,by decide⟩
  have hneg : legendreSym p (-7) = 1 := by
    rw [legendreSym.at_neg hp2,ZMod.χ₄_eq_neg_one_pow (show p%2=1 by omega)]
    rw [legendreSym.quadratic_reciprocity' hp2 (by decide : 7≠2),mul_comm (p/2),
      pow_mul,show (-1:ℤ)^(7/2) = -1 by decide] at hres
    exact hres
  have he := legendreSym.eq_pow p (-7)
  rw [hneg, show p / 2 = m by omega] at he
  push_cast at he
  exact he.symm

lemma split_cast (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (h7 : p%7 ∈ ({1,2,4}:Finset ℕ)) :
    (p:R) ∣ (-7:R)^m-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h : (p:ℤ) ∣ (-7:ℤ)^m-1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [split_seven p m hm h7,sub_self]
  simpa only [Int.cast_natCast,Int.cast_sub,Int.cast_pow,Int.cast_neg,Int.cast_ofNat,
    Int.cast_one] using Int.cast_dvd_cast (α:=R) _ _ h

lemma split_unit (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (x : R) (hx : x^2=3*x-4) : IsUnit (1-x) := by
  have h₂ := unit_two p m hp hm hz
  have h₄ : IsUnit (4:R) := by rw [show (4:R)=2^2 by ring]; exact h₂.pow _
  have he : (1-x)^2*(-x)=4 := by linear_combination -(x+1)*hx
  rw [← he] at h₄
  exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (isUnit_of_mul_isUnit_left h₄)

lemma split_power (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (h7 : p%7 ∈ ({1,2,4}:Finset ℕ)) (x : R) (hx : x^2=3*x-4) :
    (p:R) ∣ (1-x)^(2*m)-1 := by
  let u := 1-x
  have hs : (1+(u+u))^2 = -7 := by unfold u; linear_combination 4*hx
  obtain ⟨q,hq⟩ := split_cast (R:=R) p m hp hm h7
  have hd : (1+(u+u))^p - (1+(u+u)) = (p:R)*(q*(1+(u+u))) := by
    conv_lhs => lhs; arg 2; rw [hm]
    rw [pow_succ,pow_mul,hs]
    linear_combination (1+(u+u))*hq
  obtain ⟨a,ha⟩ := exists_add_pow_prime_eq hp 1 (u+u)
  obtain ⟨b,hb⟩ := exists_add_pow_prime_eq hp u u
  rw [one_pow] at ha
  apply (split_unit p m hp hm hz x hx).dvd_mul_left.mp
  change (p:R) ∣ u*(u^(2*m)-1)
  rw [mul_sub, mul_one,← pow_succ',← hm]
  apply (unit_two p m hp hm hz).dvd_mul_left.mp
  refine ⟨q*(1+(u+u)) - (u+u)*a-u*u*b, ?_⟩
  linear_combination hd-ha-hb

lemma absorb (p : R) (hz : p^3=0) (L y : R) (hL : p ∣ L-1) (hy : p^2 ∣ y) (n : ℕ) :
    L^n * y = y := by
  have h := hL.trans (sub_dvd_pow_sub_pow _ _ n)
  rw [one_pow] at h
  have he := vanish hz h hy
  rwa [sub_mul,one_mul,sub_eq_zero] at he

end SunLift

namespace SunLift
open CentralSquare
variable {R : Type} [CommRing R]

lemma form_identity (p P U V Y L : R) (hz : p^3=0)
    (hu : p ∣ U) (hv : p^2 ∣ V) (hy : p^2 ∣ Y) (hl : p ∣ L-1)
    (h : P+2*U+Y = L*(P+U)) :
    (P+2*U+Y)^2 - L^4*(P+V-Y)^2 = -2*(P*V-U^2) := by
  let r := L-1
  have hR : L=1+r := by unfold r; ring
  have hr : p ∣ r := hl
  rw [hR] at h
  have hrp : p^2 ∣ r*P-U := by
    have h₁ : r*P-U = Y-r*U := by linear_combination -h
    rw [h₁,pow_two]
    rw [pow_two] at hy
    exact dvd_sub hy (mul_dvd_mul hr hu)
  have hr₃ : r^3=0 := by
    obtain ⟨a,ha⟩ := hr
    rw [ha,mul_pow,hz,zero_mul]
  have hL : L^4=1+4*r+6*r^2 := by
    rw [hR]
    linear_combination (4+r)*hr₃
  have h₁ : (P+2*U+Y)^2=P^2+4*P*U+2*P*Y+4*U^2 := by
    linear_combination 4*vanish hz hu hy + vanish₂ hz hy hy
  have h₂ : (P+V-Y)^2=P^2+2*P*(V-Y) := by
    linear_combination vanish₂ hz (dvd_sub hv hy) (dvd_sub hv hy)
  rw [h₁,h₂,mul_add,absorb p hz L (2*P*(V-Y)) hl (dvd_mul_of_dvd_right (dvd_sub hv hy) _) 4,hL]
  linear_combination 4*P*h + 4*vanish hz hu hrp -
    6*vanish hz (dvd_add (dvd_mul_of_dvd_left hr P) hu) hrp

lemma scaled_H (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (x : R) (hx : x^2=3*x-4) (hl : (p:R) ∣ (1-x)^(2*m)-1) :
    H m (x^2)^2 - ((1-x)^(2*m))^4*D m (-x^2)^2 = -2*Wd p m (x^2) := by
  have hw : x^2*(1-x)^2 = -4*x := by linear_combination (x^2+x)*hx
  have h := landen_Q p m m hp hm hz x (x^2) hw (by intros; omega)
  rw [← pow_mul, ← Q_H p m hm] at h
  obtain ⟨ha,_,hc⟩ := row_identities p m hp hm hz (x^2)
  rw [ha,show Q p m (N p) (x^2) = Q p (N p) (N p) (x^2)+U p m (x^2) by unfold U; ring] at h
  rw [← Q_H p m hm,main_DQ p m hp hm hz,ha,hc,W_formula p m hp hm hz]
  obtain ⟨hu,hv,hy⟩ := moment_dvd p m hp hm hz (x^2)
  exact form_identity _ _ _ _ _ _ hz hu hv hy hl h

lemma cm_shrink (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (x : R) (hx : x^2=3*x-4) (hl : (p:R) ∣ (1-x)^(2*m)-1) :
    T p m (x^2) = Wd p m (x^2) ∧ delta p m (-16:R)=3*Wd p m (x^2) := by
  have hw : x^2*(1-x)^2 = -4*x := by linear_combination (x^2+x)*hx
  have hb := extend_landen p m hm (fun h => second_nil p m hp hm h) hz x
  rw [← hw,W_scale,show ((1-x)^2)^(2*m) = ((1-x)^(2*m))^2 by rw [← pow_mul, ← pow_mul, mul_comm 2 (2*m)],
    absorb _ hz _ _ hl (W_dvd p m hp hm hz _) 2] at hb
  have ha := extend_delta p m hm (fun h => first_nil p m hp hm h) hz (x^2)
  have hnorm : -(x^2)*(1-x^2) = -16 := by linear_combination (x^2+3*x+4)*hx
  rw [hnorm,hb] at ha
  exact ⟨hb,by linear_combination -ha⟩

end SunLift

namespace SunLift
open CentralSquare
variable {R : Type} [CommRing R]

lemma cm_value (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (h7 : p%7 ∈ ({1,2,4}:Finset ℕ)) (x : R) (hx : x^2=3*x-4) :
    ∃ t : R, 256*t = (4-x)^4 ∧ baseE p m t = baseE p m (-16:R) := by
  have hu : 1-x^2 = (1-x)^4 := by linear_combination -(x^2-x-0)*hx
  have hn : -(x^2)*(1-x^2) = -16 := by linear_combination (x^2+3*x+4)*hx
  have hunit := split_unit p m hp hm hz x hx
  have hi : IsUnit (1-x^2) := by rw [hu]; exact hunit.pow _
  obtain ⟨q,hq⟩ := (hi.dvd : (1-x^2) ∣ x^2)
  have hq' : q*(1-x^2) = x^2 := by rw [mul_comm,← hq]
  let t := q*(1+q)
  have ht : t*(1-x^2)^2=x^2 := by
    have hh : (1+q)*(1-x^2)=1 := by linear_combination hq'
    unfold t
    rw [pow_two (1-x^2), mul_mul_mul_comm, hq', hh, mul_one]
  refine ⟨t,?_,?_⟩
  · apply (hi.pow 2).mul_right_cancel
    rw [mul_assoc (256:R),ht]
    linear_combination (-x^6+13*x^5-51*x^4+19*x^3+196*x^2+16*x-64)*hx
  let L := (1-x)^(2*m)
  have hl : (p:R) ∣ L-1 := split_power p m hp hm hz h7 x hx
  have huL : ((1-x^2)^2)^m=L^4 := by
    unfold L
    rw [hu,← pow_mul,← pow_mul,← pow_mul]
    congr 1
    ring
  obtain ⟨hw,hd⟩ := cm_shrink p m hp hm hz x hx hl
  have hdt : delta p m t = Wd p m (x^2) := by
    rw [T_scale p m (x^2) t ht,huL,absorb _ hz _ _ hl (delta_dvd p m hp hm hz _) 4] at hw
    exact hw
  have he := scaled_H p m hp hm hz x hx hl
  change H m (x^2)^2 - L^4 * D m (-x^2)^2 = _ at he
  rw [pfaff_inverse m _ q hq',mul_pow,clausen,clausen,← sub_eq_add_neg,hn,
    ← pow_mul (1-x^2) m 2,mul_comm m 2,pow_mul (1-x^2) 2 m,huL] at he
  change L^4 * E m t - L^4 * E m (-16:R) = _ at he
  have hb₁ := base_delta p m hp hm hz t
  have hb₂ := base_delta p m hp hm hz (-16:R)
  rw [hdt] at hb₁
  rw [hd] at hb₂
  have hs := absorb _ hz _ _ hl (W_dvd p m hp hm hz (x^2)) 4
  have hlu : IsUnit L := hunit.pow _
  apply (hlu.pow 4).mul_left_cancel
  linear_combination he - L^4*hb₁ + L^4*hb₂ + 2*hs

end SunLift

namespace SunLift
open OeisA190969
variable {R : Type} [CommRing R]

abbrev QR (R : Type*) [CommRing R] := QuadraticAlgebra R (-4) 3

lemma qroot : (QuadraticAlgebra.omega : QR R)^2 = 3*QuadraticAlgebra.omega-4 := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  rw [map_neg, map_ofNat, map_ofNat]
  ring

def qproj : QR R →+ R where
  toFun z := z.im
  map_zero' := rfl
  map_add' _ _ := rfl

lemma qproj_baseE (p m : ℕ) : qproj (baseE p m (-16 : QR R)) = 0 := by
  have he : (algebraMap R (QR R)) (baseE p m (-16:R)) = baseE p m (-16:QR R) := by
    simp only [baseE, map_sum, map_mul, map_pow, map_natCast, map_neg, map_ofNat]
  rw [← he]
  rfl

lemma alpha_proj (n : ℕ) :
    ((QuadraticAlgebra.omega+1 : QR R)^n).im = (a n:R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [OeisA190969.a, QuadraticAlgebra.im_one]
  | one => simp [OeisA190969.a, QuadraticAlgebra.im_one]
  | more n h0 h1 =>
    let z := (QuadraticAlgebra.omega:QR R)
    have hh : (z+1)^2=5*(z+1)-8 := by
      have h : z^2 = 3*z-4 := qroot
      linear_combination h
    have he : (z+1)^(n+2) = 5*(z+1)^(n+1)-8*(z+1)^n := by
      rw [pow_add, hh, pow_succ]; ring
    rw [he, OeisA190969.a]
    unfold z
    simp [h0,h1, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]


lemma scaled_base (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^3=0)
    (t z : R) (ht : 256*t=(z+1)^4) (k : ℕ) (hk : k ≤ m) :
    (-4096:R)^k * (((N p).choose k:R)^2 * ((2*k).choose k:R) * (-t)^k) =
    (z+1)^(4*k) * ((2*k).choose k:R)^3 := by
  have h := central_N p m hp hm hz k (by omega)
  rw [pow_mul (z+1),← ht, ← h,show (-4096:R)^k = (-256)^k*((-4)^k)^2 by
    rw [← pow_mul, mul_comm k 2, pow_mul,← mul_pow]; ring]
  rw [show (256*t)^k = (-256:R)^k * (-t)^k by rw [← mul_pow]; ring]
  ring

lemma proj_term (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (hzp : (p : QR (ZMod (p^3)))^3 = 0)
    (t : QR (ZMod (p^3))) (ht : 256*t = (QuadraticAlgebra.omega+1)^4)
    (k : ℕ) (hk : k ≤ m) :
    qproj (((N p).choose k:QR (ZMod (p^3))) ^ 2 *
      ((2*k).choose k:QR (ZMod (p^3))) * (-t)^k) =
      (a (4*k):ZMod (p^3))*((2*k).choose k : ZMod (p^3))^3 * ((-4096:ZMod (p^3))^k)⁻¹ := by
  have hz : (p:ZMod (p^3))^3=0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hi : IsUnit (-4096:ZMod (p^3)) := by
    rw [show (-4096:ZMod (p^3))=-(2^12) by ring]
    exact ((unit_two p m hp hm hz).pow 12).neg
  have he := scaled_base p m hp hm hzp t QuadraticAlgebra.omega ht k hk
  let f := algebraMap (ZMod (p^3)) (QR (ZMod (p^3)))
  have hsc (b : ZMod (p^3)) (q : QR (ZMod (p^3))) : qproj (f b * q) = b*qproj q := by
    change (algebraMap _ _ b * q).im = b*q.im
    simp
  have eq : (-4096:QR (ZMod (p^3)))^k = f ((-4096:ZMod (p^3))^k) := by simp [f, map_ofNat]
  have ec : ((2*k).choose k : QR (ZMod (p^3)))^3 = f (((2*k).choose k : ZMod (p^3))^3) := by
    simp [f]
  have hg := congrArg (qproj (R:=ZMod (p^3))) he
  rw [eq,hsc,ec,mul_comm _ (f _),hsc] at hg
  change _ = _ * ((QuadraticAlgebra.omega+1:QR (ZMod (p^3)))^(4*k)).im at hg
  rw [alpha_proj] at hg
  apply (hi.pow k).mul_left_cancel
  rw [hg, mul_left_comm, ZMod.mul_inv_of_unit _ (hi.pow k), mul_one, mul_comm]


theorem main_sum (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (h7 : p%7 ∈ ({1,2,4}:Finset ℕ)) : sMod p 3 = 0 := by
  have hz : (p:ZMod (p^3))^3=0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hzp : (p:QR (ZMod (p^3)))^3=0 := by
    simpa using congrArg (algebraMap (ZMod (p^3)) (QR (ZMod (p^3)))) hz
  let z : QR (ZMod (p^3)) := QuadraticAlgebra.omega
  have hx : (3-z)^2=3*(3-z)-4 := by
    have hh : z^2=3*z-4 := qroot
    linear_combination hh
  obtain ⟨t,ht,he⟩ := cm_value p m hp hm hzp h7 _ hx
  rw [show 4-(3-z)=z+1 by ring] at ht
  have hg := congrArg (qproj (R:=ZMod (p^3))) he
  rw [qproj_baseE,baseE,map_sum] at hg
  unfold sMod
  rw [← hg]
  symm
  trans ∑ k ∈ range (m+1), (a (4*k):ZMod (p^3))*((2*k).choose k : ZMod (p^3))^3 *
    ((-4096:ZMod (p^3))^k)⁻¹
  · exact sum_congr rfl fun k hk => proj_term p m hp hm hzp t ht k (mem_range_succ_iff.mp hk)
  · refine sum_subset (range_mono (by omega)) ?_
    intro k hk h
    simp only [mem_range] at hk h
    have hd : p ∣ (2*k).choose k := hp.dvd_choose hk (by omega) (by omega)
    have hd3 : p^3 ∣ ((2*k).choose k)^3 := pow_dvd_pow_of_dvd hd _
    rw [← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).mpr hd3, mul_zero, zero_mul]

end SunLift

open OeisA190969
namespace OpenProblemsAttempt

theorem solution (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (h7 : p % 7 ∈ ({1, 2, 4} : Finset ℕ)) : sMod p 3 = 0 := by
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two hp2
  exact SunLift.main_sum p m hp hm h7

end OpenProblemsAttempt

