import FormalConjectures.OEIS.«79727»

/-!
# Peter Bala's conjecture 3 for OEIS A079727

Write m = (p−1)/2 and N = (p²−1)/2. Let G, H, K be the zeroth,
first and second moments of the cubed central binomial coefficients.

1. In CentralSquare, a finite Clausen identity and a Landen transformation
   in a quadratic algebra yield the vanishing of the normalized block sums
   modulo p². In BalaCubic a bilinear recurrence then shows that H(m)
   vanishes modulo p and K(m) is a unit. A reduced factorial argument
   compares the initial coefficients at indices pt and t.
2. In Lift4 we clear denominators over the integers, keeping track of
   divisibility by p. We differentiate the Landen identity using dual
   numbers. A coefficient comparison and the shifted Legendre differential
   equation show the derivative vanishes at the quadratic point modulo p².
   Differentiating Clausen and comparing each low block with the original
   cubes yields H(N) = 0 modulo p³.
3. In Rectangular we sum the cubic recurrence on [0,m] × [0,N].
   The coefficient of G(N) is a unit since it reduces to 63 K(m).
   The other terms vanish at the required precision. Reflection pairs
   the factors in the one surviving boundary, giving the same coefficient
   times p². Cancelling proves the congruence modulo p⁴.

The exceptional prime p = 3 is evaluated directly. This is an independent
formalization. A prior proof was reported as PALOMAR-2026-12-04-000044.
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

lemma small_unit {p : ℕ} (hp : p.Prime) (hzp : (p:R)^2=0)
    {i : ℕ} (hl : 0 < i) (hh : i < p) : IsUnit (i:R) := by
  have he := ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hl hh)).symm.pow_right 2).cast
    (R:=R)
  rwa [Nat.cast_pow, hzp, isCoprime_zero_right] at he

lemma two_unit {p m : ℕ} (hp : p.Prime) (hm : p=2*m+1) (hzp : (p:R)^2=0) :
    IsUnit (2:R) := by
  have := hp.two_le
  simpa using small_unit hp hzp (i:=2) (by omega) (by omega)

def V (m k : ℕ) : R := (-4)^k * (m.choose k:R)
def W (m k : ℕ) : R := 4^k * ((m+k).choose k:R)

lemma vw_succ {p m k : ℕ} (hm : p=2*m+1) (hk : k < m) :
    ((k:R)+1) * V m (k+1) = (4*k+2-2*(p:R))*V m k ∧
    ((k:R)+1) * W m (k+1) = (4*k+2+2*(p:R))*W m k ∧
    ((k:R)+1)*((2*(k+1)).choose (k+1):R) = (4*k+2)*((2*k).choose k:R) := by
  have hv := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq m k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk.le, Nat.cast_add_one] at hv
  have hw := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq (m+k) k)
  rw [show m+k+1=m+(k+1) by omega] at hw
  push_cast at hw
  have hc := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ k)
  push_cast at hc
  rw [hm]
  push_cast
  refine ⟨?_,?_,?_⟩
  · unfold V
    rw [pow_succ]
    linear_combination ((-4:R)^k * (-4)) * hv
  · unfold W
    rw [pow_succ]
    linear_combination -(4^k * (4:R)) * hw
  · change _ * (Nat.centralBinom (k+1):R) = _ * (Nat.centralBinom k:R)
    rw [hc]
    ring

lemma vw_props {p m : ℕ} (hp : p.Prime) (hm : p=2*m+1) (hzp : (p:R)^2=0)
    (k : ℕ) (hk : k ≤ m) :
    V m k + W m k = 2*((2*k).choose k:R) ∧
    V m k * W m k = ((2*k).choose k:R)^2 ∧
    (p:R) ∣ V m k - W m k := by
  induction k with
  | zero => simp [V,W]; ring
  | succ k ih =>
    obtain ⟨he,hf,⟨q,hq⟩⟩ := ih (by omega)
    obtain ⟨hv,hw,hc⟩ := vw_succ (R:=R) hm (show k < m by omega)
    have hu : IsUnit ((k:R)+1) := by
      simpa using small_unit hp hzp (i:=k+1) (by omega) (by omega)
    refine ⟨?_,?_,?_⟩
    · apply hu.mul_left_cancel
      linear_combination hv + hw - 2*hc + (4*(k:R)+2)*he - (2*(p:R))*hq - (2*q)*hzp
    · apply (hu.pow 2).mul_left_cancel
      rw [pow_two, mul_mul_mul_comm, hv, hw, mul_mul_mul_comm _ (V m k), hf, ← pow_two, ← mul_pow, hc]
      linear_combination -(4*((2*k).choose k:R)^2)*hzp
    · apply (hu.dvd_mul_left).mp
      refine ⟨(4*(k:R)+2)*q - 2*(V m k + W m k), ?_⟩
      linear_combination hv - hw + (4*(k:R)+2)*hq

lemma central_pair (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hzp : (p:R)^2=0)
    (k : ℕ) (hk : k ≤ m) :
    (16:R)^k * ((m.choose k:R)*(m+k).choose k) = (-1)^k * ((2*k).choose k : R)^2 := by
  rw [← (vw_props hp hm hzp k hk).2.1, V, W,
    show (16:R)^k = (-1)^k * (-4)^k * 4^k by rw [← mul_pow, ← mul_pow]; ring]
  ring

lemma landen_mixed (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hzp : (p:R)^2=0)
    (z : R) (hz : z^2 = 3*z-4) :
    2*H m (z^2) = (1-z)^(p-1) * (H m (z^2) + D m (-z^2)) := by
  have hu := two_unit hp hm hzp
  have hn : IsUnit (-4:R) := by
    rw [show (-4:R) = -(2^2) by ring]
    exact (hu.pow 2).neg
  have hzz : -4*z = z^2*(1-z)^2 := by linear_combination -(z^2+z)*hz
  conv_lhs => rw [landen]
  rw [H,D,← sum_add_distrib,mul_sum,mul_sum, show p-1=2*m by omega, pow_mul]
  apply sum_congr rfl
  intro k hk
  have h := mem_range_succ_iff.mp hk
  have he := (vw_props hp hm hzp k h).1
  apply (hn.pow k).mul_left_cancel
  unfold V W at he
  rw [show (4:R)^k = (-4)^k * (-1)^k by rw [← mul_pow]; ring] at he
  calc
    _ = (m.choose k:R)*(2*((2*k).choose k:R))*((-4)*z)^k*((1-z)^2)^(m-k) := by ring
    _ = _ := by
      rw [hzz, ← he, mul_pow]
      have hx : ((1-z)^2)^k*((1-z)^2)^(m-k) = ((1-z)^2)^m := by
        rw [← pow_add, Nat.add_sub_of_le h]
      conv_rhs => rw [← hx]
      ring

theorem nonsplit (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hzp : (p : R)=0)
    (z : R) (hz : z^2 = 3*z-4) (hu : IsUnit (1 - (1-z)^(p-1))) : D m (-z^2) = 0 := by
  have hp2 : (p:R)^2 = 0 := by rw [hzp]; ring
  have h2 := two_unit hp hm hp2
  have h4 : IsUnit (4:R) := by rw [show (4:R) = 2^2 by ring]; exact h2.pow _
  have he : H m (z^2) = D m (-z^2) := by
    unfold H D
    apply sum_congr rfl
    intro k hk
    obtain ⟨q,hq⟩ := (vw_props hp hm hp2 k (mem_range_succ_iff.mp hk)).2.2
    rw [hzp, zero_mul, sub_eq_zero, V, W] at hq
    apply (h4.pow k).mul_left_cancel
    rw [show (4:R)^k = (-4)^k * (-1)^k by rw [← mul_pow]; ring] at hq ⊢
    linear_combination (((-1:R)^k) * (m.choose k:R) * (z^2)^k)*hq
  have h := landen_mixed p m hp hm hp2 z hz
  rw [he] at h
  apply (h2.mul hu).mul_left_cancel
  linear_combination h

end CentralSquare

namespace CentralSquare

/- The quadratic order has discriminant -7. Reciprocity and the residue
   condition imply that the discriminant is a nonsquare modulo p. -/
private lemma ns_neg_seven (p m : ℕ) [Fact p.Prime] (hm : p = 2*m+1)
    (h7 : p%7=3 ∨ p%7=5 ∨ p%7=6) :
    (-7 : ZMod p)^m = -1 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  have hres : legendreSym 7 p = -1 := by
    rw [legendreSym.eq_neg_one_iff']
    rw [← ZMod.natCast_mod p 7]
    rintro ⟨x,hx⟩
    rcases h7 with h|h|h <;> rw [h] at hx <;> fin_cases x <;> revert hx <;> decide
  have hneg : legendreSym p (-7) = -1 := by
    rw [legendreSym.at_neg hp2, ZMod.χ₄_eq_neg_one_pow (show p % 2 = 1 by omega)]
    rw [legendreSym.quadratic_reciprocity' hp2 (by decide : 7 ≠ 2),
        mul_comm (p/2), pow_mul, show (-1:ℤ)^(7/2) = -1 by decide] at hres
    exact hres
  have he := legendreSym.eq_pow p (-7)
  rw [hneg, show p / 2 = m by omega] at he
  push_cast at he
  exact he.symm

/- Frobenius negates the square root of -7. Therefore the difference of
   1-z and its p-th power is a unit, as is the factor needed for Landen. -/
private lemma ns_unit {R : Type} [CommRing R] (p m : ℕ) [hp : Fact p.Prime] [CharP R p]
    (hm : p = 2*m+1) (hdisc : (-7 : R)^m = -1)
    (z : R) (hz : z^2 = 3*z-4) : IsUnit (1 - (1-z)^(p-1)) := by
  have hmp := hp.out.two_le
  have hunit : IsUnit (-7:R) := by
    rw [← isUnit_pow_iff (by omega : m ≠ 0), hdisc]
    exact isUnit_one.neg
  have htwo : IsUnit (2:R) := by
    have h := (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))).symm.cast (R:=R)
    rw [CharP.cast_eq_zero R p, isCoprime_zero_right] at h
    simpa using h
  have hs : (3-2*z)^2 = -7 := by linear_combination 4 * hz
  have hF : (3-2*z)^p = 3-2*z^p := by
    change frobenius R p (3-2*z) = 3-2*frobenius R p z
    rw [map_sub, map_mul, map_ofNat, map_ofNat]
  have hpow : (3-2*z)^p = -(3-2*z) := by
    rw [hm, pow_succ, pow_mul, hs, hdisc, neg_one_mul]
  have hflip : (1-z) * (1-(1-z)^(p-1)) = 3-2*z := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p),
        sub_pow_char, one_pow]
    apply htwo.mul_left_cancel
    linear_combination hF - hpow
  have hh : IsUnit (3-2*z) := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (hs.symm ▸ hunit)
  rw [← hflip] at hh
  exact isUnit_of_mul_isUnit_right hh

theorem base_zero
    (nonsplit : ∀ {R : Type} [CommRing R] (p m : ℕ), p.Prime → p = 2*m+1 → (p : R)=0 →
      ∀ z : R, z^2 = 3*z-4 → IsUnit (1 - (1-z)^(p-1)) → D m (-z^2) = 0)
    (p m : ℕ) (hp : p.Prime) (hm : p = 2*m+1) (h7 : p%7=3 ∨ p%7=5 ∨ p%7=6) :
    D m (- (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) (-4) 3)^2) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let A := QuadraticAlgebra (ZMod p) (-4) 3
  let : CharP A p := charP_of_injective_algebraMap (R := ZMod p)
    (A := A) QuadraticAlgebra.algebraMap_injective p
  have hz : (QuadraticAlgebra.omega : A)^2 = 3 * QuadraticAlgebra.omega - 4 := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    rw [map_neg, map_ofNat, map_ofNat]
    ring
  refine nonsplit p m hp hm (CharP.cast_eq_zero A p) _ hz (ns_unit p m hm ?_ _ hz)
  have h := congrArg (algebraMap (ZMod p) A) (ns_neg_seven p m hm h7)
  simpa only [map_pow, map_neg, map_ofNat, map_one] using h

end CentralSquare

namespace CentralSquare

/- Lucas gives C(n,p) congruent to n/p. Only quotients one and two occur. -/
lemma unit_middle (p m : ℕ) (hp : p.Prime) (hm : p = 2*m+1) :
    IsUnit (((p+m).choose p : ZMod (p^2)) * (p+m+p).choose p *
      (2*p).choose p * (-16)^p) := by
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hchoose (n : ℕ) (hn : p ≤ n) (hn' : n < 3*p) :
      IsUnit (n.choose p : ZMod (p^2)) := by
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=n) (k:=p)
    rw [Nat.mod_self, Nat.div_self hp.pos, Nat.choose_zero_right, one_mul,
        Nat.choose_one_right] at hl
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2), hl.dvd_iff (dvd_refl p)]
    have hlow := Nat.div_pos hn hp.pos
    have hhigh : n / p < 3 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hn'
    exact Nat.not_dvd_of_pos_of_lt hlow (by omega)
  have htwo : IsUnit (2:ZMod (p^2)) := by
    have h := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
    simpa using h
  have hsixteen : IsUnit (-16:ZMod (p^2)) := by
    rw [show (16:ZMod (p^2)) = 2^4 by ring]
    exact (htwo.pow 4).neg
  exact (((hchoose _ (by omega) (by omega)).mul
    (hchoose _ (by omega) (by omega))).mul (hchoose _ (by omega) (by omega))).mul (hsixteen.pow p)

end CentralSquare

namespace CentralSquare

variable {A : Type} [CommRing A]

/-- Interpret a two-digit Lucas decomposition in any ring of characteristic p. -/
private lemma lift_lucas {p : ℕ} (hp : p.Prime) (hz : (p : A)=0)
    (i j k l : ℕ) (hj : j < p) (hl : l < p) :
    ((p*i+j).choose (p*k+l) : A) = (j.choose l : A) * i.choose k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hmod (a : ℕ) : (↑(a%p) : A) = (a : A) := by
    have h := congrArg (Nat.cast : ℕ → A) (Nat.mod_add_div a p)
    simpa only [Nat.cast_add, Nat.cast_mul, hz, zero_mul, add_zero] using h
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p:=p) (n:=p*i+j) (k:=p*k+l)
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hl,
    Nat.mul_add_div hp.pos, Nat.mul_add_div hp.pos,
    Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hl, add_zero, add_zero] at h
  change _ % p = _ % p at h
  rw [← Nat.cast_mul, ← hmod, h, hmod]

/-- Adding p to m factors the Legendre sum as two complete Lucas blocks. -/
lemma D_lucas (p m : ℕ) (hp : p.Prime) (hm : p = 2*m+1)
    (hz : (p : A) = 0) (a : A) :
    D (p+m) a = D m a * (1+2*a^p) := by
  have h1 (k : ℕ) (hk : k < p) : ((p+m).choose k : A) = (m.choose k : A) := by
    simpa using lift_lucas hp hz 1 m 0 k (by omega) hk
  have h2 (k : ℕ) (hk : k ≤ m) :
      ((p+m+k).choose k : A) = ((m+k).choose k : A) := by
    simpa [add_assoc] using lift_lucas hp hz 1 (m+k) 0 k (by omega) (by omega)
  have h3 (k : ℕ) (hk : k ≤ m) :
      ((p+m).choose (p+k) : A) = (m.choose k : A) := by
    simpa using lift_lucas hp hz 1 m 1 k (by omega) (by omega)
  have h4 (k : ℕ) (hk : k ≤ m) :
      ((p+m+(p+k)).choose (p+k) : A) = ((m+k).choose k : A) * 2 := by
    rw [show p+m+(p+k)=p*2+(m+k) by omega]
    simpa using lift_lucas hp hz 2 (m+k) 1 k (by omega) (by omega)
  have hleft : (∑ k ∈ range p, ((p+m).choose k : A) * (p+m+k).choose k * a^k) = D m a := by
    calc
      _ = ∑ k ∈ range (m+1), ((p+m).choose k : A) * (p+m+k).choose k * a^k := by
        symm
        apply sum_subset (range_mono (by omega))
        intro k hk h
        rw [h1 k (mem_range.mp hk), Nat.choose_eq_zero_of_lt (show m < k by
          simp only [mem_range] at h; omega), Nat.cast_zero, zero_mul, zero_mul]
      _ = D m a := by
        apply sum_congr rfl
        intro k hk
        rw [h1 k (by have := mem_range.mp hk; omega), h2 k (by have := mem_range.mp hk; omega)]
  unfold D at *
  rw [show p+m+1=p+(m+1) by omega, sum_range_add, hleft, mul_add, mul_one]
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ m := by have := mem_range.mp hk; omega
  rw [h3 k h, h4 k h, pow_add]
  ring

private def quadReduction (p : ℕ) :
    QuadraticAlgebra ℤ (-4) 3 →+* QuadraticAlgebra (ZMod p) (-4) 3 where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

private lemma lift_E_zero
    (clausen : ∀ {R : Type} [CommRing R] (n : ℕ) (a : R), D n a ^ 2 = E n (a * (1+a)))
    (p n : ℕ)
    (h0 : D n (- (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) (-4) 3)^2) = 0) :
    E n (-16 : ZMod (p^2)) = 0 := by
  let z := (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-4) 3)
  let y := D n (-z^2)
  have hw : quadReduction p z = QuadraticAlgebra.omega := by
    ext <;> simp [z, quadReduction]
  have hy : quadReduction p y = 0 := by
    simpa only [y, D, map_sum, map_mul, map_natCast, map_pow, map_neg, hw] using h0
  have hd : algebraMap ℤ (QuadraticAlgebra ℤ (-4) 3) (p:ℤ) ∣ y := by
    apply QuadraticAlgebra.algebraMap_dvd_iff.mpr
    constructor
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg QuadraticAlgebra.re hy)
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg QuadraticAlgebra.im hy)
  have hz : (-z^2)*(1 + (-z^2)) = -16 := by
    ext <;> norm_num [z, pow_two, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  have hsq : y^2 = algebraMap ℤ (QuadraticAlgebra ℤ (-4) 3) (E n (-16:ℤ)) := by
    unfold y
    rw [clausen, hz]
    simp only [E, map_sum, map_mul, map_natCast, map_pow, map_neg, map_ofNat]
  have hs := pow_dvd_pow_of_dvd hd 2
  rw [hsq, ← map_pow, QuadraticAlgebra.algebraMap_dvd_iff_dvd, ← Nat.cast_pow] at hs
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hs
  simpa only [E, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
    Int.cast_neg, Int.cast_ofNat] using hh

lemma eval_pair
    (clausen : ∀ {R : Type} [CommRing R] (n : ℕ) (a : R), D n a ^ 2 = E n (a * (1+a)))
    (p m : ℕ) (hp : p.Prime) (hm : p = 2*m+1)
    (h0 : D m (- (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) (-4) 3)^2) = 0) :
    E m (-16 : ZMod (p^2)) = 0 ∧ E (p+m) (-16 : ZMod (p^2)) = 0 := by
  refine ⟨lift_E_zero clausen p m h0, lift_E_zero clausen p (p+m) ?_⟩
  have hz : (p : QuadraticAlgebra (ZMod p) (-4) 3) = 0 := by
    ext <;> simp [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]
  rw [D_lucas p m hp hm hz, h0, zero_mul]

end CentralSquare

open Finset
namespace CentralSquare

def jumpFactor (p : ℕ) (t i : ℕ) : ZMod (p^2) :=
  (8 * (2 * ((t:ZMod (p^2)) * p + i) + 1)^3) * (((t:ZMod (p^2))*p+i+1)^3)⁻¹

def normalized (p t i : ℕ) : ZMod (p^2) :=
  ∏ j ∈ range i, jumpFactor p t j

end CentralSquare

namespace CentralSquare

lemma jump_unit (p t i : ℕ) (hp : p.Prime) (hi : i+1 < p) :
    IsUnit (((t:ZMod (p^2)) * p + i + 1)^3) := by
  have hn : ¬ p ∣ t*p+i+1 := by
    rw [Nat.add_assoc, ← Nat.dvd_add_iff_right (Nat.dvd_mul_left p t)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hi
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr hn
  push_cast at hu
  exact hu.pow 3

lemma normalized_succ (p t i : ℕ) :
    normalized p t (i+1) = normalized p t i * jumpFactor p t i := by
  simp only [normalized, Finset.prod_range_succ]

end CentralSquare

namespace CentralSquare

lemma cube_block (p t i : ℕ) (hp : p.Prime) (hi : i < p) :
    (((2*(t*p+i)).choose (t*p+i) : ZMod (p^2))^3) =
      (((2*(t*p)).choose (t*p) : ZMod (p^2))^3) * normalized p t i := by
  simp only [← Nat.centralBinom_eq_two_mul_choose]
  induction i with
  | zero => simp [normalized]
  | succ i ih =>
    rw [← Nat.add_assoc, normalized_succ]
    have hstep := congrArg (fun y : ℕ => (y : ZMod (p^2))) (Nat.succ_mul_centralBinom_succ (t*p+i))
    push_cast at hstep
    have hu := jump_unit p t i hp hi
    apply hu.mul_left_cancel
    rw [← mul_pow, hstep]
    let x : ZMod (p^2) := t * (p : ZMod (p^2)) + i
    let y := ((t*p+i).centralBinom : ZMod (p^2))
    let z := ((t*p).centralBinom : ZMod (p^2))
    have hmul : (x + 1)^3 * ((x + 1)^3)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
    calc
      (2 * (2*x+1) * y)^3 = y^3 * (8 * (2*x+1)^3) * ((x + 1)^3 * ((x + 1)^3)⁻¹) := by
        rw [hmul]
        ring
      _ = (x + 1)^3 * (z^3 * (normalized p t i * jumpFactor p t i)) := by
        have hrec : y^3 = z^3 * normalized p t i := ih (by omega)
        rw [hrec]
        unfold jumpFactor
        dsimp only [x]
        ring

lemma upper_block (p t i m : ℕ) (_hp : p.Prime) (hm : p = 2*m+1) (_hi : i < p) (hu : m < i) :
    normalized p t i = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hu)
  have hm' : (p : ZMod (p^2)) = 2 * m + 1 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun j : ℕ => (j : ZMod (p^2))) hm
  have hf : 2 * ((t:ZMod (p^2)) * p + m) + 1 = (2 * t + 1) * (p : ZMod (p^2)) := by
    calc
      _ = 2 * t * (p : ZMod (p^2)) + (2 * m + 1) := by ring
      _ = _ := by rw [← hm']; ring
  unfold jumpFactor
  rw [hf, mul_pow, ZMod.natCast_pow_eq_zero_of_le p (by decide : 2 ≤ 3)]
  simp

end CentralSquare

namespace CentralSquare

/- Each function in this family has an affine expansion in t with slope a multiple
of p. Products and inverses of units stay in the family because p² vanishes. -/
def BlockLinear (p : ℕ) (f : ℕ → ZMod (p^2)) : Prop :=
  ∃ a b : ZMod (p^2), ∀ t : ℕ, f t = a + (t : ZMod (p^2)) * (p : ZMod (p^2)) * b

lemma BlockLinear.const (p : ℕ) (a : ZMod (p^2)) : BlockLinear p (fun _ => a) :=
  ⟨a, 0, fun _ => by simp⟩

lemma BlockLinear.mul {p : ℕ} {f g : ℕ → ZMod (p^2)}
    (hf : BlockLinear p f) (hg : BlockLinear p g) :
    BlockLinear p (fun t => f t * g t) := by
  obtain ⟨a, b, hf⟩ := hf
  obtain ⟨c, d, hg⟩ := hg
  refine ⟨a*c, a*d + b*c, fun t => ?_⟩
  dsimp only
  rw [hf t, hg t]
  have hsq : (p : ZMod (p^2))^2 = 0 := ZMod.natCast_pow_eq_zero_of_le _ le_rfl
  calc
    _ = a*c + (t : ZMod (p^2)) * (p : ZMod (p^2)) * (a*d + b*c) +
        (p : ZMod (p^2))^2 * (t : ZMod (p^2))^2 * b * d := by ring
    _ = _ := by rw [hsq]; ring

lemma BlockLinear.cube {p : ℕ} {f : ℕ → ZMod (p^2)}
    (hf : BlockLinear p f) : BlockLinear p (fun t => f t ^ 3) := by
  simpa only [pow_succ, pow_zero, one_mul] using (hf.mul hf).mul hf

lemma BlockLinear.inv {p : ℕ} {f : ℕ → ZMod (p^2)}
    (hf : BlockLinear p f) (hu : IsUnit (f 0)) : BlockLinear p (fun t => (f t)⁻¹) := by
  obtain ⟨a, b, hf⟩ := hf
  have hunit : IsUnit a := by simpa only [hf 0, Nat.cast_zero, zero_mul, add_zero] using hu
  have hsq : (p : ZMod (p^2))^2 = 0 := ZMod.natCast_pow_eq_zero_of_le _ le_rfl
  refine ⟨a⁻¹, -(b * (a⁻¹)^2), fun t => ?_⟩
  apply ZMod.inv_eq_of_mul_eq_one
  rw [hf]
  calc
    _ = a * a⁻¹ + (t : ZMod (p^2)) * (p : ZMod (p^2)) * b * a⁻¹ * (1 - a * a⁻¹)
        - (p : ZMod (p^2))^2 * (t : ZMod (p^2))^2 * b^2 * (a⁻¹)^2 := by ring
    _ = 1 := by rw [hsq, ZMod.mul_inv_of_unit _ hunit]; ring

lemma jump_linear (p i : ℕ) (hp : p.Prime) (hi : i+1 < p) :
    BlockLinear p (fun t => jumpFactor p t i) := by
  have hn : BlockLinear p (fun t => 2 * ((t:ZMod (p^2)) * p + i) + 1) := by
    exact ⟨2 * (i : ZMod (p^2)) + 1, 2, fun t => by ring⟩
  have hd : BlockLinear p (fun t => (t:ZMod (p^2)) * p + i + 1) := by
    exact ⟨(i : ZMod (p^2)) + 1, 1, fun t => by ring⟩
  exact ((BlockLinear.const p 8).mul hn.cube).mul
    (hd.cube.inv (jump_unit p 0 i hp hi))

lemma normalized_linear (p i : ℕ) (hp : p.Prime) (hi : i < p) :
    BlockLinear p (fun t => normalized p t i) := by
  induction i with
  | zero =>
    simpa only [normalized, Finset.range_zero, Finset.prod_empty] using BlockLinear.const p 1
  | succ i ih =>
    simp only [normalized_succ]
    exact (ih (by omega)).mul (jump_linear p i hp hi)

lemma affine_block (p t i : ℕ) (hp : p.Prime) (hi : i < p) :
    normalized p t i = (1-(t:ZMod (p^2))) * normalized p 0 i +
      (t:ZMod (p^2)) * normalized p 1 i := by
  obtain ⟨a, b, h⟩ := normalized_linear p i hp hi
  dsimp only at h
  rw [h t, h 0, h 1, Nat.cast_zero, Nat.cast_one]
  ring

end CentralSquare

namespace CentralSquare
variable {R : Type*} [CommRing R]

lemma dc_step (n k : ℕ) :
    ((k:R)+1)^2 * dc R n (k+1) =
      ((n:R)-k) * ((n:R)+k+1) * dc R n k := by
  have h₁ : ((k:R)+1) * n.choose (k+1) = ((n:R)-k) * n.choose k := by
    by_cases h : k ≤ n
    · have h' := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq n k)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h, Nat.cast_add_one] at h'
      simpa only [mul_comm] using h'
    rw [Nat.choose_eq_zero_of_lt (by omega : n < k+1), Nat.choose_eq_zero_of_lt (by omega : n<k)]
    simp
  have h₂ := bm_diag R (n+k) k
  rw [Nat.cast_add] at h₂
  unfold dc
  rw [← Nat.add_assoc]
  linear_combination ((k:R)+1) * ((n+k+1).choose (k+1):R) * h₁ -
    ((n:R)-k) * (n.choose k : R) * h₂

lemma term_step (n k : ℕ) (h : (2*(n:R)+1)^2=0) :
    ((k:R)+1)^3 * (ec R n (k+1) * (-16)^(k+1)) =
      8 * (2*(k:R)+1)^3 * (ec R n k * (-16)^k) := by
  have h₁ := dc_step (R:=R) n k
  have h₂ := cb_step R k
  unfold ec
  rw [pow_succ (-16 : R)]
  linear_combination
    -16 * (-16)^k * ((k:R)+1) * ((2*(k+1)).choose (k+1):R) * h₁ -
    16 * (-16)^k * ((n:R)-k) * ((n:R)+k+1) * dc R n k * h₂ -
    8 * (-16)^k * (2*(k:R)+1) * dc R n k * ((2*k).choose k : R) * h

def weighted (p n k : ℕ) := ec (ZMod (p^2)) n k * (-16)^k

lemma weighted_block (p n t i : ℕ) (hp : p.Prime)
    (hn : (2*(n:ZMod (p^2))+1)^2 = 0) (hi : i < p) :
    weighted p n (t*p+i) = weighted p n (t*p) * normalized p t i := by
  induction i with
  | zero => simp [normalized]
  | succ i ih =>
    rw [← Nat.add_assoc, normalized_succ,
        ← mul_assoc, ← ih (by omega)]
    have hu := jump_unit p t i hp hi
    have h := term_step n (t*p+i) hn
    push_cast at h
    apply hu.mul_left_cancel
    rw [show ((t:ZMod (p^2))*p + i + 1)^3 * weighted p n (t*p+i+1) =
      8 * (2*((t:ZMod (p^2))*p+i)+1)^3 * weighted p n (t*p+i) from h]
    unfold weighted jumpFactor
    have hi' := ZMod.mul_inv_of_unit _ hu
    linear_combination - (8 * (2*((t:ZMod (p^2))*p+i)+1)^3) *
       (ec (ZMod (p^2)) n (t*p+i) * (-16:ZMod (p^2))^(t*p+i)) * hi'

lemma first_block (p n i : ℕ) (hp : p.Prime)
    (hn : (2*(n:ZMod (p^2))+1)^2 = 0) (hi : i < p) :
    weighted p n i = normalized p 0 i := by
  have h := weighted_block p n 0 i hp hn hi
  simpa [weighted, ec, dc] using h

end CentralSquare

namespace CentralSquare

def band (p m t : ℕ) := ∑ i ∈ range (m+1), normalized p t i

lemma band_full (p m t : ℕ) (hp : p.Prime) (hm : p = 2*m+1) :
    (∑ i ∈ range p, normalized p t i) = band p m t := by
  unfold band
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro i hi hi'
  rw [mem_range] at hi
  rw [mem_range] at hi'
  exact upper_block p t i m hp hm hi (by omega)

lemma two_bands (p m : ℕ) (hp : p.Prime) (hm : p = 2*m+1)
    (h0 : E m (-16 : ZMod (p^2)) = 0) (h1 : E (p+m) (-16 : ZMod (p^2)) = 0) :
    band p m 0 = 0 ∧ band p m 1 = 0 := by
  have hz : (p : ZMod (p^2))^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hm' : (p : ZMod (p^2)) = 2*m+1 := by simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
  have ha : (2*(m:ZMod (p^2))+1)^2 = 0 := by rw [← hm', hz]
  have hb : (2*((↑(p+m):ZMod (p^2)))+1)^2 = 0 := by
    rw [Nat.cast_add, show 2*((p:ZMod (p^2))+m)+1=3*p by linear_combination -hm', mul_pow, hz, mul_zero]
  have b0 : band p m 0 = 0 := by
    rw [← h0]
    change (∑ i ∈ range (m+1), normalized p 0 i) = ∑ i ∈ range (m+1), weighted p m i
    exact sum_congr rfl fun i hi => (first_block p m i hp ha (by rw [mem_range] at hi; omega)).symm
  have first : (∑ i ∈ range p, weighted p (p+m) i) = 0 := by
    rw [← b0, ← band_full _ _ _ hp hm]
    exact sum_congr rfl fun i hi => first_block p (p+m) i hp hb (mem_range.mp hi)
  have second : (∑ i ∈ range (m+1), weighted p (p+m) (p+i)) =
      weighted p (p+m) p * band p m 1 := by
    rw [band, Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simpa only [one_mul] using weighted_block p (p+m) 1 i hp hb (by rw [mem_range] at hi; omega)
  change (∑ i ∈ range (p+m+1), weighted p (p+m) i) = 0 at h1
  rw [Nat.add_assoc, sum_range_add, first, zero_add, second] at h1
  have hu : IsUnit (weighted p (p+m) p) := unit_middle p m hp hm
  exact ⟨b0, hu.mul_left_cancel (h1.trans (mul_zero _).symm)⟩

lemma all_bands (p m : ℕ) (hp : p.Prime) (hm : p = 2*m+1)
    (h0 : band p m 0 = 0) (h1 : band p m 1 = 0) (t : ℕ) :
    band p m t = 0 := by
  calc
    _ = (1-(t:ZMod (p^2)))*band p m 0 + (t:ZMod (p^2))*band p m 1 := by
      unfold band
      rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i hi => affine_block p t i hp (by rw [mem_range] at hi; omega)
    _ = 0 := by rw [h0, h1, mul_zero, mul_zero, zero_add]

end CentralSquare

/-! ## Vanishing and invertibility for the first two moments -/

namespace BalaCubic

def jumpFactor (p : ℕ) (t i : ℕ) : ZMod (p^3) :=
  (8 * (2 * ((t:ZMod (p^3)) * p + i) + 1)^3) * (((t:ZMod (p^3))*p+i+1)^3)⁻¹

def normalized (p t i : ℕ) : ZMod (p^3) :=
  ∏ j ∈ range i, jumpFactor p t j

end BalaCubic
namespace BalaCubic

lemma jump_unit (p t i : ℕ) (hp : p.Prime) (hi : i+1 < p) :
    IsUnit (((t:ZMod (p^3)) * p + i + 1)^3) := by
  have hn : ¬ p ∣ t*p+i+1 := by
    rw [Nat.add_assoc, ← Nat.dvd_add_iff_right (Nat.dvd_mul_left p t)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hi
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr hn
  push_cast at hu
  exact hu.pow 3

lemma normalized_succ (p t i : ℕ) :
    normalized p t (i+1) = normalized p t i * jumpFactor p t i := by
  simp only [normalized, Finset.prod_range_succ]

end BalaCubic
namespace BalaCubic

lemma cube_block (p t i : ℕ) (hp : p.Prime) (hi : i < p) :
    (((2*(t*p+i)).choose (t*p+i) : ZMod (p^3))^3) =
      (((2*(t*p)).choose (t*p) : ZMod (p^3))^3) * normalized p t i := by
  simp only [← Nat.centralBinom_eq_two_mul_choose]
  induction i with
  | zero => simp [normalized]
  | succ i ih =>
    rw [← Nat.add_assoc, normalized_succ]
    have hstep := congrArg (fun y : ℕ => (y : ZMod (p^3))) (Nat.succ_mul_centralBinom_succ (t*p+i))
    push_cast at hstep
    have hu := jump_unit p t i hp hi
    apply hu.mul_left_cancel
    rw [← mul_pow, hstep]
    let x : ZMod (p^3) := t * (p : ZMod (p^3)) + i
    let y := ((t*p+i).centralBinom : ZMod (p^3))
    let z := ((t*p).centralBinom : ZMod (p^3))
    have hmul : (x + 1)^3 * ((x + 1)^3)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
    calc
      (2 * (2*x+1) * y)^3 = y^3 * (8 * (2*x+1)^3) * ((x + 1)^3 * ((x + 1)^3)⁻¹) := by
        rw [hmul]
        ring
      _ = (x + 1)^3 * (z^3 * (normalized p t i * jumpFactor p t i)) := by
        have hrec : y^3 = z^3 * normalized p t i := ih (by omega)
        rw [hrec]
        unfold jumpFactor
        dsimp only [x]
        ring

lemma upper_block (p t i m : ℕ) (_hp : p.Prime) (hm : p = 2*m+1) (_hi : i < p) (hu : m < i) :
    normalized p t i = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hu)
  have hm' : (p : ZMod (p^3)) = 2 * m + 1 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun j : ℕ => (j : ZMod (p^3))) hm
  have hf : 2 * ((t:ZMod (p^3)) * p + m) + 1 = (2 * t + 1) * (p : ZMod (p^3)) := by
    calc
      _ = 2 * t * (p : ZMod (p^3)) + (2 * m + 1) := by ring
      _ = _ := by rw [← hm']; ring
  unfold jumpFactor
  rw [hf, mul_pow, ZMod.natCast_pow_eq_zero_of_le p (by decide : 3 ≤ 3)]
  simp

end BalaCubic

namespace BalaCubic

def G (p m t : ℕ) : ZMod (p^3) := ∑ i ∈ range (m+1), normalized p t i
def H (p m t : ℕ) : ZMod (p^3) :=
  ∑ i ∈ range (m+1), ((i:ZMod (p^3)) + (t:ZMod (p^3)) * (p:ZMod (p^3))) * normalized p t i
def K (p m t : ℕ) : ZMod (p^3) :=
  ∑ i ∈ range (m+1), ((i:ZMod (p^3)) + (t:ZMod (p^3)) * (p:ZMod (p^3)))^2 * normalized p t i

def bilateral (p m : ℕ) : Prop := ∀ t : ℕ,
  -63 * (K p m 0 * G p m t - H p m 0 * H p m t + G p m 0 * K p m t)
    - 32 * (H p m 0 * G p m t + G p m 0 * H p m t) - 16 * G p m 0 * G p m t =
  (p:ZMod (p^3))^2 * (-16 - 32*(t:ZMod (p^3)) - 63*(t:ZMod (p^3))^2)

def regular (p m : ℕ) : Prop :=
  (∀ t, (p:ZMod (p^3))^2 ∣ G p m t) ∧
  (∀ t : ℕ, (p:ZMod (p^3))^2 ∣ H p m t -
      ((1-(t:ZMod (p^3)))*H p m 0 + (t:ZMod (p^3))*H p m 1)) ∧
  (∀ t, (p:ZMod (p^3)) ∣ K p m t - K p m 0)

end BalaCubic

namespace BalaCubic

lemma nz_step (p t i : ℕ) (hp : p.Prime) (hi : i+1 < p) :
    ((i:ZMod (p^3)) + (t:ZMod (p^3))*p + 1)^3 * normalized p t (i+1) =
    8 * (2*((i:ZMod (p^3)) + (t:ZMod (p^3))*p)+1)^3 * normalized p t i := by
  rw [normalized_succ, jumpFactor, add_comm (i:ZMod (p^3)) ((t:ZMod (p^3))*p)]
  have h := ZMod.mul_inv_of_unit _ (jump_unit p t i hp hi)
  linear_combination
    (8 * (2*((t:ZMod (p^3))*p+i)+1)^3 * normalized p t i) * h

lemma norm_zero (p i : ℕ) (hp : p.Prime) (hi : i < p) :
    normalized p 0 i = ((2*i).choose i : ZMod (p^3))^3 := by
  simpa using (cube_block p 0 i hp hi).symm

lemma kernel1 (p : ℕ) (hp : p.Prime) (z : ZMod (p^3)) :
    (p:ZMod (p^3)) ∣ z ↔ ZMod.castHom (show p ∣ p^3 by exact dvd_pow_self _ (by decide))
      (ZMod p) z = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · rintro ⟨w,rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  · intro h
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff] at h
    rw [← ZMod.natCast_zmod_val z]
    obtain ⟨c,hc⟩ := h
    exact ⟨c, by rw [hc, Nat.cast_mul]⟩

lemma kernel2 (p : ℕ) (hp : p.Prime) (z : ZMod (p^3)) :
    (p:ZMod (p^3))^2 ∣ z ↔ ZMod.castHom (show p^2 ∣ p^3 from pow_dvd_pow _ (by decide))
      (ZMod (p^2)) z = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · rintro ⟨w,rfl⟩
    rw [map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
  · intro h
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff] at h
    rw [← ZMod.natCast_zmod_val z, ← Nat.cast_pow]
    obtain ⟨c,hc⟩ := h
    exact ⟨c, by rw [hc, Nat.cast_mul]⟩

end BalaCubic

namespace BalaCubic

lemma sweep (p m t : ℕ) (hp : p.Prime) (hm : p=2*m+1) (f : ℕ → ZMod (p^3)) :
    (∑ i ∈ range (m+1), normalized p t i * ((i:ZMod (p^3)) + (t:ZMod (p^3))*(p:ZMod (p^3)))^3 * f i) =
    ∑ i ∈ range (m+1), normalized p t i * (8*(2*((i:ZMod (p^3)) + (t:ZMod (p^3))*(p:ZMod (p^3)))+1)^3) *
      f (i+1) := by
  have hz : (p:ZMod (p^3))^3=0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have he : 2*((m:ZMod (p^3)) + (t:ZMod (p^3))*(p:ZMod (p^3)))+1 = (1+2*t)*(p:ZMod (p^3)) := by
    have ha := congrArg (Nat.cast : ℕ → ZMod (p^3)) hm
    push_cast at ha
    linear_combination -ha
  rw [sum_range_succ' _ m, sum_range_succ _ m, he, mul_pow (1+2*t:ZMod (p^3)), hz]
  simp only [Nat.cast_zero, zero_add, mul_pow (t:ZMod (p^3)), hz, mul_zero, zero_mul, add_zero]
  apply sum_congr rfl
  intro i hi
  have h := nz_step p t i hp (by have := mem_range.mp hi; omega)
  rw [Nat.cast_add_one]
  linear_combination f (i+1)*h

def recip (p t s : ℕ) : ZMod (p^3) :=
  if s=0 ∨ s=p then 0 else ((s:ZMod (p^3)) + (t:ZMod (p^3))*(p:ZMod (p^3)))⁻¹

lemma recip_mul (p t s : ℕ) (hp : p.Prime) (hs : s ≤ p) :
    recip p t s * ((s:ZMod (p^3)) + (t:ZMod (p^3))*(p:ZMod (p^3))) =
      if s=0 ∨ s=p then 0 else 1 := by
  unfold recip
  split_ifs with h
  · rw [zero_mul]
  · have hn : ¬p ∣ s + t*p := by
      rw [← Nat.dvd_add_iff_left (dvd_mul_left _ _)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr hn
    push_cast at hu
    exact ZMod.inv_mul_of_unit _ hu

lemma sweep_both (p m t : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
      normalized p 0 i * normalized p t j * recip p t (i+j) *
      ((i:ZMod (p^3))^3 + ((j:ZMod (p^3)) + (t:ZMod (p^3))*(p:ZMod (p^3)))^3)) =
    ∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
      normalized p 0 i * normalized p t j * recip p t (i+j+1) *
      (8*((2*(i:ZMod (p^3))+1)^3 + (2*((j:ZMod (p^3)) + (t:ZMod (p^3))*(p:ZMod (p^3)))+1)^3)) := by
  simp only [mul_add, sum_add_distrib]
  congr 1
  · rw [sum_comm, sum_comm (f:=fun i j => normalized p 0 i * normalized p t j *
      recip p t (i+j+1) * (8*(2*(i:ZMod (p^3))+1)^3))]
    apply sum_congr rfl
    intro j hj
    have h := sweep p m 0 hp hm (fun i => normalized p t j * recip p t (i+j))
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_right_comm _ 1 j] at h
    refine Eq.trans ?_ (Eq.trans h ?_) <;> apply sum_congr rfl <;> intros <;> ring
  · apply sum_congr rfl
    intro i hi
    have h := sweep p m t hp hm (fun j => normalized p 0 i * recip p t (i+j))
    simp only [← Nat.add_assoc] at h
    refine Eq.trans ?_ (Eq.trans h ?_) <;> apply sum_congr rfl <;> intros <;> ring

end BalaCubic

namespace BalaCubic

lemma minus_mod {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq (p-1) k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show k ≤ p - 1 by omega),
      Nat.cast_sub (show 1 ≤ p by omega), ZMod.natCast_self, Nat.cast_one, ih (by omega)] at he
    have hn : ((k+1:ℕ) : ZMod p) ≠ 0 :=
      fun h => Nat.not_dvd_of_pos_of_lt (by omega) hk ((ZMod.natCast_eq_zero_iff _ _).mp h)
    apply mul_right_cancel₀ hn
    rw [he, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

lemma top_boundary (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (h : ∀ t, (p:ZMod (p^3)) ∣ normalized p t m - normalized p 0 m)
    (t : ℕ) : (p:ZMod (p^3))^2 * normalized p 0 m * normalized p t m = (p:ZMod (p^3))^2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hd : (p:ZMod (p^3)) ∣ normalized p 0 m * normalized p t m - 1 := by
    have hh := (kernel1 p hp _).mp (h t)
    rw [map_sub, sub_eq_zero] at hh
    rw [kernel1 p hp, map_sub, sub_eq_zero, map_mul, map_one, hh,
      norm_zero p m hp (by omega), map_pow, map_natCast, show 2*m=p-1 by omega,
      minus_mod (by omega), ← pow_add, ← pow_mul]
    exact (show Even (m*(3+3)) from ⟨m*3,by ring⟩).neg_one_pow
  have hz : (p:ZMod (p^3))^3=0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  obtain ⟨q,hq⟩ := hd
  linear_combination ((p:ZMod (p^3))^2)*hq + q*hz

end BalaCubic

namespace BalaCubic

def red2 (p : ℕ) := ZMod.castHom (show p^2 ∣ p^3 from pow_dvd_pow _ (by decide)) (ZMod (p^2))

lemma red_norm (p i t : ℕ) (hp : p.Prime) (hi : i < p) :
    red2 p (normalized p t i) = CentralSquare.normalized p t i := by
  rw [normalized, CentralSquare.normalized, map_prod]
  apply prod_congr rfl
  intro j hj
  have hj' : j+1 < p := by have := mem_range.mp hj; omega
  unfold jumpFactor CentralSquare.jumpFactor
  simp only [map_mul, map_pow, map_add, map_one, map_natCast, map_ofNat]
  congr 1
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  have hh := congrArg (red2 p) (ZMod.mul_inv_of_unit _ (jump_unit p t j hp hj'))
  simpa only [map_mul, map_pow, map_add, map_one, map_natCast] using hh

lemma down_one (p : ℕ) (hp : p.Prime) (y : ZMod (p^3)) (h : (p:ZMod (p^2)) ∣ red2 p y) :
    (p:ZMod (p^3)) ∣ y := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨z,hz⟩ := h
  let v := (z.val : ZMod (p^3))
  have he : red2 p (y - ↑p*v) = 0 := by
    rw [map_sub, hz, map_mul, map_natCast]
    unfold v
    rw [map_natCast, ZMod.natCast_zmod_val, sub_self]
  have hd := (kernel2 p hp _).mpr he
  have hd' : (p:ZMod (p^3)) ∣ y - ↑p*v := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd
  exact (dvd_sub_left (dvd_mul_right _ v)).mp hd'

lemma norm_congr (p i t : ℕ) (hp : p.Prime) (hi : i < p) :
    (p:ZMod (p^3)) ∣ normalized p t i - normalized p 0 i := by
  apply down_one p hp
  rw [map_sub, red_norm p i t hp hi, red_norm p i 0 hp hi]
  obtain ⟨a,b,h⟩ := CentralSquare.normalized_linear p i hp hi
  dsimp only at h
  rw [h t, h 0, Nat.cast_zero]
  exact ⟨t*b, by ring⟩

lemma regular_proof (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (hall : ∀ t, (∑ i ∈ range (m+1), CentralSquare.normalized p t i) = 0) :
    regular p m := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    apply (kernel2 p hp _).mpr
    change red2 p (G p m t) = 0
    rw [G, map_sum, ← hall t]
    exact sum_congr rfl fun i hi => red_norm p i t hp (by have := mem_range.mp hi; omega)
  · intro t
    apply (kernel2 p hp _).mpr
    change red2 p _ = 0
    rw [map_sub, sub_eq_zero, H, H, H]
    simp only [map_sum, map_add, map_mul, map_natCast, map_sub, map_one, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' : i < p := by have := mem_range.mp hi; omega
    simp only [red_norm p i _ hp hi']
    obtain ⟨a,b,h⟩ := (show CentralSquare.BlockLinear p
      (fun x => (i:ZMod (p^2)) + (x:ZMod (p^2)) * (p:ZMod (p^2))) from
        ⟨i,1,fun x => by ring⟩).mul (CentralSquare.normalized_linear p i hp hi')
    dsimp only at h
    rw [h t,h 0,h 1, Nat.cast_zero,Nat.cast_one]
    ring
  · intro t
    rw [K,K,← sum_sub_distrib]
    refine dvd_sum ?_
    intro i hi
    obtain ⟨q,hq⟩ := norm_congr p i t hp (by have := mem_range.mp hi; omega)
    rw [Nat.cast_zero, zero_mul, add_zero]
    refine ⟨(i:ZMod (p^3))^2*q + (2*i*t + (t:ZMod (p^3))^2*p)*normalized p t i, ?_⟩
    linear_combination ((i:ZMod (p^3))^2)*hq

end BalaCubic

namespace BalaCubic

/- The quadratic cofactor of u³ + v³ converts the recurrence into a
bilinear form involving only moments up to order two. -/

def W {R : Type*} [CommRing R] (u v : R) := u^2 - u*v + v^2

def form {R : Type*} [CommRing R] (a b x y : R) :=
  -63 * ((x^2*a)*b - (x*a)*(y*b) + a*(y^2*b))
  - 32 * ((x*a)*b + a*(y*b)) - 16 * a * b

lemma pair_factor {R : Type*} [CommRing R] (a b x y u v : R) :
    a*b*u * (x^3 + y^3) - a*b*v * (8*((2*x+1)^3 + (2*y+1)^3)) =
    form a b x y
      - (1 - u*(x+y)) * (a*b*W x y)
      + (1 - v*(x+y+1)) * (16*a*b*W (2*x+1) (2*y+1)) := by
  unfold form W
  ring

lemma form_sum (p m t : ℕ) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
      form (normalized p 0 i) (normalized p t j)
        (i:ZMod (p^3)) ((j:ZMod (p^3)) + (t:ZMod (p^3)) * p)) =
    -63 * (K p m 0 * G p m t - H p m 0 * H p m t + G p m 0 * K p m t)
      - 32 * (H p m 0 * G p m t + G p m 0 * H p m t) - 16 * G p m 0 * G p m t := by
  simp only [form, K, G, H, Nat.cast_zero, zero_mul, add_zero, sum_add_distrib, sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]

lemma W_edge {R : Type*} [CommRing R] (a b P M t : R) (hm : P = 2*M+1)
    (hend : P^2 * a * b = P^2) :
    16 * a * b * W (2*M+1) (2*(M+t*P)+1) = P^2 * (16 + 32*t + 64*t^2) := by
  have hx : 2*(M+t*P)+1 = P + 2*t*P := by linear_combination -hm
  rw [hx, ← hm]
  unfold W
  linear_combination (16 + 32*t + 64*t^2) * hend

lemma lower_edge (p m t i j : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (hi : i ≤ m) (hj : j ≤ m) :
    (1 - recip p t (i+j) *
      ((i:ZMod (p^3)) + ((j:ZMod (p^3)) + (t:ZMod (p^3)) * p))) *
      (normalized p 0 i * normalized p t j *
        W (i:ZMod (p^3)) ((j:ZMod (p^3)) + (t:ZMod (p^3)) * p)) =
    if j=0 then (if i=0 then (p:ZMod (p^3))^2 * (t:ZMod (p^3))^2 else 0) else 0 := by
  have hmul := recip_mul p t (i+j) hp (by omega)
  rw [Nat.cast_add, add_assoc] at hmul
  rw [hmul]
  by_cases h : i=0 ∧ j=0
  · obtain ⟨rfl,rfl⟩ := h
    simp [normalized, W]
    ring
  · rw [if_neg (by omega : ¬(i+j=0 ∨ i+j=p)), sub_self, zero_mul]
    split_ifs <;> first | rfl | omega

lemma higher_edge (p m t i j : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (hi : i ≤ m) (hj : j ≤ m)
    (hend : (p:ZMod (p^3))^2 * normalized p 0 m * normalized p t m = (p:ZMod (p^3))^2) :
    (1 - recip p t (i+j+1) *
      ((i:ZMod (p^3)) + ((j:ZMod (p^3)) + (t:ZMod (p^3)) * p) + 1)) *
      (16 * normalized p 0 i * normalized p t j *
        W (2*(i:ZMod (p^3))+1) (2*((j:ZMod (p^3)) + (t:ZMod (p^3)) * p)+1)) =
    if j=m then (if i=m then (p:ZMod (p^3))^2 *
      (16 + 32*(t:ZMod (p^3)) + 64*(t:ZMod (p^3))^2) else 0) else 0 := by
  have hmul := recip_mul p t (i+j+1) hp (by omega)
  rw [Nat.cast_add_one, Nat.cast_add, add_right_comm _ 1, add_assoc (i:ZMod (p^3))] at hmul
  rw [hmul]
  by_cases h : i=m ∧ j=m
  · obtain ⟨rfl,rfl⟩ := h
    rw [if_pos (Or.inr (by omega)), sub_zero, one_mul, if_pos rfl, if_pos rfl]
    apply W_edge _ _ _ _ _ _ hend
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      congrArg (Nat.cast : ℕ → ZMod (p^3)) hm
  · rw [if_neg (by omega : ¬(i+j+1=0 ∨ i+j+1=p)), sub_self, zero_mul]
    split_ifs <;> first | rfl | omega

lemma bilateral_proof (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (hend : ∀ t, (p:ZMod (p^3))^2 * normalized p 0 m * normalized p t m = (p:ZMod (p^3))^2) :
    bilateral p m := by
  intro t
  have h := sub_eq_zero.mpr (sweep_both p m t hp hm)
  simp only [← Finset.sum_sub_distrib] at h
  have hs : (∑ i ∈ range (m+1), ∑ j ∈ range (m+1),
      (form (normalized p 0 i) (normalized p t j)
        (i:ZMod (p^3)) ((j:ZMod (p^3)) + (t:ZMod (p^3)) * p)
      - (if j=0 then (if i=0 then (p:ZMod (p^3))^2 * (t:ZMod (p^3))^2 else 0) else 0)
      + (if j=m then (if i=m then (p:ZMod (p^3))^2 *
        (16 + 32*(t:ZMod (p^3)) + 64*(t:ZMod (p^3))^2) else 0) else 0))) = 0 := by
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [pair_factor, lower_edge p m t i j hp hm hi' hj',
      higher_edge p m t i j hp hm hi' hj' (hend t)]
  simp only [sum_sub_distrib, sum_add_distrib, Finset.sum_ite_eq', mem_range,
    Nat.zero_lt_succ, Nat.lt_succ_self, if_true] at hs
  rw [form_sum] at hs
  linear_combination hs
end BalaCubic

namespace BalaCubic

private lemma unit_63 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (h7 : p ≠ 7) :
    IsUnit (63 : ZMod (p^3)) := by
  have hd3 : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by omega) h3
  have hd7 : ¬p ∣ 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).not.mpr h7
  have hd : ¬p ∣ 63 := by
    rw [show 63=3*3*7 by decide, hp.dvd_mul, hp.dvd_mul]
    exact fun h => h.elim (fun h' => h'.elim hd3 hd3) hd7
  simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr hd

private lemma cubic_vanish {p : ℕ} {a b : ZMod (p^3)}
    (ha : (p:ZMod (p^3))^2 ∣ a) (hb : (p:ZMod (p^3)) ∣ b) : a * b = 0 := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  rw [mul_mul_mul_comm, ← pow_succ, ZMod.natCast_pow_eq_zero_of_le p (by decide : 3 ≤ 3), zero_mul]

private lemma first_moment_dvd (p m : ℕ) (hp : p.Prime) (h3 : 3 < p) (h7 : p ≠ 7)
    (hbil : bilateral p m) (hreg : regular p m) :
    (p:ZMod (p^3)) ∣ H p m 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let φ := ZMod.castHom (show p ∣ p^3 from dvd_pow_self _ (by decide)) (ZMod p)
  have hG : φ (G p m 0) = 0 :=
    (kernel1 p hp _).mp (dvd_trans (dvd_pow_self _ (by decide)) (hreg.1 0))
  have hu : IsUnit (63:ZMod p) := by
    simpa only [map_ofNat] using (unit_63 p hp h3 h7).map φ
  have he := congrArg φ (hbil 0)
  simp only [map_sub, map_neg, map_ofNat, map_mul, map_add, map_pow, map_natCast,
    ZMod.natCast_self, hG, mul_zero, zero_mul, Nat.cast_zero] at he
  apply (kernel1 p hp _).mpr
  change φ (H p m 0) = 0
  apply sq_eq_zero_iff.mp
  apply hu.mul_left_cancel
  linear_combination he

private lemma G_delta_dvd (p m t : ℕ) (hreg : regular p m) :
    (p:ZMod (p^3))^2 ∣ G p m t - ((1-(t:ZMod (p^3)))*G p m 0 + t*G p m 1) :=
  dvd_sub (hreg.1 t) (dvd_add (dvd_mul_of_dvd_right (hreg.1 0) _)
    (dvd_mul_of_dvd_right (hreg.1 1) _))

/-- Remove the affine part of the bilateral identity at t=0 and t=1. -/
private lemma moment_delta (p m t : ℕ) (hp : p.Prime) (h3 : 3 < p) (h7 : p ≠ 7)
    (hbil : bilateral p m) (hreg : regular p m) (hH : (p:ZMod (p^3)) ∣ H p m 0) :
    K p m 0 * (G p m t - ((1-(t:ZMod (p^3)))*G p m 0 + t*G p m 1)) =
      (p:ZMod (p^3))^2 * ((t:ZMod (p^3))^2-t) := by
  have hK : (p:ZMod (p^3)) ∣ K p m t - ((1-(t:ZMod (p^3)))*K p m 0 + t*K p m 1) := by
    rw [show K p m t - ((1-(t:ZMod (p^3)))*K p m 0 + t*K p m 1) =
      (K p m t - K p m 0) - (t:ZMod (p^3))*(K p m 1 - K p m 0) by ring]
    exact dvd_sub (hreg.2.2 t) (dvd_mul_of_dvd_right (hreg.2.2 1) _)
  have hg := G_delta_dvd p m t hreg
  have hh := hreg.2.1 t
  have hG0 : (p:ZMod (p^3)) ∣ G p m 0 := dvd_trans (dvd_pow_self _ (by decide)) (hreg.1 0)
  have h0 := hbil 0
  have h1 := hbil 1
  rw [Nat.cast_zero] at h0
  rw [Nat.cast_one] at h1
  apply (unit_63 p hp h3 h7).mul_left_cancel
  linear_combination -hbil t + (1-(t:ZMod (p^3))) * h0 + (t:ZMod (p^3)) * h1
    + 63 * (cubic_vanish hh hH) - 63 * (cubic_vanish (hreg.1 0) hK)
    - 32 * (cubic_vanish hg hH) - 32 * (cubic_vanish hh hG0)
    - 16 * (cubic_vanish hg hG0)

private lemma unit_of_delta (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (k x : ZMod (p^3))
    (hx : (p:ZMod (p^3))^2 ∣ x)
    (he : k*x = (p:ZMod (p^3))^2*2) : IsUnit k := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val k]
  apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<3)).mpr
  intro hd
  have hk : (p:ZMod (p^3)) ∣ k := by
    rw [← ZMod.natCast_zmod_val k]
    obtain ⟨r, hr⟩ := hd
    exact ⟨r, by rw [hr, Nat.cast_mul]⟩
  have hz : (p:ZMod (p^3))^2 * 2 = 0 := by
    rw [← he, mul_comm]
    exact cubic_vanish hx hk
  have hdiv : p^3 ∣ p^2*2 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_pow, Nat.cast_two]
    exact hz
  rw [show p^3 = p^2*p by ring] at hdiv
  exact Nat.not_dvd_of_pos_of_lt (by omega) (show 2<p by omega)
    (Nat.dvd_of_mul_dvd_mul_left (by positivity) hdiv)

lemma first_two_moments (p m : ℕ) (hp : p.Prime) (_hm : p=2*m+1) (h3 : 3 < p) (h7 : p ≠ 7)
    (hbil : bilateral p m) (hreg : regular p m) :
    (p:ZMod (p^3)) ∣ H p m 0 ∧ IsUnit (K p m 0) := by
  have hH := first_moment_dvd p m hp h3 h7 hbil hreg
  refine ⟨hH, unit_of_delta p hp h3 _ _ (G_delta_dvd p m 2 hreg) ?_⟩
  have he := moment_delta p m 2 hp h3 h7 hbil hreg hH
  rw [he, Nat.cast_two, show (2:ZMod (p^3))^2-2=2 by ring]

end BalaCubic

/-! ## Comparison of coefficients at block boundaries -/

namespace BalaCubic
def res (p m : ℕ) : Finset ℕ := (range m).filter fun i => ¬p ∣ i

lemma mem_res {p m i : ℕ} : i ∈ res p m ↔ i < m ∧ ¬p ∣ i := by
  simp [res]

lemma refl_res {p m : ℕ} (hm : p ∣ m) {i : ℕ} (hi : i ∈ res p m) :
    m-i ∈ res p m := by
  obtain ⟨h,h'⟩ := mem_res.mp hi
  have hn : i ≠ 0 := by rintro rfl; exact h' (dvd_zero _)
  refine mem_res.mpr ⟨by omega, fun h0 => ?_⟩
  exact h' (by simpa [Nat.sub_sub_self h.le] using Nat.dvd_sub hm h0)

def dbl (m i : ℕ) : ℕ := if 2*i < m then 2*i else 2*i-m

lemma dbl_res {p m : ℕ} (hp : p.Prime) (h3 : 3 < p) (hm : p ∣ m)
    {i : ℕ} (hi : i ∈ res p m) : dbl m i ∈ res p m := by
  obtain ⟨h,h'⟩ := mem_res.mp hi
  have hn := hp.not_dvd_mul (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) : ¬ p ∣ 2) h'
  unfold dbl
  split_ifs with hh
  · exact mem_res.mpr ⟨hh,hn⟩
  · refine mem_res.mpr ⟨by omega, fun h0 => ?_⟩
    exact hn (by simpa [Nat.sub_add_cancel (by omega : m ≤ 2*i)] using Nat.dvd_add h0 hm)

lemma dbl_sum {p m : ℕ} (hp : p.Prime) (h3 : 3 < p) (hm : p ∣ m)
    (hodd : Odd m) {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    (∑ i ∈ res p m, f (dbl m i)) = ∑ i ∈ res p m, f i := by
  obtain ⟨u,hu⟩ := hodd
  refine sum_bij (fun i _ => dbl m i) (fun _ h => dbl_res hp h3 hm h) ?_ ?_ (by intros; rfl)
  · intro i hi j hj he
    have := (mem_res.mp hi).1
    have := (mem_res.mp hj).1
    unfold dbl at he
    split_ifs at he <;> omega
  · intro j hj
    obtain ⟨h,hn⟩ := mem_res.mp hj
    by_cases he : j%2=0
    · refine ⟨j/2, mem_res.mpr ⟨by omega, fun h0 => ?_⟩, by unfold dbl; split <;> omega⟩
      exact hn (by simpa [show 2*(j/2) = j by omega] using dvd_mul_of_dvd_right h0 2)
    · refine ⟨(j+m)/2, mem_res.mpr ⟨by omega, fun h0 => ?_⟩, by unfold dbl; split <;> omega⟩
      have : p ∣ j+m := by
        simpa [show 2*((j+m)/2) = j+m by omega] using dvd_mul_of_dvd_right h0 2
      exact hn ((Nat.dvd_add_iff_left hm).mpr this)

lemma zero_products {R : Type*} [CommRing R] {d : R} (hd : d^3=0) (w : R)
    (f : ℕ → R) (s : Finset ℕ) :
    (∏ i ∈ s, (1 - w * (d^2 * f i))) = 1 - w * ∑ i ∈ s, d^2 * f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, ih, sum_insert ha, ← mul_sum]
    linear_combination (d * w^2 * f a * ∑ i ∈ s, f i) * hd

lemma diff_prod_dvd {R : Type*} [CommRing R] (d w : R) (f : ℕ → R) (s : Finset ℕ) :
    d ∣ (∏ i ∈ s, (f i + d*w)) - ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    obtain ⟨y,hy⟩ := ih
    exact ⟨f a*y + w * ∏ i ∈ s, (f i + d*w), by linear_combination (f a)*hy⟩

lemma square_cancel {R : Type*} [CommRing R] {d x y : R} (hd : d^3=0)
    (h : d ∣ x-y) (h2 : x^2=y^2) (hu : IsUnit (2:R)) (hy : IsUnit y) : x=y := by
  have h3 : (x-y)^3=0 := by
    obtain ⟨w,hw⟩ := h
    rw [hw, mul_pow, hd, zero_mul]
  apply ((hu.mul hy).pow 2).mul_right_cancel
  linear_combination h3 - (x-3*y)*h2

lemma zunit {p m i : ℕ} (hp : p.Prime) (hm : ∃ r : ℕ, m=p^r) (hi : ¬p ∣ i) :
    IsUnit (i : ZMod (m^3)) := by
  obtain ⟨r,rfl⟩ := hm
  exact (ZMod.isUnit_iff_coprime _ _).mpr (((hp.coprime_iff_not_dvd.mpr hi).symm.pow_right r).pow_right 3)

lemma invsq_zero {p m : ℕ} (hp : p.Prime) (h3 : 3<p) (hm : p ∣ m)
    (hpow : ∃ r : ℕ, m=p^r) (hodd : Odd m) :
    (∑ i ∈ res p m, (m:ZMod (m^3))^2 * ((i:ZMod (m^3))⁻¹)^2) = 0 := by
  let f : ℕ → ZMod (m^3) := fun i => (m:ZMod (m^3))^2 * ((i:ZMod (m^3))⁻¹)^2
  have hd : (m:ZMod (m^3))^3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have he (i : ℕ) (hi : i ∈ res p m) : 4 * f (dbl m i) = f i := by
    have hiu := zunit hp hpow (mem_res.mp hi).2
    have hju := zunit hp hpow (mem_res.mp (dbl_res hp h3 hm hi)).2
    apply ((hiu.mul hju).pow 2).mul_right_cancel
    let j := dbl m i
    have ha : (m:ZMod (m^3))^2 * (j:ZMod (m^3))^2 = (m:ZMod (m^3))^2 * (2*i)^2 := by
      unfold j dbl
      split_ifs with h
      · norm_cast
      · rw [Nat.cast_sub (by omega)]
        push_cast
        linear_combination ((m:ZMod (m^3)) - 4*i)*hd
    unfold f
    have hi' := ZMod.mul_inv_of_unit _ hiu
    have hj' := ZMod.mul_inv_of_unit _ hju
    calc
      _ = (m:ZMod (m^3))^2 * (2*i)^2 *
          ((j:ZMod (m^3))*(j:ZMod (m^3))⁻¹)^2 := by unfold j; ring
      _ = (m:ZMod (m^3))^2 * (j:ZMod (m^3))^2 := by rw [hj', one_pow, mul_one, ha]
      _ = _ := by
        conv_lhs => rw [← mul_one (_ * _), ← one_pow 2, ← hi']
        unfold j
        ring
  have hs := sum_congr (rfl : res p m = res p m) he
  rw [← mul_sum, dbl_sum hp h3 hm hodd f] at hs
  have hu : IsUnit (3 : ZMod (m^3)) := by
    simpa using zunit (i:=3) hp hpow (Nat.not_dvd_of_pos_of_lt (by omega) h3)
  change (∑ i ∈ res p m, f i) = 0
  apply hu.mul_right_cancel
  linear_combination hs

lemma block_reflect {p m : ℕ} (hm : p ∣ m) (w : ZMod (m^3)) :
    (∏ i ∈ res p m, ((i:ZMod (m^3)) + (m:ZMod (m^3))*w))^2 =
      ∏ i ∈ res p m, (((i:ZMod (m^3)) + (m:ZMod (m^3))*w) * ((m:ZMod (m^3))-(i:ZMod (m^3)) + (m:ZMod (m^3))*w)) := by
  rw [pow_two, prod_mul_distrib]
  congr 1
  symm
  refine prod_nbij' (fun i => m-i) (fun i => m-i) (fun _ => refl_res hm) (fun _ => refl_res hm)
    (fun _ h => Nat.sub_sub_self (mem_res.mp h).1.le)
    (fun _ h => Nat.sub_sub_self (mem_res.mp h).1.le) ?_
  intro i hi
  rw [Nat.cast_sub (mem_res.mp hi).1.le]

lemma block_translate {p m : ℕ} (hp : p.Prime) (h3 : 3<p) (hm : p ∣ m)
    (hpow : ∃ r : ℕ, m=p^r) (hodd : Odd m) (w : ZMod (m^3)) :
    (∏ i ∈ res p m, ((i:ZMod (m^3)) + (m:ZMod (m^3))*w)) = ∏ i ∈ res p m, (i:ZMod (m^3)) := by
  have hd : (m:ZMod (m^3))^3=0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hu : IsUnit (2 : ZMod (m^3)) := by
    simpa using zunit (i:=2) hp hpow (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  refine square_cancel hd (diff_prod_dvd _ _ _ _) ?_ hu
    (IsUnit.prod_iff.mpr fun i hi => zunit hp hpow (mem_res.mp hi).2)
  have hb := block_reflect hm 0
  simp only [mul_zero, add_zero] at hb
  rw [block_reflect hm w, hb]
  have he (i : ℕ) (hi : i ∈ res p m) :
      ((i:ZMod (m^3)) + (m:ZMod (m^3))*w) * ((m:ZMod (m^3))-(i:ZMod (m^3)) + (m:ZMod (m^3))*w) =
      ((i:ZMod (m^3)) * ((m:ZMod (m^3))-(i:ZMod (m^3)))) *
        (1-(w*(w+1)) * ((m:ZMod (m^3))^2 * ((i:ZMod (m^3))⁻¹)^2)) := by
    have hi' := ZMod.mul_inv_of_unit _ (zunit hp hpow (mem_res.mp hi).2)
    linear_combination ((i:ZMod (m^3)) * w * (w+1) * ((i:ZMod (m^3))⁻¹)^2)*hd -
      ((m:ZMod (m^3))^2 * w * (w+1) * ((i:ZMod (m^3)) * (i:ZMod (m^3))⁻¹+1)) * hi'
  rw [prod_congr rfl he, prod_mul_distrib, zero_products hd _ (fun i => ((i:ZMod (m^3))⁻¹)^2), invsq_zero hp h3 hm hpow hodd,
      mul_zero, sub_zero, mul_one]

def stripped (p n : ℕ) : ℕ := ∏ i ∈ res p n, i

lemma strip_fact {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p*k).factorial = p^k * k.factorial * stripped p (p*k) := by
  have he : (p*k).factorial = ∏ i ∈ range (p*k+1), if i=0 then 1 else i := by
    rw [prod_range_succ', Nat.factorial_eq_prod_range_add_one]
    simp
  have hf : (∏ i ∈ range (p*k+1) with p ∣ i, if i=0 then 1 else i) =
      ∏ j ∈ range (k+1), if j=0 then 1 else p*j := by
    symm
    refine prod_bij (fun j _ => p*j) ?_ ?_ ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨mem_range_succ_iff.mpr (Nat.mul_le_mul_left p
        (mem_range_succ_iff.mp hj)), dvd_mul_right p j⟩
    · intro i hi j hj he
      exact Nat.eq_of_mul_eq_mul_left hp.pos he
    · intro i hi
      obtain ⟨h,⟨j,rfl⟩⟩ := mem_filter.mp hi
      exact ⟨j, mem_range_succ_iff.mpr (Nat.le_of_mul_le_mul_left
        (mem_range_succ_iff.mp h) hp.pos), rfl⟩
    · intro i hi
      simp [hp.ne_zero]
  have hg : (∏ i ∈ range (p*k+1) with ¬p ∣ i, if i=0 then 1 else i) =
      stripped p (p*k) := by
    have eq : (range (p*k+1)).filter (fun i => ¬ p ∣ i) = res p (p*k) := by
      ext i
      simp only [mem_filter, mem_range_succ_iff, mem_res]
      exact ⟨fun h => ⟨lt_of_le_of_ne h.1 (by rintro rfl; exact h.2 (dvd_mul_right _ _)), h.2⟩,
        fun h => ⟨h.1.le,h.2⟩⟩
    rw [eq]
    unfold stripped
    apply prod_congr rfl
    intro i hi
    exact if_neg (by rintro rfl; exact (mem_res.mp hi).2 (dvd_zero _))
  rw [he, ← prod_filter_mul_prod_filter_not _ (fun i => p ∣ i), hf, hg, prod_range_succ']
  simp only [Nat.succ_ne_zero, if_false, if_true, mul_one, prod_mul_distrib, prod_const,
    card_range, prod_range_add_one_eq_factorial]

lemma strip_choose {p n k : ℕ} (hp : p.Prime) (hk : k ≤ n) :
    (p*n).choose (p*k) * (stripped p (p*k) * stripped p (p*(n-k))) =
      n.choose k * stripped p (p*n) := by
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left p hk)
  rw [← Nat.mul_sub_left_distrib, strip_fact hp n, strip_fact hp k, strip_fact hp (n-k)] at he
  have hpow : p^k * p^(n-k) = p^n := by rw [← pow_add, Nat.add_sub_of_le hk]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < p^n * k.factorial * (n-k).factorial by
    have := hp.pos; positivity)
  calc
    _ = (p*n).choose (p*k) * (p^k * k.factorial * stripped p (p*k)) *
          (p^(n-k) * (n-k).factorial * stripped p (p*(n-k))) := by
      conv_lhs => rw [← hpow]
      ring
    _ = _ := by
      rw [he, ← Nat.choose_mul_factorial_mul_factorial hk]
      ring

lemma strip_blocks {p m : ℕ} (hp : p.Prime) (h3 : 3<p) (hm : p ∣ m)
    (hpow : ∃ r : ℕ, m=p^r) (hodd : Odd m) (n : ℕ) :
    (stripped p (m*n) : ZMod (m^3)) = (stripped p m : ZMod (m^3))^n := by
  induction n with
  | zero => simp [stripped, res]
  | succ n ih =>
    have he : stripped p (m*(n+1)) = stripped p (m*n) * (∏ i ∈ res p m, (i + m*n)) := by
      unfold stripped res
      rw [Nat.mul_succ, prod_filter, prod_range_add, prod_filter, prod_filter]
      congr 1
      apply prod_congr rfl
      intro i hi
      simp only [← Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hm n)]
      rw [Nat.add_comm]
    rw [he, Nat.cast_mul, ih, pow_succ (stripped p m : ZMod (m^3)) n]
    congr 1
    rw [Nat.cast_prod]
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [block_translate hp h3 hm hpow hodd (n : ZMod (m^3)), stripped, Nat.cast_prod]

lemma strip_add {p m a b : ℕ} (hp : p.Prime) (h3 : 3<p) (hm : p ∣ m)
    (hpow : ∃ r : ℕ, m=p^r) (hodd : Odd m) (ha : m ∣ a) (hb : m ∣ b) :
    (stripped p (a+b) : ZMod (m^3)) = (stripped p a : ZMod (m^3)) * stripped p b := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  rw [← mul_add, strip_blocks hp h3 hm hpow hodd, strip_blocks hp h3 hm hpow hodd,
    strip_blocks hp h3 hm hpow hodd, pow_add]

lemma dvd_times_choose (n k : ℕ) : n ∣ n.choose k * k := by
  cases k with
  | zero => simp
  | succ k =>
    cases n with
    | zero => simp
    | succ n =>
      rw [← Nat.add_one_mul_choose_eq]
      exact dvd_mul_right _ _

lemma stripped_unit {p : ℕ} (hp : p.Prime) (s n : ℕ) :
    IsUnit (stripped p n : ZMod ((p^s)^3)) := by
  rw [stripped, Nat.cast_prod]
  exact IsUnit.prod_iff.mpr fun _ hi => zunit hp ⟨s,rfl⟩ (mem_res.mp hi).2

/-- Jacobsthal's congruence with enough divisibility to compare the cubes. -/
lemma choose_cube {p n k s : ℕ} (hp : p.Prime) (h3 : 3<p) (hs : 0<s)
    (hn : p^s ∣ p*n) (hk : k ≤ n) :
    ((p*n).choose (p*k) : ZMod ((p^s)^3)) ^ 3 = (n.choose k : ZMod ((p^s)^3)) ^ 3 := by
  let m := Nat.gcd (p^s) (p*k)
  have hmd : m ∣ p^s := Nat.gcd_dvd_left _ _
  have hm : p ∣ m := Nat.dvd_gcd (dvd_pow_self _ hs.ne') (dvd_mul_right _ _)
  obtain ⟨r,hr,he⟩ := (Nat.dvd_prime_pow hp).mp hmd
  have hodd : Odd m := he ▸ (hp.odd_of_ne_two (by omega)).pow
  have hmk : m ∣ p*k := Nat.gcd_dvd_right _ _
  have hmk' : m ∣ p*(n-k) := by
    rw [Nat.mul_sub_left_distrib]
    exact Nat.dvd_sub (hmd.trans hn) hmk
  have hpow : p^s ∣ n.choose k * m := by
    unfold m
    rw [← Nat.gcd_mul_left]
    refine Nat.dvd_gcd (dvd_mul_left _ _) ?_
    apply hn.trans
    rw [mul_left_comm]
    exact Nat.mul_dvd_mul_left _ (dvd_times_choose n k)
  let V := stripped p (p*n)
  let U := stripped p (p*k) * stripped p (p*(n-k))
  have hVU : V ≡ U [MOD m^3] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold U V
    rw [Nat.cast_mul, ← strip_add hp h3 hm ⟨r,he⟩ hodd hmk hmk', ← mul_add,
      Nat.add_sub_of_le hk]
  have hVU3 := (hVU.pow 3).mul_left' ((n.choose k)^3)
  have hc : (p^s)^3 ∣ n.choose k^3 * m^3 := by
    rw [← mul_pow]
    exact pow_dvd_pow_of_dvd hpow 3
  have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hVU3.of_dvd hc)
  have he' : (p*n).choose (p*k) * U = n.choose k * V := strip_choose hp hk
  rw [← mul_pow, ← he', mul_pow] at heq
  simp only [Nat.cast_pow, Nat.cast_mul] at heq
  have hu : IsUnit (U : ZMod ((p^s)^3)) := by
    unfold U
    rw [Nat.cast_mul]
    exact (stripped_unit hp _ _).mul (stripped_unit hp _ _)
  exact (hu.pow 3).mul_right_cancel heq

end BalaCubic

/-! ## Integral products and comparison of the two Legendre coefficients -/

open Finset
namespace Lift4

def oddRecip (p i : ℕ) : ZMod p := ∑ j ∈ range i, (((2*j+1 : ℕ) : ZMod p))⁻¹
def harm (p i : ℕ) : ZMod p := ∑ j ∈ range i, (((j+1 : ℕ) : ZMod p))⁻¹
def fcoef (p i : ℕ) : ZMod p := 4 * oddRecip p i - 2 * harm p i

variable {R : Type*} [CommRing R]

def P (m : ℕ) (z : R) : R := ∑ i ∈ range (m+1), (m.choose i : R)^2 * z^i
def Pder (m : ℕ) (z : R) : R :=
  ∑ i ∈ range (m+1), (m.choose i : R)^2 * i * z^(i-1)
def J (p m : ℕ) (c : ZMod p →+* R) (z : R) : R :=
  ∑ i ∈ range (m+1), (m.choose i : R)^2 * c (oddRecip p i) * z^i
def F (p m : ℕ) (c : ZMod p →+* R) (z : R) : R :=
  ∑ i ∈ range (m+1), (m.choose i : R)^2 * c (fcoef p i) * z^i

end Lift4

namespace Lift4

open CentralSquare

def divPiece (p s : ℕ) := if p ∣ s then s / p else s
def numPiece (p s : ℕ) := if p ∣ s then p else p^2

lemma divPiece_unit {R : Type*} [CommRing R] {p b s : ℕ}
    (hp : p.Prime) (hz : (p:R)^b = 0) (hs : 0 < s) (hl : s < p^2) :
    IsUnit (divPiece p s : R) := by
  have h : ¬ p ∣ divPiece p s := by
    unfold divPiece
    split_ifs with hd
    · intro h
      apply Nat.not_dvd_of_pos_of_lt hs hl
      rw [pow_two]
      have hy := Nat.mul_dvd_mul_left p h
      rwa [Nat.mul_div_cancel' hd] at hy
    · exact hd
  have hu := ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right b).cast (R:=R)
  rwa [Nat.cast_pow, hz, isCoprime_zero_right] at hu

lemma pieces (p s : ℕ) :
    (s:ℤ) * (numPiece p s : ℤ) = (p:ℤ)^2 * (divPiece p s : ℤ) := by
  suffices s*numPiece p s = p^2*divPiece p s by exact_mod_cast this
  unfold numPiece divPiece
  split_ifs with h
  · rw [pow_two, mul_assoc, Nat.mul_div_cancel' h, mul_comm]
  · ring

lemma int_products (p n : ℕ) (hn : p^2=2*n+1) (k : ℕ) (hk : k ≤ n) :
    let U := fun j : ℕ => (divPiece p (2*j+1):ℤ)
    let B := fun j : ℕ => (numPiece p (2*j+1):ℤ)
    (V n k : ℤ) * (∏ j ∈ range k, U j) =
      ((2*k).choose k:ℤ) * (∏ j ∈ range k, (U j - B j)) ∧
    (W n k : ℤ) * (∏ j ∈ range k, U j) =
      ((2*k).choose k:ℤ) * (∏ j ∈ range k, (U j + B j)) := by
  intro U B
  induction k with
  | zero => simp [V,W]
  | succ k ih =>
    obtain ⟨hv,hw,hc⟩ := vw_succ (R:=ℤ) hn (show k<n by omega)
    obtain ⟨iv,iw⟩ := ih (by omega)
    have he := pieces p (2*k+1)
    push_cast at hv hw he
    change (2*(k:ℤ)+1)*B k = (p:ℤ)^2 * U k at he
    simp only [prod_range_succ]
    constructor
    · apply mul_left_cancel₀ (show ((k:ℤ)+1) ≠ 0 by omega)
      linear_combination (∏ j ∈ range k, U j)*U k*hv -
        (∏ j ∈ range k, (U j - B j))*(U k-B k)*hc +
        (4*k+2-2*(p:ℤ)^2)*U k*iv + 2*((2*k).choose k:ℤ)*(∏ j ∈ range k, (U j - B j))*he
    · apply mul_left_cancel₀ (show ((k:ℤ)+1) ≠ 0 by omega)
      linear_combination (∏ j ∈ range k, U j)*U k*hw -
        (∏ j ∈ range k, (U j + B j))*(U k+B k)*hc +
        (4*k+2+2*(p:ℤ)^2)*U k*iw - 2*((2*k).choose k:ℤ)*(∏ j ∈ range k, (U j + B j))*he

end Lift4
namespace Lift4
open CentralSquare

variable {R : Type*} [CommRing R]

lemma ring_products (p n : ℕ) (hn : p^2=2*n+1) (k : ℕ) (hk : k ≤ n) :
    let U := fun j : ℕ => (divPiece p (2*j+1):R)
    let B := fun j : ℕ => (numPiece p (2*j+1):R)
    (V n k : R) * (∏ j ∈ range k, U j) =
      ((2*k).choose k:R) * (∏ j ∈ range k, (U j - B j)) ∧
    (W n k : R) * (∏ j ∈ range k, U j) =
      ((2*k).choose k:R) * (∏ j ∈ range k, (U j + B j)) := by
  obtain ⟨h1,h2⟩ := int_products p n hn k hk
  have h1' := congrArg (Int.cast : ℤ → R) h1
  have h2' := congrArg (Int.cast : ℤ → R) h2
  simp only [V, W, Int.cast_mul, Int.cast_prod, Int.cast_natCast, Int.cast_add, Int.cast_sub,
    Int.cast_pow, Int.cast_neg, Int.cast_ofNat] at h1' h2'
  exact ⟨h1',h2'⟩

lemma lift_eq {p a b : ℕ} {x : R} (hz : x*p=0) (he : (a:ZMod p) = (b:ZMod p)) :
    x*(a:R) = x*b := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  have e (i : ℕ) : x*(i:R) = x*((i%p:ℕ):R) := by
    have he' := congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div i p)
    rw [Nat.cast_add, Nat.cast_mul] at he'
    rw [← he', mul_add, ← mul_assoc x (p:R), hz, zero_mul, add_zero]
  rw [e a, e b, show a%p = b%p from h]

def coeff (p s : ℕ) : ℕ :=
  if p ∣ s then (((s/p:ℕ):ZMod p)⁻¹).val else 0

lemma piece_eq {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hl : s < p^2)
    (x : R) (hz : x*(p:R)^2 = 0) :
    x*(numPiece p s : R) = x*p*(divPiece p s : R)*coeff p s := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  by_cases hd : p ∣ s
  · have h := divPiece_unit hp (b:=1) (by rw [pow_one, ZMod.natCast_self] : (p:ZMod p)^1=0) hs hl
    have he := (ZMod.mul_inv_of_unit _ h).symm
    rw [divPiece, if_pos hd] at he
    unfold divPiece numPiece coeff
    rw [if_pos hd, if_pos hd, if_pos hd, mul_assoc (x*(p:R)), ← Nat.cast_mul]
    conv_lhs => rw [← mul_one (x*(p:R)), ← Nat.cast_one (R:=R)]
    apply lift_eq
    · rwa [mul_assoc, ← pow_two]
    · rw [Nat.cast_one, Nat.cast_mul, ZMod.natCast_zmod_val]
      exact he
  · simp [numPiece, coeff, hd, hz]

lemma sqzero_product (s : Finset ℕ) (f : ℕ → R) (x : R) (hx : x^2=0) :
    ∏ i ∈ s, (1+x*f i) = 1+x*∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih]
    linear_combination f i * (∑ j ∈ s, f j) * hx

lemma pieces_unit {p n k b : ℕ} (hp : p.Prime) (hn : p^2=2*n+1)
    (hz : (p:R)^b = 0) (hk : k ≤ n) :
    IsUnit (∏ j ∈ range k, (divPiece p (2*j+1):R)) := by
  apply IsUnit.prod_iff.mpr
  intro j hj
  rw [mem_range] at hj
  exact divPiece_unit hp hz (by omega) (by omega)

end Lift4
namespace Lift4

lemma exceptional (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (t j : ℕ) (hj : j < p) :
    coeff p (2*(p*t+j)+1) = if j=m then (((2*t+1:ℕ):ZMod p)⁻¹).val else 0 := by
  unfold coeff
  by_cases h : j=m
  · rw [if_pos h, h, show 2*(p*t+m)+1=p*(2*t+1) by nlinarith,
        if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hp.pos]
  · have he : ¬ p ∣ 2*j+1 := by
      intro hd
      by_cases hl : j < m
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
      · exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < 2*j+1-p) (by omega)
          (Nat.dvd_sub hd (dvd_refl p))
    rw [if_neg h, show 2*(p*t+j)+1=p*(2*t)+(2*j+1) by ring,
        if_neg (mt (Nat.dvd_add_iff_right (dvd_mul_right p (2*t))).mpr he)]

lemma coeff_chunk {R : Type*} [AddCancelCommMonoid R] (p m : ℕ) (hp : p.Prime)
    (hm : p=2*m+1) (f : ℕ → R) (hf : f 0 = 0) (t i : ℕ) (hi : i ≤ m) :
    ∑ j ∈ range (p*t+i), f (coeff p (2*j+1)) =
    ∑ j ∈ range t, f ((((2*j+1:ℕ):ZMod p)⁻¹).val) := by
  have chunk (u : ℕ) :
      (∑ j ∈ range (p*u), f (coeff p (2*j+1))) =
      ∑ j ∈ range u, f ((((2*j+1:ℕ):ZMod p)⁻¹).val) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
      congr 1
      rw [sum_eq_single_of_mem m (mem_range.mpr (by omega : m < p))]
      · rw [exceptional p m hp hm u m (by omega), if_pos rfl]
      · intro j hj hjm
        rw [exceptional p m hp hm u j (mem_range.mp hj), if_neg hjm, hf]
  rw [sum_range_add, chunk, add_eq_left]
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hj
  rw [exceptional p m hp hm t j (by omega), if_neg (by omega), hf]

end Lift4
namespace Lift4
open CentralSquare

variable {R : Type*} [CommRing R]

lemma vw_expand (p n : ℕ) (hp : p.Prime) (hn : p^2=2*n+1)
    (hz : (p:R)^2=0) (k : ℕ) (hk : k ≤ n) :
    let L := (∑ j ∈ range k, coeff p (2*j+1):ℕ)
    (V n k : R) = ((2*k).choose k:R)*(1-p*(L:R)) ∧
    (W n k : R) = ((2*k).choose k:R)*(1+p*(L:R)) := by
  let U := fun j : ℕ => (divPiece p (2*j+1):R)
  let B := fun j : ℕ => (numPiece p (2*j+1):R)
  let f := fun j : ℕ => (coeff p (2*j+1) : R)
  have he (j : ℕ) (hj : j ∈ range k) : B j = (p:R)*U j*f j := by
    rw [mem_range] at hj
    have h := piece_eq hp (s:=2*j+1) (by omega) (by omega) (1:R) (by rw [hz,mul_zero])
    simpa only [one_mul] using h
  have hu := pieces_unit hp hn hz hk
  obtain ⟨hv,hw⟩ := ring_products (R:=R) p n hn k hk
  intro L
  change V n k * (∏ j ∈ range k, U j) = _ * (∏ j ∈ range k, (U j - B j)) at hv
  change W n k * (∏ j ∈ range k, U j) = _ * (∏ j ∈ range k, (U j + B j)) at hw
  have eL : (L:R)=∑ j ∈ range k, f j := by simp only [L, Nat.cast_sum, f]
  constructor
  · apply hu.mul_right_cancel
    have e : (∏ j ∈ range k, (U j - B j)) = ∏ j ∈ range k, U j*(1+(-(p:R))*f j) := by
      apply prod_congr rfl
      intro j hj
      rw [he j hj]
      ring
    rw [hv, e, prod_mul_distrib, sqzero_product _ _ _ (by rw [neg_sq,hz]), eL]
    ring
  · apply hu.mul_right_cancel
    have e : (∏ j ∈ range k, (U j + B j)) = ∏ j ∈ range k, U j*(1+(p:R)*f j) := by
      apply prod_congr rfl
      intro j hj
      rw [he j hj]
      ring
    rw [hw, e, prod_mul_distrib, sqzero_product _ _ _ hz, eL]
    ring

lemma vw_sum (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hz : (p:R)^2=0) (k : ℕ) (hk : k ≤ n) :
    V n k + W n k = 2 * ((2*k).choose k : R) := by
  obtain ⟨h1,h2⟩ := vw_expand p n hp (by nlinarith) hz k hk
  rw [h1,h2]
  ring

lemma vw_diff (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hz : (p:R)^2=0) (t i : ℕ) (ht : t ≤ m) (hi : i ≤ m) :
    (V n (p*t+i) : R) - W n (p*t+i) =
      -2 * (p:R) * ((oddRecip p t).val:R) * V n (p*t+i) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hk : p*t+i ≤ n := by nlinarith
  let L := (∑ j ∈ range (p*t+i), coeff p (2*j+1):ℕ)
  have hL : (p:R)*L = (p:R)*(oddRecip p t).val := by
    apply lift_eq (by rwa [← pow_two])
    unfold L
    rw [coeff_chunk p m hp hm (fun x => x) rfl t i hi, ZMod.natCast_zmod_val]
    simp only [Nat.cast_sum, ZMod.natCast_zmod_val, oddRecip]
  obtain ⟨h1,h2⟩ := vw_expand p n hp (by nlinarith) hz (p*t+i) hk
  rw [h1,h2, show (p:R)*(∑ j ∈ range (p*t+i), coeff p (2*j+1) : ℕ) =
     (p:R)*(oddRecip p t).val from hL]
  linear_combination -2*((oddRecip p t).val:R)^2*((2*(p*t+i)).choose (p*t+i):R)*hz

end Lift4

namespace Lift4
open CentralSquare
variable {R : Type*} [CommRing R]

lemma piece_eq_square {p s : ℕ} (hp : p.Prime) (hs : 0 < s) (hl : s < p^2)
    (hz : (p:R)^3=0) :
    (numPiece p s : R)^2 = (divPiece p s : R)^2 * ((p:R)^2 * (coeff p s:R)^2) := by
  have h := piece_eq hp hs hl (p:R) (by rw [← pow_succ', hz])
  by_cases hd : p ∣ s
  · rw [numPiece, if_pos hd] at h ⊢
    linear_combination (1 + (divPiece p s:R)*coeff p s)*h
  · simp only [numPiece, coeff, if_neg hd, Nat.cast_pow, Nat.cast_zero]
    linear_combination (p:R)*hz

lemma vw_pair (p n : ℕ) (hp : p.Prime) (hn : p^2=2*n+1)
    (hz : (p:R)^3=0) (k : ℕ) (hk : k ≤ n) :
    V n k * W n k = ((2*k).choose k:R)^2 *
      (1 - (p:R)^2 * ∑ j ∈ range k, (coeff p (2*j+1):R)^2) := by
  let U := fun j : ℕ => (divPiece p (2*j+1):R)
  let B := fun j : ℕ => (numPiece p (2*j+1):R)
  let f := fun j : ℕ => (coeff p (2*j+1) : R)^2
  have hu := pieces_unit hp hn hz hk
  obtain ⟨hv,hw⟩ := ring_products (R:=R) p n hn k hk
  change V n k * (∏ j ∈ range k, U j) = _ * (∏ j ∈ range k, (U j - B j)) at hv
  change W n k * (∏ j ∈ range k, U j) = _ * (∏ j ∈ range k, (U j + B j)) at hw
  have e : (∏ j ∈ range k, (U j - B j)) * (∏ j ∈ range k, (U j + B j)) =
      (∏ j ∈ range k, U j)^2 * (1 - (p:R)^2 * ∑ j ∈ range k, f j) := by
    have h0 : (-(p:R)^2)^2=0 := by rw [neg_sq]; linear_combination (p:R)*hz
    have heq : (1-(p:R)^2 * ∑ j ∈ range k, f j) =
        ∏ j ∈ range k, (1+(-(p:R)^2)*f j) := by rw [sqzero_product _ _ _ h0]; ring
    rw [heq, ← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro j hj
    rw [mem_range] at hj
    have h : B j ^2 = U j ^2 * ((p:R)^2 * f j) :=
      piece_eq_square hp (by omega : 0 < 2*j+1) (by omega) hz
    linear_combination -h
  apply (hu.pow 2).mul_right_cancel
  change _ * (∏ j ∈ range k, U j)^2 = _ * (∏ j ∈ range k, U j)^2
  rw [pow_two (∏ j ∈ range k, U j), mul_mul_mul_comm, hv, hw, mul_mul_mul_comm, e]
  unfold f
  ring

def correction (p t : ℕ) : ZMod (p^3) :=
   (1 - (p:ZMod (p^3))^2 * ∑ j ∈ range t, ((((2*j+1:ℕ):ZMod p)⁻¹).val:ZMod (p^3))^2)

lemma low_weight (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (t i : ℕ) (ht : t ≤ m) (hi : i ≤ m) :
    let k := p*t+i
    (n.choose k:ZMod (p^3)) * (n+k).choose k * (2*k).choose k * (-16)^k =
      ((2*k).choose k:ZMod (p^3))^3 * correction p t := by
  intro k
  have hk : k ≤ n := by unfold k; nlinarith
  have h := vw_pair p n hp (by nlinarith) (by rw [← Nat.cast_pow,ZMod.natCast_self] :
    (p:ZMod (p^3))^3=0) k hk
  unfold V W at h
  rw [mul_mul_mul_comm, ← mul_pow, show (-4:ZMod (p^3))*4 = -16 by norm_num] at h
  have e : (∑ j ∈ range k, (coeff p (2*j+1):ZMod (p^3))^2) =
      ∑ j ∈ range t, ((((2*j+1:ℕ):ZMod p)⁻¹).val:ZMod (p^3))^2 :=
    coeff_chunk p m hp hm (fun x => (x:ZMod (p^3))^2) (by simp) t i hi
  rw [e] at h
  unfold correction
  linear_combination ((2*k).choose k:ZMod (p^3))*h

end Lift4

/-! ## Two polynomial symmetries modulo p -/

namespace Lift4
open Polynomial
namespace Shift

/- The three polynomials differ only in the coefficient multiplier b.
   The differential operator is four times the Legendre equation. -/
variable {p m : ℕ}

private noncomputable def poly (m : ℕ) (b : ℕ → ZMod p) : (ZMod p)[X] :=
  ∑ i ∈ range (m+1), C ((m.choose i : ZMod p)^2 * b i) * X^i

private noncomputable def pp (p m : ℕ) : (ZMod p)[X] := poly m (fun _ => 1)

private noncomputable def op (u : (ZMod p)[X]) : (ZMod p)[X] :=
  4 * derivative (X * ((1-X) * derivative u)) - u

private lemma poly_coeff (m i : ℕ) (b : ℕ → ZMod p) :
    (poly m b).coeff i = (m.choose i : ZMod p)^2 * b i := by
  rw [poly, finsetSum_coeff, sum_eq_single i]
  · rw [coeff_C_mul_X_pow, if_pos rfl]
  · intro j hj hji
    rw [coeff_C_mul_X_pow, if_neg (Ne.symm hji)]
  · intro hi
    rw [mem_range, not_lt] at hi
    simp [Nat.choose_eq_zero_of_lt (show m < i by omega)]

private lemma poly_deg (m : ℕ) (b : ℕ → ZMod p) : (poly m b).natDegree ≤ m := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  simp [poly_coeff, Nat.choose_eq_zero_of_lt hi]

private lemma pp_coeff (p m i : ℕ) : (pp p m).coeff i = (m.choose i : ZMod p)^2 := by
  simp [pp, poly_coeff]

private lemma xder_coeff (u : (ZMod p)[X]) (i : ℕ) :
    (X * derivative u).coeff i = (i : ZMod p) * u.coeff i := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private lemma op_coeff (u : (ZMod p)[X]) (i : ℕ) :
    (op u).coeff i = 4 * ((i:ZMod p)+1)^2 * u.coeff (i+1) -
      (2*(i:ZMod p)+1)^2 * u.coeff i := by
  rw [op, coeff_sub, coeff_ofNat_mul, coeff_derivative, coeff_X_mul, sub_mul, one_mul,
    coeff_sub, coeff_derivative, xder_coeff]
  ring

private lemma choose_rec (hm : p = 2*m+1) (i : ℕ) :
    4 * ((i:ZMod p)+1)^2 * (m.choose (i+1):ZMod p)^2 =
      (2*(i:ZMod p)+1)^2 * (m.choose i:ZMod p)^2 := by
  by_cases hi : i ≤ m
  · have hc := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq m i)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi, Nat.cast_add_one] at hc
    have hm' : 2*(m:ZMod p)+1 = 0 := by
      simpa using (congrArg (Nat.cast : ℕ → ZMod p) hm.symm)
    have ht : 2*((i:ZMod p)+1)*(m.choose (i+1):ZMod p) =
        -((2*(i:ZMod p)+1) * (m.choose i:ZMod p)) := by
      linear_combination 2*hc + (m.choose i:ZMod p)*hm'
    linear_combination (2*((i:ZMod p)+1)*(m.choose (i+1):ZMod p) -
      (2*(i:ZMod p)+1) * (m.choose i:ZMod p))*ht
  · simp [Nat.choose_eq_zero_of_lt (show m < i by omega),
      Nat.choose_eq_zero_of_lt (show m < i+1 by omega)]

private lemma op_poly (hm : p = 2*m+1) (i : ℕ) (b : ℕ → ZMod p) :
    (op (poly m b)).coeff i =
      ((2*(i:ZMod p)+1)^2 * (m.choose i:ZMod p)^2) * (b (i+1)-b i) := by
  rw [op_coeff, poly_coeff, poly_coeff, ← mul_assoc, choose_rec hm i]
  ring

private lemma op_pp (hm : p = 2*m+1) : op (pp p m) = 0 := by
  ext i
  rw [pp, op_poly hm]
  simp

private lemma sq_inv [Fact p.Prime] (x : ZMod p) : x^2*x⁻¹ = x := by
  by_cases h : x=0
  · simp [h]
  · rw [sq, mul_assoc, mul_inv_cancel₀ h, mul_one]

private lemma op_j [Fact p.Prime] (hm : p = 2*m+1) :
    op (poly m (oddRecip p)) = 2 * (X * derivative (pp p m)) + pp p m := by
  ext i
  rw [op_poly hm, coeff_add, coeff_ofNat_mul, xder_coeff, pp_coeff]
  unfold oddRecip
  rw [sum_range_succ, add_sub_cancel_left]
  push_cast
  linear_combination (m.choose i:ZMod p)^2 * sq_inv (2*(i:ZMod p)+1)

private lemma op_f [Fact p.Prime] (hm : p = 2*m+1) :
    op (poly m (fcoef p)) = 4 * pp p m - 8 * ((1-X) * derivative (pp p m)) := by
  ext i
  rw [op_poly hm, coeff_sub, coeff_ofNat_mul, coeff_ofNat_mul, sub_mul, one_mul,
    coeff_sub, coeff_derivative, xder_coeff, pp_coeff, pp_coeff]
  have hinc : fcoef p (i+1) - fcoef p i =
      4 * (2*(i:ZMod p)+1)⁻¹ - 2 * ((i:ZMod p)+1)⁻¹ := by
    unfold fcoef oddRecip harm
    rw [sum_range_succ, sum_range_succ]
    push_cast
    ring
  rw [hinc, mul_sub]
  conv_lhs => rhs; rw [← choose_rec hm i]
  linear_combination 4*(m.choose i:ZMod p)^2 * sq_inv (2*(i:ZMod p)+1)
    - 8*(m.choose (i+1):ZMod p)^2 * sq_inv ((i:ZMod p)+1)

private lemma op_sub (u v : (ZMod p)[X]) : op (u-v) = op u - op v := by
  simp only [op, map_sub, mul_sub]
  ring

private lemma op_scale (a : ZMod p) (u : (ZMod p)[X]) : op (C a * u) = C a * op u := by
  ext i
  rw [op_coeff, coeff_C_mul, coeff_C_mul, coeff_C_mul, op_coeff]
  ring

private lemma op_sym (u : (ZMod p)[X]) : op (u.comp (1-X)) = (op u).comp (1-X) := by
  have hv : X * ((1-X)*derivative (u.comp (1-X))) =
      -(X * ((1-X) * derivative u)).comp (1-X) := by
    simp only [derivative_comp_one_sub_X, mul_comp, X_comp, sub_comp, one_comp]
    ring
  rw [op, hv, map_neg, derivative_comp_one_sub_X, neg_neg, op, sub_comp, mul_comp, ofNat_comp]
  rfl

private lemma reflect_deg (p : ℕ) : (1-X : (ZMod p)[X]).natDegree ≤ 1 :=
  (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_X_le)

private lemma reflect_bound (m : ℕ) (b : ℕ → ZMod p) :
    ((poly m b).comp (1-X)).natDegree ≤ m := by
  exact natDegree_comp_le.trans ((Nat.mul_le_mul (poly_deg m b) (reflect_deg p)).trans
    (by simp))

private lemma reflect_top (p m : ℕ) :
    ((pp p m).comp (1-X)).coeff m = (-1:ZMod p)^m := by
  rw [pp, poly, Polynomial.sum_comp, finsetSum_coeff]
  rw [sum_eq_single_of_mem m (mem_range_succ_iff.mpr le_rfl)]
  · rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul,
        coeff_pow_eq_ite_of_natDegree_le_of_le (reflect_deg p) (by simp)]
    simp [coeff_one]
  · intro i hi hne
    have hlt : i < m := lt_of_le_of_ne (mem_range_succ_iff.mp hi) hne
    rw [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    exact (natDegree_pow_le_of_le i (reflect_deg p)).trans_lt (by simpa using hlt)

/- On polynomials of degree at most m the homogeneous equation has one
   free coefficient. Since i+1 does not vanish for i<m the rest follow. -/
private lemma op_ker [hp : Fact p.Prime] (hm : p = 2*m+1)
    (u : (ZMod p)[X]) (hdeg : u.natDegree ≤ m) (hu : op u = 0) :
    u = C (u.coeff 0) * pp p m := by
  have hp2 := hp.out.two_le
  have htwo : (2:ZMod p) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  ext i
  rw [coeff_C_mul, pp_coeff]
  by_cases hi : i ≤ m
  · induction i with
    | zero => simp
    | succ i ih =>
      have hn : (i:ZMod p)+1 ≠ 0 := by
        rw [← Nat.cast_add_one, ne_eq, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have hi4 : (4:ZMod p) ≠ 0 := by
        rw [show (4:ZMod p) = 2^2 by ring]
        exact pow_ne_zero _ htwo
      have h := congrArg (fun v => Polynomial.coeff v i) hu
      change (op u).coeff i = (0 : (ZMod p)[X]).coeff i at h
      rw [op_coeff, coeff_zero, sub_eq_zero, ih (by omega)] at h
      apply mul_left_cancel₀ (mul_ne_zero hi4 (pow_ne_zero 2 hn))
      rw [h]
      linear_combination -(u.coeff 0) * choose_rec hm i
  · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega : m < i))]
    simp [Nat.choose_eq_zero_of_lt (by omega : m < i)]

private lemma symmetry [Fact p.Prime] (hm : p = 2*m+1) :
    (pp p m).comp (1-X) = C ((-1:ZMod p)^m) * pp p m := by
  have hs := op_ker hm ((pp p m).comp (1-X)) (reflect_bound _ _) (by
    rw [op_sym, op_pp hm, zero_comp])
  have h := congrArg (fun v => Polynomial.coeff v m) hs
  change ((pp p m).comp (1-X)).coeff m =
    (C (((pp p m).comp (1-X)).coeff 0) * pp p m).coeff m at h
  rw [reflect_top, coeff_C_mul, pp_coeff] at h
  simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one] at h
  rw [← h] at hs
  exact hs

private lemma sym_der [Fact p.Prime] (hm : p = 2*m+1) :
    (derivative (pp p m)).comp (1-X) = -C ((-1:ZMod p)^m) * derivative (pp p m) := by
  have h := congrArg (fun u => derivative u) (symmetry hm)
  change derivative ((pp p m).comp (1-X)) =
    derivative (C ((-1:ZMod p)^m) * pp p m) at h
  rw [derivative_comp_one_sub_X, derivative_C_mul] at h
  rw [neg_mul, ← h, neg_neg]

/- The reflected odd-reciprocal polynomial, multiplied by 4 times the
   symmetry sign, has exactly the same inhomogeneous term as F. -/
private lemma reflected_j [Fact p.Prime] (hm : p = 2*m+1) :
    op (C (4 * (-1:ZMod p)^m) * (poly m (oddRecip p)).comp (1-X)) =
      op (poly m (fcoef p)) := by
  rw [op_scale, op_sym, op_j hm, add_comp, mul_comp, mul_comp,
      ofNat_comp, X_comp, symmetry hm, sym_der hm, op_f hm,
      map_mul, map_ofNat]
  have hs : C ((-1:ZMod p)^m)^2 = 1 := by
    rw [← map_pow, ← pow_mul, mul_comm m, pow_mul, neg_one_sq, one_pow, map_one]
  linear_combination (4*pp p m - 8*((1-X)*derivative (pp p m))) * hs

private lemma same_up_to_pp [Fact p.Prime] (hm : p = 2*m+1) :
    ∃ a : ZMod p, poly m (fcoef p) -
      C (4 * (-1:ZMod p)^m) * (poly m (oddRecip p)).comp (1-X) = C a * pp p m := by
  refine ⟨_, op_ker hm _ ?_ ?_⟩
  · exact (natDegree_sub_le _ _).trans
      (max_le (poly_deg m _) ((natDegree_C_mul_le _ _).trans (reflect_bound m _)))
  · rw [op_sub, reflected_j hm, sub_self]

variable {R : Type*} [CommRing R]

private lemma eval_poly (m : ℕ) (b : ℕ → ZMod p) (c : ZMod p →+* R) (z : R) :
    (poly m b).eval₂ c z = ∑ i ∈ range (m+1), (m.choose i:R)^2 * c (b i) * z^i := by
  simp only [poly, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
  simp only [map_mul, map_pow, map_natCast]

private lemma eval_pp (m : ℕ) (c : ZMod p →+* R) (z : R) :
    (pp p m).eval₂ c z = P m z := by
  simp only [pp, eval_poly, map_one, mul_one, P]

private lemma eval_pp_der (m : ℕ) (c : ZMod p →+* R) (z : R) :
    (derivative (pp p m)).eval₂ c z = Pder m z := by
  simp only [pp, poly, map_sum, derivative_C_mul_X_pow, eval₂_finsetSum, eval₂_mul,
    eval₂_C, eval₂_X_pow]
  simp only [map_mul, map_pow, map_natCast, mul_one, Pder]

end Shift
open Shift

variable {R : Type*} [CommRing R]

lemma pfaff_rel (p m : ℕ) (hp : p.Prime) (hm : p = 2*m+1) (c : ZMod p →+* R) (z : R) :
    P m (1-z) = (-1:R)^m * P m z ∧
    Pder m (1-z) = -(-1:R)^m * Pder m z := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · have h := congrArg (eval₂ c z) (symmetry hm)
    simp only [eval₂_comp, eval₂_sub, eval₂_one, eval₂_X, eval_pp, eval₂_mul,
      eval₂_C] at h
    simpa only [map_pow, map_neg, map_one] using h
  · have h := congrArg (eval₂ c z) (sym_der hm)
    simp only [eval₂_comp, eval₂_sub, eval₂_one, eval₂_X, eval_pp_der, eval₂_mul,
      eval₂_neg, eval₂_C] at h
    simpa only [map_pow, map_neg, map_one] using h

lemma f_j_rel (p m : ℕ) (hp : p.Prime) (hm : p = 2*m+1) (c : ZMod p →+* R) (z : R)
    (hz : P m z = 0) :
    F p m c z = 4 * (-1:R)^m * J p m c (1-z) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := same_up_to_pp hm
  have h := congrArg (eval₂ c z) ha
  simp only [eval₂_comp, eval₂_sub, eval₂_one, eval₂_X, eval_pp, eval_poly, eval₂_mul,
    eval₂_C] at h
  simpa only [map_pow, map_neg, map_one, map_mul, map_ofNat, hz, mul_zero, sub_eq_zero, F, J] using h

end Lift4

/-! ## Differentiation in the quadratic algebra -/

namespace Lift4
open TrivSqZeroExt
variable {R : Type*} [CommRing R]

/-- Multiplicative infinitesimal variation of a ring element. -/
def varMul (z u : R) : TrivSqZeroExt R R := ⟨z, z*u⟩

lemma var_fst (z u : R) : (varMul z u).fst = z := rfl
lemma var_snd (z u : R) : (varMul z u).snd = z*u := rfl

lemma var_mul (z u w v : R) : varMul z u * varMul w v = varMul (z*w) (u+v) := by
  apply TrivSqZeroExt.ext
  · rfl
  simp only [snd_mul, var_fst, var_snd, smul_eq_mul, op_smul_eq_mul]
  ring

lemma var_neg (z u : R) : -varMul z u = varMul (-z) u := by
  apply TrivSqZeroExt.ext
  · rfl
  simp only [snd_neg, var_snd, neg_mul]

lemma var_pow (z u : R) (k : ℕ) : varMul z u ^ k = varMul (z^k) (k*u) := by
  induction k with
  | zero =>
    apply TrivSqZeroExt.ext
    · simp only [pow_zero, fst_one, var_fst]
    · simp only [pow_zero, snd_one, var_snd, Nat.cast_zero, zero_mul, mul_zero]
  | succ k ih =>
    rw [pow_succ, ih, var_mul, pow_succ, Nat.cast_succ, add_mul, one_mul]

lemma var_nat (n : ℕ) : (n : TrivSqZeroExt R R) = varMul (n:R) 0 := by
  apply TrivSqZeroExt.ext
  · rfl
  rw [snd_natCast, var_snd, mul_zero]

lemma var_complement (z : R) : 1 - varMul z (1-z) = varMul (1-z) (-z) := by
  apply TrivSqZeroExt.ext
  · rfl
  simp only [snd_sub, snd_one, var_snd]
  ring

end Lift4

namespace Lift4
open TrivSqZeroExt CentralSquare
variable {R : Type*} [CommRing R]

def thetaD (n : ℕ) (z : R) : R :=
  ∑ k ∈ range (n+1), (k:R) * ((n.choose k:R) * (n+k).choose k * z^k)

def thetaH (n : ℕ) (z : R) : R :=
  ∑ k ∈ range (n+1), (k:R) * ((n.choose k:R)^2 * z^k)

def thetaE (n : ℕ) (z : R) : R :=
  ∑ k ∈ range (n+1), (k:R) * ((n.choose k:R) * (n+k).choose k * (2*k).choose k * z^k)

lemma dH (n : ℕ) (z u : R) : (H n (varMul z u)).snd = u * thetaH n z := by
  rw [H, thetaH, snd_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [var_nat, var_pow, var_pow, var_mul, var_snd]
  ring

lemma rD (n : ℕ) (z u : R) : (D n (varMul z u)).fst = D n z := by
  simp only [D, fst_sum, fst_mul, fst_natCast, fst_pow, var_fst]

lemma dD (n : ℕ) (z u : R) : (D n (varMul z u)).snd = u * thetaD n z := by
  rw [D, thetaD, snd_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [var_nat, var_nat, var_pow, var_mul, var_mul, var_snd]
  ring

lemma dE (n : ℕ) (z u : R) : (E n (varMul z u)).snd = u * thetaE n z := by
  rw [E, thetaE, snd_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [var_nat, var_nat, var_nat, var_pow, var_mul, var_mul, var_mul, var_snd]
  ring

lemma diff_clausen
    (cl : ∀ (n : ℕ) (a : TrivSqZeroExt R R), D n a ^ 2 = E n (a*(1+a)))
    (n : ℕ) (z : R) :
    2*(1-z)*D n (-z)*thetaD n (-z) = (1-2*z)*thetaE n (-(z*(1-z))) := by
  have h := congrArg TrivSqZeroExt.snd (cl n (-varMul z (1-z)))
  rw [← sub_eq_add_neg, var_complement, var_neg, var_mul, sq, snd_mul, rD, dD, dE] at h
  simp only [smul_eq_mul, op_smul_eq_mul, neg_mul] at h ⊢
  linear_combination h

lemma diff_landen (n : ℕ) (x : R) :
    2*(1-x)*thetaH n (x^2) =
    ∑ k ∈ range (n+1), ((1+x)*k-2*(n:R)*x) * ((n.choose k:R)*((2*k).choose k:R)*
      x^k*((1-x)^2)^(n-k)) := by
  have h := congrArg TrivSqZeroExt.snd (landen n (varMul x (1-x)))
  rw [var_pow, dH, Nat.cast_ofNat, snd_sum] at h
  rw [h]
  apply sum_congr rfl
  intro i hi
  rw [var_complement, var_nat, var_nat, var_pow, var_pow, var_pow, var_mul, var_mul,
    var_mul, var_snd, Nat.cast_sub (mem_range_succ_iff.mp hi), Nat.cast_ofNat]
  ring

end Lift4

namespace Lift4
open CentralSquare
variable {R : Type*} [CommRing R]

lemma mixed_term (n k : ℕ) (hk : k ≤ n)
    (hv : V n k + W n k = 2 * ((2*k).choose k : R))
    (hu : IsUnit (2:R)) (x : R) (hx : x^2 = 3*x-4) :
    2 * ((n.choose k:R)*((2*k).choose k:R)*x^k*((1-x)^2)^(n-k)) =
    ((1-x)^2)^n * (((n.choose k:R)^2*(x^2)^k) +
      ((n.choose k:R)*(n+k).choose k*(-x^2)^k)) := by
  have hn : IsUnit (-4:R) := by
    rw [show (-4:R) = -(2^2) by ring]
    exact (hu.pow 2).neg
  have hxx : -4*x = x^2*(1-x)^2 := by linear_combination -(x^2+x)*hx
  apply (hn.pow k).mul_left_cancel
  unfold V W at hv
  rw [show (4:R)^k = (-4)^k * (-1)^k by rw [← mul_pow]; ring] at hv
  calc
    _ = (n.choose k:R)*(2*((2*k).choose k:R))*((-4)*x)^k*((1-x)^2)^(n-k) := by ring
    _ = _ := by
      rw [hxx, ← hv, mul_pow]
      have h : ((1-x)^2)^k*((1-x)^2)^(n-k) = ((1-x)^2)^n := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      conv_rhs => rw [← h]
      ring

lemma mixed_deriv (n : ℕ) (hv : ∀ k ≤ n, V n k + W n k = 2 * ((2*k).choose k : R))
    (hu : IsUnit (2:R)) (x : R) (hx : x^2 = 3*x-4) :
    4*(1-x)*thetaH n (x^2) =
      (1-x)^(2*n) * ((1+x)*(thetaH n (x^2)+thetaD n (-x^2)) -
        2*(n:R)*x*(H n (x^2)+D n (-x^2))) := by
  rw [show (4:R)*(1-x)*thetaH n (x^2) = 2*(2*(1-x)*thetaH n (x^2)) by ring,
    diff_landen, pow_mul, H, D]
  conv_rhs =>
    rw [thetaH, thetaD, ← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum,
      ← sum_sub_distrib, mul_sum]
  rw [mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range_succ_iff.mp hk
  linear_combination ((1+x)*k-2*(n:R)*x)*mixed_term n k hk' (hv k hk') hu x hx

end Lift4

namespace Lift4

abbrev QA (q : ℕ) := QuadraticAlgebra (ZMod q) (-4) 3

def c (q : ℕ) := algebraMap (ZMod q) (QA q)

def reduction {q r : ℕ} (hr : r ∣ q) : QA q →+* QA r where
  toFun z := ⟨ZMod.castHom hr (ZMod r) z.re, ZMod.castHom hr (ZMod r) z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by
    ext <;> simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, map_one, map_zero]
  map_add' a b := by
    ext <;> simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
  map_mul' a b := by
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_mul, map_add,
      map_neg, map_ofNat]

lemma reduction_surj {q r : ℕ} (hr : r ∣ q) [NeZero r] :
    Function.Surjective (reduction hr) := by
  intro a
  refine ⟨⟨a.re.val, a.im.val⟩, ?_⟩
  apply QuadraticAlgebra.ext
  · change ZMod.castHom hr (ZMod r) (a.re.val : ZMod q) = a.re
    rw [map_natCast, ZMod.natCast_zmod_val]
  · change ZMod.castHom hr (ZMod r) (a.im.val : ZMod q) = a.im
    rw [map_natCast, ZMod.natCast_zmod_val]

lemma reduction_kernel {q r : ℕ} (hr : r ∣ q) [NeZero q] (z : QA q) :
    reduction hr z = 0 ↔ (r:QA q) ∣ z := by
  constructor
  · intro h
    have aux (x : ZMod q) (hx : ZMod.castHom hr (ZMod r) x = 0) :
        (r:ZMod q) ∣ x := by
      rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff] at hx
      obtain ⟨k,hk⟩ := hx
      exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]⟩
    obtain ⟨a,ha⟩ := aux z.re (congrArg QuadraticAlgebra.re h)
    obtain ⟨b,hb⟩ := aux z.im (congrArg QuadraticAlgebra.im h)
    exact ⟨⟨a,b⟩, by ext <;> simp [ha,hb]⟩
  · rintro ⟨y,rfl⟩
    rw [map_mul, map_natCast]
    have : (r:QA r) = 0 := by ext <;> simp
    rw [this, zero_mul]

lemma qa_zero (q : ℕ) : (q:QA q) = 0 := by ext <;> simp
lemma qa_zero2 (p : ℕ) : (p:QA (p^2))^2 = 0 := by rw [← Nat.cast_pow, qa_zero]

def red (p : ℕ) : QA (p^2) →+* QA p := reduction (dvd_pow_self _ (by decide))

lemma ker_red (p : ℕ) (hp : p.Prime) (x : QA (p^2)) :
    red p x = 0 ↔ (p:QA (p^2)) ∣ x := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact reduction_kernel _ _

lemma red_surj (p : ℕ) (hp : p.Prime) : Function.Surjective (red p) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  exact reduction_surj _

lemma red_eq_mul (p : ℕ) (hp : p.Prime) {x y : QA (p^2)}
    (h : red p x = red p y) : (p:QA (p^2))*x = p*y := by
  obtain ⟨u,hu⟩ := (ker_red p hp (x-y)).mp (by rw [map_sub, h, sub_self])
  linear_combination p*hu + u*qa_zero2 p

noncomputable def transfer (p : ℕ) (hp : p.Prime) : QA p →+ QA (p^2) where
  toFun a := p * (red_surj p hp a).choose
  map_zero' := by
    rw [← mul_zero (p:QA (p^2))]
    apply red_eq_mul p hp
    rw [(red_surj p hp _).choose_spec, map_zero]
  map_add' a b := by
    rw [← mul_add]
    apply red_eq_mul p hp
    rw [map_add, (red_surj p hp _).choose_spec, (red_surj p hp _).choose_spec,
      (red_surj p hp _).choose_spec]

lemma transfer_red (p : ℕ) (hp : p.Prime) (x : QA (p^2)) :
    transfer p hp (red p x) = p*x := red_eq_mul p hp (red_surj p hp _).choose_spec

lemma transfer_mul (p : ℕ) (hp : p.Prime) (x : QA (p^2)) (a : QA p) :
    x * transfer p hp a = transfer p hp (red p x * a) := by
  obtain ⟨u,rfl⟩ := red_surj p hp a
  rw [← map_mul, transfer_red, transfer_red]
  ring

lemma red_transfer (p : ℕ) (hp : p.Prime) (a : QA p) :
    red p (transfer p hp a) = 0 := by
  obtain ⟨u,rfl⟩ := red_surj p hp a
  rw [transfer_red, map_mul, map_natCast, qa_zero, zero_mul]

lemma red_prod_vanish (p : ℕ) (hp : p.Prime) {x y : QA (p^2)}
    (hx : red p x = 0) (hy : red p y = 0) : x*y = 0 := by
  obtain ⟨a,rfl⟩ := (ker_red p hp _).mp hx
  obtain ⟨b,rfl⟩ := (ker_red p hp _).mp hy
  rw [mul_mul_mul_comm, ← sq, qa_zero2, zero_mul]

end Lift4

namespace Lift4

open CentralSquare

def b (R : Type) [CommRing R] (n k : ℕ) : R := (n.choose k:R)^2
def d (R : Type) [CommRing R] (n k : ℕ) : R := dc R n k * (-1)^k

lemma dstep {R : Type} [CommRing R] (n k : ℕ) (h : (2*(n:R)+1)^2=0) :
    4*((k:R)+1)^2 * d R n (k+1) = (2*(k:R)+1)^2 * d R n k := by
  rw [d, d, pow_succ (-1:R)]
  linear_combination -4*(-1:R)^k * dc_step (R:=R) n k - dc R n k*(-1:R)^k * h

lemma small_d (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (i : ℕ) (hi : i ≤ m) :
    d (QA p) m i = b (QA p) m i := by
  have h2 := two_unit hp hm (R:=QA p) (by rw [qa_zero]; ring)
  have h4 : IsUnit (4:QA p) := by rw [show (4:QA p) = 2^2 by ring]; exact h2.pow _
  obtain ⟨q,hq⟩ := (vw_props hp hm (R:=QA p) (by rw [qa_zero]; ring) i hi).2.2
  rw [qa_zero, zero_mul, sub_eq_zero, V, W] at hq
  apply (h4.pow i).mul_left_cancel
  rw [show (4:QA p)^i = (-4)^i * (-1)^i by rw [← mul_pow]; ring] at hq ⊢
  unfold d dc b
  linear_combination -((-1:QA p)^i * (m.choose i:QA p))*hq

lemma d_phase {R : Type} [CommRing R] (p m n : ℕ) (hm : p=2*m+1) (hn : n=p*m+m)
    (hz : (p:R)^2=0) : (2*(n:R)+1)^2=0 ∧ (2*(m:R)+1)^2=0 := by
  have hmn : 2*n+1=p^2 := by rw [hn,hm]; ring
  have ha := congrArg (Nat.cast : ℕ → R) hmn
  have hb := congrArg (Nat.cast : ℕ → R) hm
  push_cast at ha hb
  rw [ha, ← hb, hz]
  simp

lemma f_increment (p m i : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hi : i < m) :
    ((i:ZMod p)+1)*(2*i+1)*(fcoef p (i+1)-fcoef p i) = 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h₁ : ((i:ZMod p)+1) ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using show ((i+1:ℕ):ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h₂ : (2*(i:ZMod p)+1) ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
      show ((2*i+1:ℕ):ZMod p) ≠ 0 by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  simp only [fcoef, oddRecip, harm, sum_range_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
    Nat.cast_ofNat]
  linear_combination (4*((i:ZMod p)+1))*mul_inv_cancel₀ h₂ -
    (2*(2*(i:ZMod p)+1))*mul_inv_cancel₀ h₁

lemma coefficient_step {R : Type} [CommRing R] (s u a q A B : R) (hs : IsUnit s)
    (hu : u^2 = 0) (hf : u*s*(2*s-1)*(q-a) = 2*u)
    (h : 4*s^2 * B = (2*s-1)^2*A) :
    4*(s+u)^2 * (B*(1+u*q)) = (2*s-1+2*u)^2*(A*(1+u*a)) := by
  apply hs.mul_left_cancel
  linear_combination (s+u*(2+s*q))*h + (2*s-1)*A*hf +
    (4*s*(B*(1+2*s*q+u*q)-A*(1+(2*s-1)*a+u*a)))*hu

end Lift4

namespace Lift4

open CentralSquare

lemma val_red (p : ℕ) (hp : p.Prime) (x : ZMod p) :
    red p ((x.val : ℕ):QA (p^2)) = c p x := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [map_natCast, ← map_natCast (c p), ZMod.natCast_zmod_val]

lemma f_delta (p m t i : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hi : i < m) :
    let s := (i:QA (p^2))+1
    let u := (p:QA (p^2))*t
    u*s*(2*s-1)*(((fcoef p (i+1)).val:QA (p^2)) - (fcoef p i).val) = 2*u := by
  dsimp only
  rw [mul_assoc (p:QA (p^2)), mul_assoc (p:QA (p^2)), mul_assoc (p:QA (p^2)),
    mul_left_comm (2:QA (p^2))]
  apply red_eq_mul p hp
  rw [map_mul, map_mul, map_mul, map_add, map_natCast, map_natCast, map_one, map_sub, map_mul,
    map_ofNat, map_add, map_natCast, map_one, map_sub, val_red p hp, val_red p hp,
    map_mul, map_ofNat, map_natCast]
  have he := congrArg (c p) (f_increment p m i hp hm hi)
  simp only [map_mul, map_add, map_ofNat, map_one, map_sub, map_natCast] at he
  linear_combination (t:QA p)*he

lemma shifted_d (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (t i : ℕ) (hi : i ≤ m) :
    d (QA (p^2)) n (p*t+i) =
    d (QA (p^2)) n (p*t) * d (QA (p^2)) m i *
      (1+(p:QA (p^2))*(t:QA (p^2))*((fcoef p i).val:QA (p^2))) := by
  induction i with
  | zero => simp [d, dc, fcoef, oddRecip, harm]
  | succ i ih =>
    have hz := qa_zero2 p
    obtain ⟨hn',hm'⟩ := d_phase p m n hm hn hz
    have hs : IsUnit ((i:QA (p^2))+1) := by
      simpa using small_unit hp hz (i:=i+1) (by omega) (by omega)
    have ht : IsUnit ((p:QA (p^2))*t+i+1) := by
      have hh : ¬ p ∣ p*t+i+1 := by
        rw [Nat.add_assoc, ← Nat.dvd_add_iff_right (Nat.dvd_mul_right p t)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      have h := ((hp.coprime_iff_not_dvd.mpr hh).symm.pow_right 2).cast (R:=QA (p^2))
      rw [Nat.cast_pow, hz, isCoprime_zero_right] at h
      push_cast at h
      exact h
    have h₂ := two_unit hp hm hz
    have h₄ : IsUnit (4:QA (p^2)) := by rw [show (4:QA (p^2)) = 2^2 by ring]; exact h₂.pow _
    apply (h₄.mul (ht.pow 2)).mul_left_cancel
    rw [← Nat.add_assoc, ← Nat.cast_mul, ← Nat.cast_add, dstep _ _ hn', ih (by omega)]
    push_cast
    symm
    have hb : 4*((i:QA (p^2))+1)^2 * (d (QA (p^2)) n (p*t) * d (QA (p^2)) m (i+1)) =
        (2*((i:QA (p^2))+1)-1)^2 * (d (QA (p^2)) n (p*t) * d (QA (p^2)) m i) := by
      linear_combination d (QA (p^2)) n (p*t) * dstep m i hm'
    have hu : ((p:QA (p^2))*t)^2=0 := by rw [mul_pow, hz, zero_mul]
    convert coefficient_step _ _ _ _ _ _ hs hu (f_delta p m t i hp hm (by omega)) hb using 1 <;> ring

end Lift4

namespace Lift4

open CentralSquare

lemma grid {A : Type} [AddCommMonoid A] (p m n : ℕ) (hm : p=2*m+1) (hn : n=p*m+m)
    (f : ℕ → A) (hu : ∀ t i, i < p → m < i → f (p*t+i) = 0) :
    (∑ k ∈ range (n+1), f k) =
    ∑ t ∈ range (m+1), ∑ i ∈ range (m+1), f (p*t+i) := by
  have hf (a : ℕ) : (∑ k ∈ range (p*a), f k) =
      ∑ t ∈ range a, ∑ i ∈ range (m+1), f (p*t+i) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
      congr 1
      symm
      apply sum_subset (range_mono (by omega))
      intro i hi hh
      simp only [mem_range] at hi hh
      exact hu a i hi (by omega)
  rw [hn, Nat.add_assoc, sum_range_add, hf]
  conv_rhs => rw [sum_range_succ]

lemma above (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (t i : ℕ) (hi : i < p) (hu : m < i) :
    b (QA (p^2)) n (p*t+i) = 0 ∧ d (QA (p^2)) n (p*t+i) = 0 := by
  have h₁ : red p (n.choose (p*t+i)) = 0 := by
    rw [map_natCast, hn, lift_lucas hp (qa_zero p) _ _ _ _ (by omega) hi,
      Nat.choose_eq_zero_of_lt hu, Nat.cast_zero, zero_mul]
  have h₂ : red p ((n+(p*t+i)).choose (p*t+i)) = 0 := by
    have ha : n+(p*t+i)=p*(m+t+1)+(m+i-p) := by rw [hn, Nat.mul_add, Nat.mul_add]; omega
    rw [map_natCast, ha, lift_lucas hp (qa_zero p) _ _ _ _ (by omega) hi,
      Nat.choose_eq_zero_of_lt (show m+i-p < i by omega), Nat.cast_zero, zero_mul]
  rw [b, pow_two (n.choose (p*t+i):QA (p^2)), d, dc, red_prod_vanish p hp h₁ h₁, red_prod_vanish p hp h₁ h₂, zero_mul]
  exact ⟨rfl,rfl⟩

lemma b_lucas (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (t i : ℕ) (hi : i ≤ m) :
    red p (b (QA (p^2)) n (p*t+i)) = b (QA p) m i * b (QA p) m t := by
  rw [b, b, b, map_pow, map_natCast, hn, lift_lucas hp (qa_zero p) _ _ _ _ (by omega)
    (by omega), mul_pow]

lemma diff_coef (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (t i : ℕ)
    (hv : (V n (p*t+i) : QA (p^2)) - W n (p*t+i) =
      -2 * (p:QA (p^2)) * ((oddRecip p t).val:QA (p^2)) * V n (p*t+i)) :
    b (QA (p^2)) n (p*t+i) - d (QA (p^2)) n (p*t+i) =
    -2 * (p:QA (p^2)) * ((oddRecip p t).val:QA (p^2)) * b (QA (p^2)) n (p*t+i) := by
  have hu : IsUnit (-4:QA (p^2)) := by
    rw [show (-4:QA (p^2)) = -(2^2) by ring]
    exact ((two_unit hp hm (qa_zero2 p)).pow _).neg
  apply (hu.pow (p*t+i)).mul_left_cancel
  rw [V,W, show (4:QA (p^2))^(p*t+i) = (-4)^(p*t+i)*(-1)^(p*t+i) by
    rw [← mul_pow]; ring] at hv
  unfold b d dc
  linear_combination (n.choose (p*t+i):QA (p^2))*hv

def diffAssumption (p m n : ℕ) : Prop := ∀ t i, t ≤ m → i ≤ m →
    (V n (p*t+i) : QA (p^2)) - W n (p*t+i) =
      -2 * (p:QA (p^2)) * ((oddRecip p t).val:QA (p^2)) * V n (p*t+i)

lemma diff_transfer (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hv : diffAssumption p m n) (t i : ℕ) (ht : t ≤ m) (hi : i ≤ m) :
    b (QA (p^2)) n (p*t+i) - d (QA (p^2)) n (p*t+i) =
      transfer p hp (-2 * c p (oddRecip p t) * (b (QA p) m i * b (QA p) m t)) := by
  rw [diff_coef p m n hp hm t i (hv t i ht hi), ← b_lucas p m n hp hm hn t i hi,
    ← val_red p hp, ← map_ofNat (red p) 2, ← map_neg, ← map_mul, ← map_mul, transfer_red]
  ring

lemma d_lucas (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hv : diffAssumption p m n) (t i : ℕ) (ht : t ≤ m) (hi : i ≤ m) :
    red p (d (QA (p^2)) n (p*t+i)) = b (QA p) m i * b (QA p) m t := by
  have h := congrArg (red p) (diff_transfer p m n hp hm hn hv t i ht hi)
  rw [red_transfer, map_sub, sub_eq_zero, b_lucas p m n hp hm hn t i hi] at h
  exact h.symm

end Lift4

namespace Lift4
open CentralSquare

lemma product_sum {R : Type} [CommRing R] (m : ℕ) (f g : ℕ → R) :
    (∑ i ∈ range (m+1), f i) * (∑ t ∈ range (m+1), g t) =
    ∑ t ∈ range (m+1), ∑ i ∈ range (m+1), f i * g t := by
  rw [mul_sum]
  exact sum_congr rfl fun t _ => sum_mul _ _ _

lemma D_poly {R : Type} [CommRing R] (n : ℕ) (z : R) :
    D n (-z) = ∑ k ∈ range (n+1), d R n k * z^k := by
  rw [D]
  apply sum_congr rfl
  intro i _
  rw [d, dc, neg_pow]
  simp only [mul_assoc]

lemma thetaD_poly {R : Type} [CommRing R] (n : ℕ) (z : R) :
    thetaD n (-z) = ∑ k ∈ range (n+1), (k:R) * (d R n k * z^k) := by
  rw [thetaD]
  apply sum_congr rfl
  intro i _
  rw [d, dc, neg_pow]
  simp only [mul_assoc]

lemma P_theta {R : Type} [CommRing R] (m : ℕ) (z : R) :
    z * Pder m z = ∑ i ∈ range (m+1), (i:R) * (b R m i * z^i) := by
  rw [Pder, mul_sum]
  apply sum_congr rfl
  intro i _
  cases i with
  | zero => simp
  | succ i => rw [b, Nat.add_sub_cancel, pow_succ]; ring

lemma red_dm (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (z : QA (p^2)) :
    red p (D m (-z)) = P m (red p z) := by
  rw [D_poly, map_sum, P]
  apply sum_congr rfl
  intro i hi
  rw [map_mul, map_pow, show red p (d (QA (p^2)) m i) = d (QA p) m i by
    simp only [d, dc, map_mul, map_natCast, map_pow, map_neg, map_one],
    small_d p m hp hm i (mem_range_succ_iff.mp hi)]
  rfl

def leading (p n m : ℕ) (z : QA (p^2)) :=
  ∑ t ∈ range (m+1), d (QA (p^2)) n (p*t) * (z^p)^t

lemma red_leading_coef (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hv : diffAssumption p m n) (t : ℕ) (ht : t ≤ m) :
    red p (d (QA (p^2)) n (p*t)) = b (QA p) m t := by
  simpa [b] using d_lucas p m n hp hm hn hv t 0 ht (by omega)

lemma red_leading (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hv : diffAssumption p m n) (z : QA (p^2)) :
    red p (leading p n m z) = P m ((red p z)^p) := by
  rw [leading, map_sum, P]
  apply sum_congr rfl
  intro t ht
  rw [map_mul, map_pow, map_pow, red_leading_coef p m n hp hm hn hv t (mem_range_succ_iff.mp ht)]
  rfl

lemma d_value (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hv : diffAssumption p m n) (z : QA (p^2)) :
    D n (-z) = D m (-z) * leading p n m z +
    transfer p hp (F p m (c p) (red p z) * ((red p z)^p * Pder m ((red p z)^p))) := by
  rw [D_poly, grid p m n hm hn _ (by
    intro t i hi hu
    rw [(above p m n hp hm hn t i hi hu).2, zero_mul]), D_poly, leading, product_sum, F,
    P_theta, product_sum, map_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  rw [map_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range_succ_iff.mp hi
  have ht' := mem_range_succ_iff.mp ht
  rw [shifted_d p m n hp hm hn t i hi', pow_add, pow_mul]
  let w := d (QA (p^2)) n (p*t) * d (QA (p^2)) m i * ((t:QA (p^2)) *
    ((fcoef p i).val:QA (p^2))) * ((z^p)^t*z^i)
  have hw : red p w = ((m.choose i:QA p)^2 * c p (fcoef p i) * (red p z)^i) *
      ((t:QA p) * (b (QA p) m t * ((red p z)^p)^t)) := by
    unfold w
    rw [map_mul, map_mul, map_mul, red_leading_coef p m n hp hm hn hv t ht',
      show red p (d (QA (p^2)) m i) = d (QA p) m i by
        simp only [d, dc, map_mul, map_natCast, map_pow, map_neg, map_one],
      small_d p m hp hm i hi', map_mul, map_natCast, val_red p hp, map_mul, map_pow, map_pow,
      map_pow]
    unfold b
    ring
  rw [← hw, transfer_red]
  unfold w
  ring

end Lift4

namespace Lift4
open CentralSquare

lemma diff_sum (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hv : diffAssumption p m n) (z : QA (p^2))
    (v : ℕ → QA (p^2)) (w : ℕ → QA p) (hw : ∀ t i, red p (v (p*t+i)) = w i) :
    (∑ k ∈ range (n+1), v k * (b (QA (p^2)) n k * z^k)) -
    (∑ k ∈ range (n+1), v k * (d (QA (p^2)) n k * z^k)) =
    transfer p hp ((-2 * ∑ i ∈ range (m+1), w i * (b (QA p) m i * (red p z)^i)) *
      J p m (c p) ((red p z)^p)) := by
  rw [← sum_sub_distrib, grid p m n hm hn _ (by
    intro t i hi hu
    obtain ⟨hb,hd⟩ := above p m n hp hm hn t i hi hu
    rw [hb,hd,sub_self]), mul_sum, J, product_sum, map_sum]
  apply sum_congr rfl
  intro t ht
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sub, ← sub_mul, diff_transfer p m n hp hm hn hv t i (mem_range_succ_iff.mp ht)
    (mem_range_succ_iff.mp hi), mul_comm (transfer p hp _), transfer_mul, transfer_mul, hw,
    pow_add, pow_mul, map_mul (red p), map_pow (red p), map_pow (red p), map_pow (red p)]
  congr 1
  unfold b
  ring

lemma diff_root (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hv : diffAssumption p m n) (z : QA (p^2)) (hz : P m (red p z) = 0) :
    H n z = D n (-z) := by
  have h := diff_sum p m n hp hm hn hv z (fun _ => 1) (fun _ => 1) (fun _ _ => map_one _)
  simp only [one_mul] at h
  change (H n z - (∑ k ∈ range (n+1), d (QA (p^2)) n k * z^k)) =
    transfer p hp ((-2 * P m (red p z)) * J p m (c p) ((red p z)^p)) at h
  rw [← D_poly, hz, mul_zero, zero_mul, map_zero, sub_eq_zero] at h
  exact h

lemma diff_theta (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hv : diffAssumption p m n) (z : QA (p^2)) :
    thetaH n z - thetaD n (-z) =
    transfer p hp ((-2 * (red p z * Pder m (red p z))) * J p m (c p) ((red p z)^p)) := by
  rw [thetaD_poly, P_theta]
  apply diff_sum p m n hp hm hn hv z (fun i => i) (fun i => i)
  intro t i
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, qa_zero, zero_mul, zero_add]

lemma red_thetaH (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (z : QA (p^2)) :
    red p (thetaH n z) = (red p z * Pder m (red p z)) * P m ((red p z)^p) := by
  rw [P_theta, P, product_sum]
  change red p (∑ k ∈ range (n+1), (k:QA (p^2)) * (b (QA (p^2)) n k * z^k)) = _
  rw [grid p m n hm hn _ (by
    intro t i hi hu
    rw [(above p m n hp hm hn t i hi hu).1, zero_mul, mul_zero]), map_sum]
  apply sum_congr rfl
  intro t ht
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  rw [map_mul, map_natCast, Nat.cast_add, Nat.cast_mul, qa_zero, zero_mul, zero_add, map_mul,
    b_lucas p m n hp hm hn t i (mem_range_succ_iff.mp hi), map_pow, pow_add, pow_mul]
  unfold b
  ring

end Lift4

namespace Lift4

open CentralSquare

lemma omega_square (q : ℕ) :
    (QuadraticAlgebra.omega : QA q)^2 = 3 * QuadraticAlgebra.omega - 4 := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  rw [map_neg, map_ofNat, map_ofNat]
  ring

lemma red_omega {q r : ℕ} (h : r ∣ q) :
    reduction h QuadraticAlgebra.omega = QuadraticAlgebra.omega := by
  ext
  · exact map_zero _
  · exact map_one _

lemma norm_self {R : Type} [CommRing R] (x : R) (hx : x^2=3*x-4) :
    x^2*(1-x^2) = 16 := by
  linear_combination -(x^2+3*x+4)*hx

lemma sq_power {R : Type} [CommRing R] (x : R) (hx : x^2=3*x-4) :
    (3-x)^2=1-x^2 := by linear_combination 2*hx

lemma norm_limit {R : Type} [CommRing R] (x : R) (hx : x^2=3*x-4) :
    (1-3*x)*(1-3*(3-x))=28 := by linear_combination -9*hx

lemma power_frob (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (hdisc : (-7 : ZMod p)^m = -1)
    (x : QA p) (hx : x^2 = 3*x-4) : x^p=3-x := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (QA p) p := charP_of_injective_algebraMap (R := ZMod p)
    (A := QA p) QuadraticAlgebra.algebraMap_injective p
  have h := congrArg (c p) hdisc
  simp only [map_pow, map_neg, map_ofNat, map_one] at h
  have hf : (3-2*x)^p = 3-2*x^p := by
    change frobenius (QA p) p (3-2*x) = 3-2*frobenius (QA p) p x
    rw [map_sub, map_mul, map_ofNat, map_ofNat]
  have hs : (3-2*x)^2 = -7 := by linear_combination 4*hx
  have hg : (3-2*x)^p = -(3-2*x) := by
    conv_lhs => arg 2; rw [hm]
    rw [pow_succ, pow_mul, hs, h, neg_one_mul]
  apply (two_unit hp hm (R:=QA p) (by rw [qa_zero]; ring)).mul_left_cancel
  linear_combination hf - hg

lemma prefactor (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (x : QA p) (hx : x^2 = 3*x-4) (hf : x^p=3-x) :
    (1-x)^(2*n) = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (QA p) p := charP_of_injective_algebraMap (R := ZMod p)
    (A := QA p) QuadraticAlgebra.algebraMap_injective p
  have h : (1-x)^(p*p) = 1-x := by
    rw [pow_mul, sub_pow_char, one_pow, hf, sub_pow_char, one_pow]
    have h3 : (3:QA p)^p = 3 := by
      change frobenius (QA p) p 3 = 3
      rw [map_ofNat]
    rw [sub_pow_char, h3, hf]
    ring
  have hu : IsUnit (1-x) := by
    have h₂ := two_unit hp hm (R:=QA p) (by rw [qa_zero]; ring)
    have h₄ : IsUnit (4:QA p) := by rw [show (4:QA p)=2^2 by ring]; exact h₂.pow _
    have he : (1-x)^2*(-x)=4 := by linear_combination -(x+1)*hx
    rw [← he] at h₄
    exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (isUnit_of_mul_isUnit_left h₄)
  apply hu.mul_right_cancel
  rw [← pow_succ, one_mul, show 2*n+1=p*p by rw [hn,hm]; ring]
  exact h

lemma cancel_base {R : Type} [CommRing R] (x h d v : R) (hx : x^2=3*x-4)
    (h₂ : IsUnit (2:R)) (h₇ : IsUnit (7:R))
    (ha : 4*(1-x)*h = (1+x)*(h+d)+2*x*v) (hb : 2*(1-x^2)*(h-d)=x^2*v) :
    d = 0 := by
  have h₄ : IsUnit (4:R) := by rw [show (4:R)=2^2 by ring]; exact h₂.pow _
  have h₂₈ : IsUnit (28:R) := by rw [show (28:R)=4*7 by ring]; exact h₄.mul h₇
  have h₁₆ : IsUnit (16:R) := by rw [show (16:R)=4^2 by ring]; exact h₄.pow _
  rw [← norm_limit x hx] at h₂₈
  rw [← norm_self x hx] at h₁₆
  apply ((h₄.mul (isUnit_of_mul_isUnit_left h₂₈)).mul
    (isUnit_of_mul_isUnit_right h₁₆)).mul_left_cancel
  linear_combination 2*(1-x^2)*ha - (3-5*x)*hb + x*v*hx

lemma unit_seven {R : Type} [CommRing R] (p : ℕ) (hp : p.Prime)
    (h7 : p%7=3 ∨ p%7=5 ∨ p%7=6) (hz : (p:R)^3=0) : IsUnit (7:R) := by
  have hne : p ≠ 7 := by omega
  have h : p.Coprime 7 := hp.coprime_iff_not_dvd.mpr (fun h' => hne
    ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h'))
  have he := (h.symm.pow_right 3).cast (R:=R)
  rw [Nat.cast_pow,hz,isCoprime_zero_right] at he
  simpa using he

end Lift4

namespace Lift4
open CentralSquare

lemma root_ratio (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hv : diffAssumption p m n) (z : QA (p^2)) (hz : P m (red p z) = 0)
    (hc : (red p z)^p = 1-red p z) (hc' : P m (1-red p z) = 0)
    (hd : Pder m (1-red p z) = -(-1:QA p)^m * Pder m (red p z))
    (hj : F p m (c p) (red p z) = 4 * (-1:QA p)^m * J p m (c p) (1-red p z)) :
    2*(1-z)*(thetaH n z - thetaD n (-z)) = z * D n (-z) ∧ red p (D n (-z)) = 0 := by
  have ha := red_dm p m hp hm z
  rw [hz] at ha
  have hb := red_leading p m n hp hm hn hv z
  rw [hc,hc'] at hb
  rw [d_value p m n hp hm hn hv, red_prod_vanish p hp ha hb, zero_add, red_transfer,
    diff_theta p m n hp hm hn hv, transfer_mul, transfer_mul]
  refine ⟨?_,rfl⟩
  congr 1
  rw [hc,hd,hj,map_mul, map_ofNat, map_sub, map_one]
  have hs : ((-1:QA p)^m)^2 = 1 := by
    rw [← pow_mul, mul_comm m 2, pow_mul, neg_sq, one_pow, one_pow]
  linear_combination (4*red p z*(1-red p z)*Pder m (red p z)*J p m (c p) (1-red p z))*hs

lemma root_derive (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (h7 : p%7=3 ∨ p%7=5 ∨ p%7=6)
    (hv : diffAssumption p m n) (hs : ∀ k ≤ n,
      V n k + W n k = 2 * ((2*k).choose k : QA (p^2))) (x : QA (p^2))
    (hx : x^2=3*x-4) (hf : (red p x)^p = 3-red p x) (hz : P m (red p (x^2)) = 0)
    (hc' : P m (1-red p (x^2)) = 0)
    (hd : Pder m (1-red p (x^2)) = -(-1:QA p)^m * Pder m (red p (x^2)))
    (hj : F p m (c p) (red p (x^2)) = 4 * (-1:QA p)^m * J p m (c p) (1-red p (x^2))) :
    thetaD n (-x^2) = 0 ∧ red p (D n (-x^2)) = 0 := by
  have hxr := congrArg (red p) hx
  rw [map_pow,map_sub,map_mul,map_ofNat,map_ofNat] at hxr
  have hc : (red p (x^2))^p = 1-red p (x^2) := by
    rw [map_pow, ← pow_mul, mul_comm 2 p, pow_mul, hf, sq_power _ hxr]
  have hpre : red p ((1-x)^(2*n) - 1) = 0 := by
    rw [map_sub,map_pow,map_sub,map_one,prefactor p m n hp hm hn _ hxr hf, sub_self]
  obtain ⟨hr,hr'⟩ := root_ratio p m n hp hm hn hv (x^2) hz hc hc' hd hj
  have hθ := red_thetaH p m n hp hm hn (x^2)
  rw [hc,hc',mul_zero] at hθ
  have hδ := congrArg (red p) (diff_theta p m n hp hm hn hv (x^2))
  rw [map_sub,hθ,red_transfer,zero_sub,neg_eq_zero] at hδ
  have hN : 2*(n:QA (p^2))+1=0 := by
    have h := congrArg (Nat.cast : ℕ → QA (p^2)) (show 2*n+1=p^2 by rw [hn,hm]; ring)
    push_cast at h
    exact h.trans (qa_zero2 p)
  have hu := two_unit hp hm (qa_zero2 p)
  have hu7 := unit_seven p hp h7 (R:=QA (p^2)) (by rw [pow_succ (p:QA (p^2)) 2, qa_zero2, zero_mul])
  refine ⟨cancel_base x (thetaH n (x^2)) _ (D n (-x^2)) hx hu hu7 ?_ hr, hr'⟩
  have h := mixed_deriv n hs hu x hx
  rw [diff_root p m n hp hm hn hv (x^2) hz] at h
  let y := (1+x)*(thetaH n (x^2)+thetaD n (-x^2)) -
    2*(n:QA (p^2))*x*(D n (-x^2)+D n (-x^2))
  have hy : red p y = 0 := by
    simp only [y, map_mul, map_sub, map_add, hθ, hδ, hr', add_zero, mul_zero, sub_zero]
  have he := red_prod_vanish p hp hpre hy
  unfold y at he
  linear_combination h + he - (2*x*D n (-x^2))*hN

end Lift4

namespace Lift4
open CentralSquare

lemma map_thetaD {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (z : R) :
    f (thetaD n z) = thetaD n (f z) := by
  simp only [thetaD, map_sum, map_mul, map_natCast, map_pow]

lemma map_D {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) (z : R) :
    f (D n z) = D n (f z) := by
  simp only [D, map_sum, map_mul, map_natCast, map_pow]

lemma final_clausen (p n : ℕ) (hp : p.Prime) (h3 : 3<p)
    (h7 : p%7=3 ∨ p%7=5 ∨ p%7=6)
    (cl : ∀ (n : ℕ) (z : TrivSqZeroExt (QA (p^3)) (QA (p^3))), D n z ^ 2 = E n (z*(1+z)))
    (hd : thetaD n (-(QuadraticAlgebra.omega:QA (p^2))^2) = 0)
    (hd0 : D n (-(QuadraticAlgebra.omega:QA p)^2) = 0) :
    thetaE n (-16 : ZMod (p^3)) = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let x : QA (p^3) := QuadraticAlgebra.omega
  have hx : x^2=3*x-4 := omega_square _
  have hr₁ : p ∣ p^3 := dvd_pow_self _ (by decide)
  have hr₂ : p^2 ∣ p^3 := pow_dvd_pow _ (by decide)
  have h₁ : (p:QA (p^3)) ∣ D n (-x^2) := by
    rw [← reduction_kernel hr₁, map_D, map_neg, map_pow, show reduction hr₁ x =
      QuadraticAlgebra.omega from red_omega hr₁]
    exact hd0
  have h₂ : (p:QA (p^3))^2 ∣ thetaD n (-x^2) := by
    rw [← Nat.cast_pow, ← reduction_kernel hr₂, map_thetaD, map_neg, map_pow,
      show reduction hr₂ x = QuadraticAlgebra.omega from red_omega hr₂]
    exact hd
  have hz : (p:QA (p^3))^3=0 := by rw [← Nat.cast_pow, qa_zero]
  have hh : D n (-x^2) * thetaD n (-x^2) = 0 := by
    obtain ⟨u,hu⟩ := h₁
    obtain ⟨v,hv⟩ := h₂
    rw [hu,hv,mul_mul_mul_comm, ← pow_succ',hz,zero_mul]
  have h := diff_clausen cl n (x^2)
  rw [mul_assoc _ (D n _), hh, mul_zero, norm_self x hx] at h
  have hu : IsUnit (1-2*x^2) := by
    have hu₇ := unit_seven p hp h7 hz
    have hu₃ : IsUnit (3:QA (p^3)) := by
      have he := ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0<3)
        h3)).symm.pow_right 3).cast (R:=QA (p^3))
      rw [Nat.cast_pow,hz,isCoprime_zero_right] at he
      simpa using he
    have he : (1-2*x^2)^2 = -(3^2*7) := by linear_combination -4*norm_self x hx
    apply (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
    rw [he]
    exact ((hu₃.pow 2).mul hu₇).neg
  apply (QuadraticAlgebra.algebraMap_injective (a:=(-4:ZMod (p^3))) (b:=3))
  rw [map_zero]
  have hθ : c (p^3) (thetaE n (-16:ZMod (p^3))) = thetaE n (-16:QA (p^3)) := by
    simp only [thetaE, map_sum, map_mul, map_natCast, map_pow, map_neg, map_ofNat]
  change c (p^3) _ = _
  rw [hθ]
  apply hu.mul_left_cancel
  rw [mul_zero,← h]

end Lift4

namespace Lift4
open CentralSquare

theorem lift4_thetaE (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (h3 : 3<p) (h7 : p%7=3 ∨ p%7=5 ∨ p%7=6) :
    thetaE n (-16 : ZMod (p^3)) = 0 := by
  let x : QA (p^2) := QuadraticAlgebra.omega
  have hr : red p x = QuadraticAlgebra.omega := red_omega _
  have hf : (red p x)^p = 3-red p x := by
    let _ : Fact p.Prime := ⟨hp⟩
    rw [hr]
    exact power_frob p m hp hm (ns_neg_seven p m hm h7) _ (omega_square p)
  have hz : P m (red p (x^2)) = 0 := by
    rw [← red_dm p m hp hm, map_D, map_neg, map_pow, hr]
    exact base_zero (@nonsplit) p m hp hm h7
  obtain ⟨hc,hd⟩ := pfaff_rel p m hp hm (c p) (red p (x^2))
  rw [hz,mul_zero] at hc
  have hj := f_j_rel p m hp hm (c p) (red p (x^2)) hz
  obtain ⟨h₁,h₂⟩ := root_derive p m n hp hm hn h7
    (vw_diff p m n hp hm hn (qa_zero2 p))
    (vw_sum p m n hp hm hn (qa_zero2 p)) x (omega_square _) hf hz hc hd hj
  rw [map_D, map_neg, map_pow, hr] at h₂
  exact final_clausen p n hp h3 h7 clausen h₁ h₂

end Lift4

/-! ## A finite rectangular identity for the three moments -/

namespace Rectangular

variable {R : Type*} [CommRing R]

def cube (R : Type*) [CommRing R] (k : ℕ) := ((2*k).choose k : R)^3
def G (R : Type*) [CommRing R] (n : ℕ) := ∑ i ∈ range (n+1), cube R i
def H (R : Type*) [CommRing R] (n : ℕ) := ∑ i ∈ range (n+1), (i:R) * cube R i
def K (R : Type*) [CommRing R] (n : ℕ) := ∑ i ∈ range (n+1), (i:R)^2 * cube R i

lemma cube_succ (i : ℕ) :
    ((i:R)+1)^3 * cube R (i+1) = 8*(2*i+1)^3 * cube R i := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ i)
  push_cast at h
  change _ * (Nat.centralBinom (i+1):R)^3 = _ * (Nat.centralBinom i:R)^3
  rw [← mul_pow, h]
  ring

lemma shift (m : ℕ) (f : ℕ → R) :
    (∑ i ∈ range (m+1), (8*(2*(i:R)+1)^3 * cube R i * f (i+1) -
       (i:R)^3 * cube R i * f i)) = 8*(2*(m:R)+1)^3 * cube R m * f (m+1) := by
  rw [sum_sub_distrib, sum_range_succ _ m, sum_range_succ' _ m]
  simp only [Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero, Nat.cast_add_one, cube_succ]
  ring

def delta (r : ℕ → R) (i j : ℕ) : R :=
  8*(2*(i:R)+1)^3 * cube R i * (cube R j * r (i+j+1)) -
       (i:R)^3 * cube R i * (cube R j * r (i+j))

lemma boundary (m n : ℕ) (r : ℕ → R) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (n+1), delta r i j) =
    8*(2*(m:R)+1)^3 * cube R m * ∑ j ∈ range (n+1), cube R j * r (m+j+1) := by
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro j _
  simpa only [delta, Nat.add_right_comm _ 1 j] using shift m (fun i => cube R j * r (i+j))

def form (x y : R) := x^2 - x*y + y^2

lemma difference (r : ℕ → R) (p : R) (i j : ℕ)
    (h : ∀ s : ℕ, 0 < s → s ≤ i+j+1 → (s:R) * r s = p) :
    delta r i j + delta r j i = p * (cube R i * cube R j *
    (63*(i:R)^2 + 32*i + 16 + 32*j - 63*i*j + 63*(j:R)^2)) := by
  have h1 := h (i+j+1) (by omega) le_rfl
  push_cast at h1
  have h2 : ((i:R)^3+(j:R)^3) * r (i+j) = p * form (i:R) j := by
    by_cases h0 : i+j = 0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h0
      simp [form]
    have h0' := h (i+j) (by omega) (by omega)
    push_cast at h0'
    unfold form
    linear_combination ((i:R)^2-i*j+(j:R)^2)*h0'
  unfold delta
  rw [Nat.add_comm j i]
  unfold form at h2
  linear_combination cube R i * cube R j *
    (16 * ((2*(i:R)+1)^2-(2*(i:R)+1)*(2*(j:R)+1)+(2*(j:R)+1)^2)*h1-h2)

lemma rectangle (m n : ℕ) (p : R) (r : ℕ → R)
    (h : ∀ s : ℕ, 0 < s → s ≤ m+n+1 → (s:R) * r s = p) :
    p*((63*K R m + 32*H R m + 16*G R m)*G R n +
    (32*G R m - 63*H R m)*H R n + 63*G R m*K R n) =
    8*(2*(m:R)+1)^3 * cube R m * (∑ j ∈ range (n+1), cube R j * r (m+j+1)) +
    8*(2*(n:R)+1)^3 * cube R n * (∑ i ∈ range (m+1), cube R i * r (n+i+1)) := by
  rw [← boundary, ← boundary, sum_comm (s:=range (n+1)), ← sum_add_distrib]
  simp only [G, H, K, mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [difference r p i j (by
    intro s hs hs'
    exact h s hs (by rw [mem_range] at hi hj; omega))]
  ring

lemma end_sum (p m : ℕ) (hp : p.Prime) (hm : p = 2*m+1) :
    8*(∑ i ∈ range (m+1), cube (ZMod (p^2)) i * ((i+1:ZMod (p^2)))⁻¹) =
      63*K (ZMod (p^2)) m + 32*H (ZMod (p^2)) m + 16*G (ZMod (p^2)) m := by
  have hu (i : ℕ) (hi : i ≤ m) : IsUnit (i+1 : ZMod (p^2)) := by
    have := hp.two_le
    simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)).mpr
      (Nat.not_dvd_of_pos_of_lt (show 0 < i+1 by omega) (by omega))
  have hz : ((m:ZMod (p^2))+1)^2 * cube (ZMod (p^2)) (m+1) = 0 := by
    apply (hu m le_rfl).mul_left_cancel
    rw [← mul_assoc, ← pow_succ', cube_succ, mul_zero]
    have h : (p:ZMod (p^2))=2*m+1 := by simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
    rw [← h, ZMod.natCast_pow_eq_zero_of_le p (by decide : 2 ≤ 3)]
    ring
  have he := sum_range_sub (fun i : ℕ => (i:ZMod (p^2))^2 * cube (ZMod (p^2)) i) (m+1)
  rw [Nat.cast_add_one, hz] at he
  simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at he
  rw [← add_zero (8 * _), ← he]
  simp only [K, H, G, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [Nat.cast_add_one]
  have h := hu i (by rw [mem_range] at hi; omega)
  apply h.mul_left_cancel
  have hi' := ZMod.mul_inv_of_unit _ h
  linear_combination 8*cube (ZMod (p^2)) i * hi' + cube_succ (R:=ZMod (p^2)) i

end Rectangular

namespace Rectangular

lemma sum_blocks {R : Type*} [AddCommMonoid R] (p m n : ℕ) (hm : p=2*m+1)
    (hn : n=p*m+m) (f : ℕ → R)
    (h : ∀ (t i : ℕ), t < m → m < i → i < p → f (p*t+i)=0) :
    (∑ k ∈ range (n+1), f k) =
    ∑ t ∈ range (m+1), ∑ i ∈ range (m+1), f (p*t+i) := by
  have hc (t : ℕ) (ht : t ≤ m) :
      (∑ k ∈ range (p*t), f k) = ∑ j ∈ range t, ∑ i ∈ range (m+1), f (p*j+i) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, sum_range_add, ih (by omega), sum_range_succ]
      congr 1
      symm
      refine sum_subset (range_mono (by omega)) ?_
      intro i hi hi'
      simp only [mem_range] at hi hi'
      exact h t i (by omega) (by omega) hi
  rw [hn, Nat.add_assoc, sum_range_add, hc m le_rfl]
  conv_rhs => rw [sum_range_succ]

lemma high_cube (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (t i : ℕ) (hl : m < i) (hu : i < p) :
    cube (ZMod (p^3)) (p*t+i) = 0 := by
  unfold cube
  rw [Nat.mul_comm p t, BalaCubic.cube_block p t i hp hu,
      BalaCubic.upper_block p t i m hp hm hu hl, mul_zero]

lemma high_cube₂ (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (t i : ℕ) (hl : m < i) (hu : i < p) :
    cube (ZMod (p^2)) (p*t+i) = 0 := by
  unfold cube
  rw [Nat.mul_comm p t, CentralSquare.cube_block p t i hp hu,
      CentralSquare.upper_block p t i m hp hm hu hl, mul_zero]

end Rectangular

/-! ## The first moment modulo p³ -/

namespace Rectangular

lemma digits (p m t i : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hi : i ≤ m) :
    cube (ZMod p) (p*t+i) = cube (ZMod p) i * cube (ZMod p) t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=2*(p*t+i)) (k:=p*t+i)
  rw [show 2*(p*t+i)=2*i+p*(2*t) by ring, Nat.add_comm (p*t) i,
      Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : 2*i < p),
      Nat.mod_eq_of_lt (by omega : i < p), Nat.add_mul_div_left _ _ hp.pos, Nat.add_mul_div_left _ _ hp.pos,
      Nat.div_eq_of_lt (by omega : 2*i < p), Nat.div_eq_of_lt (by omega : i < p),
      zero_add, zero_add] at h
  rw [cube,cube,cube, Nat.add_comm (p*t) i, show 2*(i+p*t)=2*i+p*(2*t) by ring,
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr h, Nat.cast_mul, mul_pow]

lemma high_p (p m t : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hh : H (ZMod p) m = 0) :
    (p:ZMod (p^3)) ∣ ∑ i ∈ range (m+1), ((p*t+i:ℕ):ZMod (p^3))*cube (ZMod (p^3)) (p*t+i) := by
  rw [BalaCubic.kernel1 p hp]
  simp only [map_sum, map_mul, cube, map_natCast, map_pow]
  change (∑ i ∈ range (m+1), ((p*t+i:ℕ):ZMod p)*cube (ZMod p) (p*t+i)) = 0
  rw [← zero_mul (cube (ZMod p) t), ← hh, H, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [digits p m t i hp hm (by rw [mem_range] at hi; omega),
    Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, mul_assoc]

open Lift4

lemma third_power_H (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (hh : H (ZMod p) m = 0) (htheta : thetaE n (-16 : ZMod (p^3))=0) :
    H (ZMod (p^3)) n = 0 := by
  have hhi (t i : ℕ) (ht : t < m) (hi : m < i) (hu : i < p) :
      let k := p*t+i
      (k:ZMod (p^3)) * ((n.choose k:ZMod (p^3))*(n+k).choose k*(2*k).choose k*(-16)^k) = 0 := by
    intro k
    have hk : k ≤ n := by unfold k; nlinarith
    have h := vw_pair p n hp (by nlinarith) (by rw [← Nat.cast_pow,ZMod.natCast_self] :
      (p:ZMod (p^3))^3=0) k hk
    unfold CentralSquare.V CentralSquare.W at h
    rw [mul_mul_mul_comm, ← mul_pow, show (-4:ZMod (p^3))*4 = -16 by norm_num] at h
    have he : ((2*k).choose k:ZMod (p^3))^3=0 := high_cube p m hp hm t i hi hu
    rw [← mul_zero (k:ZMod (p^3))]
    congr 1
    linear_combination ((2*k).choose k:ZMod (p^3))*h +
      (1 - (p:ZMod (p^3))^2 * ∑ j ∈ range k, (coeff p (2*j+1):ZMod (p^3))^2)*he
  rw [H, ← htheta, thetaE, sum_blocks p m n hm hn _ (by
      intro t i _ h1 h2
      rw [high_cube p m hp hm t i h1 h2, mul_zero]), sum_blocks p m n hm hn _ hhi]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  let v := ∑ i ∈ range (m+1), ((p*t+i:ℕ):ZMod (p^3))*cube (ZMod (p^3)) (p*t+i)
  trans v * correction p t
  · have hv : (p:ZMod (p^3)) ∣ v := high_p p m t hp hm hh
    obtain ⟨b,hb⟩ := hv
    change v = _
    rw [hb, correction]
    have hz : (p:ZMod (p^3))^3=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
    linear_combination b*(∑ j ∈ range t, ((((2*j+1:ℕ):ZMod p)⁻¹).val:ZMod (p^3))^2)*hz
  · unfold v
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    have h := low_weight p m n hp hm hn t i (by omega) (by rw [mem_range] at hi; omega)
    dsimp only at h
    rw [h, cube, mul_assoc]

end Rectangular

/-! ## Reflection of the shifted central binomial product -/

namespace Rectangular
open CentralSquare

variable {R : Type*} [CommRing R]
def inc (x : R) (n : ℕ) := ∏ i ∈ range n, (x+i+1)

lemma inc_succ (x : R) (n : ℕ) : inc x (n+1) = inc x n * (x+n+1) := by
  rw [inc, inc, prod_range_succ]

lemma transfer (p t i : ℕ) (hp : p.Prime) (hi : i < p) :
    let x := (t:ZMod (p^2)) * p
    normalized p t i * inc x i ^ 6 = inc (2*x) (2*i) ^ 3 := by
  intro x
  induction i with
  | zero => simp [normalized,inc]
  | succ i ih =>
    have h : normalized p t (i+1) * (x+i+1)^3 =
        normalized p t i * (8 * (2*(x+i)+1)^3) := by
      rw [normalized_succ, jumpFactor, mul_assoc, mul_assoc, ZMod.inv_mul_of_unit _ (jump_unit p t i hp hi)]
      unfold x
      ring
    rw [show 2*(i+1) = (2*i+1)+1 by omega, inc_succ x, inc_succ, inc_succ]
    push_cast
    calc
      _ = normalized p t (i+1) * (x+i+1)^3 * inc x i^6 * (x+i+1)^3 := by ring
      _ = (normalized p t i * inc x i^6) * (8 * (2*(x+i)+1)^3)*(x+i+1)^3 := by
        rw [h]; ring
      _ = _ := by rw [ih (by omega)]; ring

lemma paired (p m : ℕ) (hm : p=2*m+1) (x : R) :
    inc x (2*m) = ∏ i ∈ range m, (x+i+1)*(x+(p:R)-(i+1)) := by
  rw [two_mul, inc, prod_range_add,
    ← prod_range_reflect (fun i => x+((m+i:ℕ):R)+1) m, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  rw [mem_range] at hi
  have h : m+(m-1-i)+1+(i+1)=p := by omega
  rw [← h]
  push_cast
  ring

lemma mirror (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    cube (ZMod (p^2)) m * normalized p (p^2-1) m = 1 := by
  have hpm : m < p := by omega
  have hp2 : 1 ≤ p^2 := Nat.one_le_pow _ _ hp.pos
  have ht : ((p^2-1:ℕ):ZMod (p^2)) = -1 := by
    rw [Nat.cast_sub hp2, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have h0 := transfer p 0 m hp hpm
  have h1 := transfer p (p^2-1) m hp hpm
  have he := cube_block p 0 m hp hpm
  simp only [zero_mul,zero_add,mul_zero,Nat.choose_zero_right,Nat.cast_one, one_pow,one_mul] at he
  simp only [Nat.cast_zero, zero_mul,mul_zero,← he] at h0
  simp only [ht,neg_one_mul] at h1
  have heq : inc (2 * -(p:ZMod (p^2))) (2*m) = inc (0:ZMod (p^2)) (2*m) := by
    rw [paired p m hm, paired p m hm]
    apply prod_congr rfl
    intro i _
    have hz : (p:ZMod (p^2))^2 = 0 := ZMod.natCast_pow_eq_zero_of_le _ le_rfl
    linear_combination 2*hz
  have hu : IsUnit (inc (0:ZMod (p^2)) m * inc (-(p:ZMod (p^2))) m) := by
    apply IsUnit.mul
    · apply IsUnit.prod_iff.mpr
      intro j hj
      rw [mem_range] at hj
      rw [zero_add, ← Nat.cast_add_one, ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    · have hu : IsUnit (inc (((p^2-1:ℕ):ZMod (p^2))*p) m) := by
        apply IsUnit.prod_iff.mpr
        intro j hj
        exact (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (jump_unit p (p^2-1) j hp (by rw [mem_range] at hj; omega))
      rwa [ht,neg_one_mul] at hu
  have hpairs : inc (0:ZMod (p^2)) (2*m) ^2 =
      (inc (0:ZMod (p^2)) m * inc (-(p:ZMod (p^2))) m)^2 := by
    rw [paired p m hm, inc, inc, ← prod_mul_distrib, ← prod_pow, ← prod_pow]
    apply prod_congr rfl
    intro i _
    ring
  apply (hu.pow 6).mul_right_cancel
  rw [one_mul]
  change cube (ZMod (p^2)) m * _ * _ = _
  rw [cube, mul_pow, mul_mul_mul_comm, h0, h1, heq, ← pow_add, show 3+3=2*3 by decide,
    pow_mul, hpairs, ← pow_mul, mul_pow]

end Rectangular

/-! ## The second moment modulo p² -/

namespace Rectangular
open CentralSquare

lemma compress (p t : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    cube (ZMod (p^2)) (p*t) = cube (ZMod (p^2)) t := by
  have h := BalaCubic.choose_cube (n:=2*t) (k:=t) (s:=1) hp h3 (by decide)
    (by rw [pow_one]; exact dvd_mul_right _ _) (by omega)
  rw [pow_one,show p*(2*t)=2*(p*t) by ring] at h
  have h' := congrArg (ZMod.castHom (show p^2 ∣ p^3 by exact pow_dvd_pow p (by decide)) (ZMod (p^2))) h
  simp only [map_pow, map_natCast] at h'
  exact h'

lemma compress_low (p t i : ℕ) (hp : p.Prime) (h3 : 3 < p) (hi : i < p) :
    cube (ZMod (p^2)) (p*t+i) = cube (ZMod (p^2)) t * normalized p t i := by
  rw [← compress p t hp h3, Nat.mul_comm p t]
  exact cube_block p t i hp hi

lemma affine_vanish (p m : ℕ) (hg : G (ZMod (p^2)) m = 0)
    (hh : (p:ZMod (p^2)) * H (ZMod (p^2)) m = 0)
    (f : ℕ → ZMod (p^2)) (hf : BlockLinear p f) :
    (∑ t ∈ range (m+1), cube (ZMod (p^2)) t * f t) = 0 := by
  obtain ⟨a,b,hf⟩ := hf
  trans G (ZMod (p^2)) m*a + ((p:ZMod (p^2))*H (ZMod (p^2)) m)*b
  · simp only [G, H, sum_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [hf]
    ring
  · rw [hg, hh, zero_mul, zero_mul, zero_add]

lemma second_power_K (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m) (h3 : 3 < p)
    (hg : G (ZMod (p^2)) m = 0) (hh : (p:ZMod (p^2)) * H (ZMod (p^2)) m = 0) :
    K (ZMod (p^2)) n = 0 := by
  rw [K, sum_blocks p m n hm hn _ (by
      intro t i _ h1 h2
      rw [high_cube₂ p m hp hm t i h1 h2,mul_zero]), sum_comm]
  apply sum_eq_zero
  intro i hi
  have hil : i < p := by rw [mem_range] at hi; omega
  have hlin : BlockLinear p (fun t : ℕ => ((p*t+i:ℕ):ZMod (p^2))) :=
    ⟨i,1,fun t => by push_cast; ring⟩
  have h := affine_vanish p m hg hh _ ((normalized_linear p i hp hil).mul (hlin.mul hlin))
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro t _
  rw [compress_low p t i hp h3 hil]
  ring

lemma end_rule (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    ∃ b : ZMod (p^2), ∀ t : ℕ, cube (ZMod (p^2)) m * normalized p t m =
    1 + ((t:ZMod (p^2))+1)*(p:ZMod (p^2))*b := by
  obtain ⟨a,b,he⟩ := normalized_linear p m hp (by omega)
  have h := mirror p m hp hm
  have ht : ((p^2-1:ℕ):ZMod (p^2)) = -1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos), ZMod.natCast_self, Nat.cast_one, zero_sub]
  dsimp only at he
  rw [he, ht] at h
  refine ⟨cube (ZMod (p^2)) m * b, fun t => ?_⟩
  rw [he]
  linear_combination h

end Rectangular

/-! ## Evaluation of the remaining boundary -/

namespace Rectangular

def scale (p a s : ℕ) : ZMod (p^a) :=
  (if p ∣ s then 1 else (p:ZMod (p^a))) * ((Lift4.divPiece p s:ZMod (p^a)))⁻¹

lemma scale_eq (p a s : ℕ) (hp : p.Prime) (hs : 0 < s) (hl : s < p^2) :
    (s:ZMod (p^a)) * scale p a s = (p:ZMod (p^a)) := by
  have hu := Lift4.divPiece_unit hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl a)) hs hl
  have he : (s:ZMod (p^a))*(if p ∣ s then 1 else (p:ZMod (p^a))) =
      (p:ZMod (p^a))*(Lift4.divPiece p s :ZMod (p^a)) := by
    unfold Lift4.divPiece
    split_ifs with hd
    · rw [mul_one, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
    · rw [mul_comm]
  rw [scale, ← mul_assoc, he, mul_assoc, ZMod.mul_inv_of_unit _ hu, mul_one]

lemma scale_reduce (p s : ℕ) (hp : p.Prime) (hs : 0 < s) (hl : s < p^2) :
    ZMod.castHom (show p^2 ∣ p^5 by exact pow_dvd_pow p (by decide)) (ZMod (p^2)) (scale p 5 s) =
      scale p 2 s := by
  let c := ZMod.castHom (show p^2 ∣ p^5 by exact pow_dvd_pow p (by decide)) (ZMod (p^2))
  have hu := Lift4.divPiece_unit hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 5)) hs hl
  have e : c (((Lift4.divPiece p s:ZMod (p^5)))⁻¹) = (Lift4.divPiece p s:ZMod (p^2))⁻¹ := by
    symm
    apply ZMod.inv_eq_of_mul_eq_one
    have he := congrArg c (ZMod.mul_inv_of_unit _ hu)
    rw [map_mul, map_natCast, map_one] at he
    exact he
  change c (scale p 5 s) = _
  rw [scale, scale, map_mul, e, apply_ite c, map_natCast, map_one]

lemma scale_away (p m i : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hi : i < m) :
    CentralSquare.BlockLinear p (fun t => scale p 2 (m+(p*t+i)+1)) := by
  have h (t : ℕ) : ¬p ∣ m+(p*t+i)+1 := by
    rw [show m+(p*t+i)+1=p*t+(m+i+1) by ring, ← Nat.dvd_add_iff_right (dvd_mul_right _ _)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have he : (fun t => scale p 2 (m+(p*t+i)+1)) =
      (fun t => (p:ZMod (p^2))*((m+(p*t+i)+1:ℕ):ZMod (p^2))⁻¹) := by
    funext t
    rw [scale, if_neg (h t), Lift4.divPiece, if_neg (h t)]
  have hl : CentralSquare.BlockLinear p
      (fun t => ((m+(p*t+i)+1:ℕ):ZMod (p^2))) :=
    ⟨((m+i+1:ℕ):ZMod (p^2)),1,fun t => by push_cast; ring⟩
  rw [he]
  exact (CentralSquare.BlockLinear.const p p).mul (hl.inv
    ((ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)).mpr (h 0)))

lemma scale_last (p m t : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    scale p 2 (m+(p*t+m)+1) = ((t:ZMod (p^2))+1)⁻¹ := by
  rw [show m+(p*t+m)+1=p*(t+1) by nlinarith, scale, Lift4.divPiece,
    if_pos (dvd_mul_right p _), if_pos (dvd_mul_right p _), one_mul,
    Nat.mul_div_cancel_left _ hp.pos, Nat.cast_add_one]
end Rectangular

namespace Rectangular

def leftB (R : Type*) [CommRing R] (m : ℕ) := 63*K R m + 32*H R m + 16*G R m
def rightB (p a m n : ℕ) :=
  8*cube (ZMod (p^a)) m * ∑ j ∈ range (n+1), cube (ZMod (p^a)) j * scale p a (m+j+1)

lemma next_to_last (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (h3 : 3 < p)
    (hg : G (ZMod (p^2)) m = 0) (hh : (p:ZMod (p^2)) * H (ZMod (p^2)) m = 0)
    (i : ℕ) (hi : i < m) :
    (∑ t ∈ range (m+1), cube (ZMod (p^2)) (p*t+i)*scale p 2 (m+(p*t+i)+1)) = 0 := by
  have h := affine_vanish p m hg hh _ ((CentralSquare.normalized_linear p i hp (by omega)).mul
    (scale_away p m i hp hm hi))
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro t _
  rw [compress_low p t i hp h3 (by omega),mul_assoc]

lemma last_contribution (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (h3 : 3 < p)
    (hg : G (ZMod (p^2)) m = 0) :
    cube (ZMod (p^2)) m *
      (∑ t ∈ range (m+1), cube (ZMod (p^2)) (p*t+m)*scale p 2 (m+(p*t+m)+1)) =
    ∑ t ∈ range (m+1), cube (ZMod (p^2)) t * ((t:ZMod (p^2))+1)⁻¹ := by
  obtain ⟨b,hb⟩ := end_rule p m hp hm
  have hz : G (ZMod (p^2)) m * ((p:ZMod (p^2))*b) = 0 := by rw [hg,zero_mul]
  rw [← add_zero (∑ t ∈ range (m+1), cube (ZMod (p^2)) t * ((t:ZMod (p^2))+1)⁻¹), ← hz,
    G, sum_mul, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [mem_range] at ht
  have hu : IsUnit ((t:ZMod (p^2))+1) := by
    rw [← Nat.cast_add_one, ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [compress_low p t m hp h3 (by omega), scale_last p m t hp hm]
  linear_combination cube (ZMod (p^2)) t * (((t:ZMod (p^2))+1)⁻¹) * hb t +
     cube (ZMod (p^2)) t * (p:ZMod (p^2))*b * ZMod.mul_inv_of_unit _ hu

lemma small_right (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m) (h3 : 3 < p)
    (hg : G (ZMod (p^2)) m = 0) (hh : (p:ZMod (p^2)) * H (ZMod (p^2)) m = 0) :
    rightB p 2 m n = leftB (ZMod (p^2)) m := by
  rw [rightB, sum_blocks p m n hm hn _ (by
      intro t i _ h1 h2
      rw [high_cube₂ p m hp hm t i h1 h2,zero_mul]), sum_comm, sum_range_succ,
      sum_eq_zero (fun i hi => next_to_last p m hp hm h3 hg hh i (mem_range.mp hi)),
      zero_add, mul_assoc,last_contribution p m hp hm h3 hg, end_sum p m hp hm, leftB]

end Rectangular

/-! ## Cancellation and passage from p⁵ to p⁴ -/

namespace Rectangular

variable {R S : Type*} [CommRing R] [CommRing S]

lemma map_G (c : R →+* S) (n : ℕ) : c (G R n) = G S n := by
  simp only [G, cube, map_sum, map_pow, map_natCast]

lemma map_H (c : R →+* S) (n : ℕ) : c (H R n) = H S n := by
  simp only [H, cube, map_sum, map_pow, map_natCast, map_mul]

lemma map_K (c : R →+* S) (n : ℕ) : c (K R n) = K S n := by
  simp only [K, cube, map_sum, map_pow, map_natCast, map_mul]

lemma map_L (c : R →+* S) (n : ℕ) : c (leftB R n) = leftB S n := by
  simp only [leftB, map_G, map_H, map_K, map_ofNat, map_add, map_mul]

lemma kernel {n d : ℕ} [NeZero n] (hd : d ∣ n) (x : ZMod n)
    (h : ZMod.castHom hd (ZMod d) x = 0) : (d:ZMod n) ∣ x := by
  rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val x]
  obtain ⟨a,ha⟩ := h
  exact ⟨a,by rw [ha,Nat.cast_mul]⟩

lemma kill {p d e : ℕ} (hd : d*e=p^4) (x y : ZMod (p^5))
    (hx : (d:ZMod (p^5)) ∣ x) (hy : (e:ZMod (p^5)) ∣ y) :
    (p:ZMod (p^5))*x*y=0 := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  calc
    _ = (p:ZMod (p^5))*((d:ZMod (p^5))*e)*(a*b) := by ring
    _ = 0 := by rw [← Nat.cast_mul, hd, Nat.cast_pow, ← pow_succ', ZMod.natCast_pow_eq_zero_of_le p
                      (le_refl 5), zero_mul]

lemma bounds (p m n : ℕ) (hm : p=2*m+1) (hn : n=p*m+m) (h3 : 3 < p) :
    m+n+1 < p^2 := by nlinarith

lemma boundary_mod (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m) (h3 : 3 < p)
    (hg : G (ZMod (p^2)) m = 0) (hh : (p:ZMod (p^2))*H (ZMod (p^2)) m = 0) :
    (p:ZMod (p^5))^3*(rightB p 5 m n-leftB (ZMod (p^5)) m)=0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h : (↑(p^2:ℕ):ZMod (p^5)) ∣ rightB p 5 m n - leftB (ZMod (p^5)) m := by
    apply kernel (pow_dvd_pow p (by decide : 2 ≤ 5))
    rw [map_sub, map_L, sub_eq_zero, ← small_right p m n hp hm hn h3 hg hh]
    simp only [rightB, cube, map_mul, map_ofNat, map_natCast, map_pow, map_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [scale_reduce p (m+j+1) hp (by omega) (by
      have := bounds p m n hm hn h3
      rw [mem_range] at hj
      omega)]
  rw [Nat.cast_pow] at h
  obtain ⟨x,hx⟩ := h
  rw [hx, ← mul_assoc, ← pow_add, ZMod.natCast_pow_eq_zero_of_le p (by decide : 5 ≤ 3+2), zero_mul]

lemma fifth_identity (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m) (h3 : 3 < p) :
    let T := ZMod (p^5)
    (p:T)*(leftB T m * G T n + (32*G T m-63*H T m)*H T n + 63*G T m*K T n) =
      (p:T)^3 * rightB p 5 m n := by
  have hr := rectangle m n (p:ZMod (p^5)) (scale p 5)
    (fun s hs h => scale_eq p 5 s hp hs (lt_of_le_of_lt h (bounds p m n hm hn h3)))
  have h1 : 2*(m:ZMod (p^5))+1 = (p:ZMod (p^5)) := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → ZMod (p^5)) hm.symm
  have h2 : 2*(n:ZMod (p^5))+1 = (p:ZMod (p^5))^2 := by
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using
      congrArg (Nat.cast : ℕ → ZMod (p^5)) (show 2*n+1 = p^2 by nlinarith)
  rw [h1, h2, ← pow_mul, ZMod.natCast_pow_eq_zero_of_le p (by decide : 5 ≤ 2*3),
    mul_zero,zero_mul,zero_mul,add_zero] at hr
  dsimp only [leftB,rightB]
  rw [hr]
  ring

end Rectangular

namespace Rectangular

lemma lower_data (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hr : BalaCubic.regular p m)
    (hH : (p:ZMod (p^3)) ∣ BalaCubic.H p m 0) (hK : IsUnit (BalaCubic.K p m 0)) :
    G (ZMod (p^2)) m = 0 ∧ H (ZMod p) m = 0 ∧ IsUnit (K (ZMod p) m) := by
  have hg : G (ZMod (p^3)) m = BalaCubic.G p m 0 := by
    exact sum_congr rfl (fun i hi =>
      (BalaCubic.norm_zero p i hp (by rw [mem_range] at hi; omega)).symm)
  have hh : H (ZMod (p^3)) m = BalaCubic.H p m 0 := by
    unfold H BalaCubic.H
    apply sum_congr rfl
    intro i hi
    rw [BalaCubic.norm_zero p i hp (by rw [mem_range] at hi; omega),Nat.cast_zero,zero_mul,add_zero]
    rfl
  have hk : K (ZMod (p^3)) m = BalaCubic.K p m 0 := by
    unfold K BalaCubic.K
    apply sum_congr rfl
    intro i hi
    rw [BalaCubic.norm_zero p i hp (by rw [mem_range] at hi; omega),Nat.cast_zero,zero_mul,add_zero]
    rfl
  have h0 := hr.1 0
  rw [← hg, BalaCubic.kernel2 p hp, map_G] at h0
  rw [← hh, BalaCubic.kernel1 p hp, map_H] at hH
  rw [← hk] at hK
  have hu := hK.map (ZMod.castHom (show p ∣ p^3 by exact dvd_pow_self _ (by decide)) (ZMod p))
  rw [map_K] at hu
  exact ⟨h0,hH,hu⟩

lemma unit_left (p m : ℕ) (hp : p.Prime) (h3 : 3 < p) (h7 : p ≠ 7)
    (hg : G (ZMod (p^2)) m = 0) (hh : H (ZMod p) m = 0) (hk : IsUnit (K (ZMod p) m)) :
    IsUnit (leftB (ZMod (p^5)) m) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hu : (63:ZMod p) ≠ 0 := by
    have h3' : ¬p ∣ 3 := Nat.not_dvd_of_pos_of_lt (by omega) h3
    have h7' : ¬p ∣ 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).not.mpr h7
    have hd : ¬p ∣ 63 := by
      rw [show 63=3*3*7 by decide, hp.dvd_mul, hp.dvd_mul]
      exact fun h => h.elim (fun h' => h'.elim h3' h3') h7'
    simpa using (ZMod.natCast_eq_zero_iff 63 p).not.mpr hd
  have g0 := congrArg (ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self _ (by decide)) (ZMod p)) hg
  rw [map_G, map_zero] at g0
  have h : leftB (ZMod p) m ≠ 0 := by
    rw [leftB, hh,g0,mul_zero,mul_zero,add_zero,add_zero]
    exact mul_ne_zero hu hk.ne_zero
  rw [← map_L (ZMod.castHom (show p ∣ p^5 by exact dvd_pow_self _ (by decide)) (ZMod p)) m,
      ← ZMod.natCast_zmod_val (leftB (ZMod (p^5)) m),map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val (leftB (ZMod (p^5)) m)]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<5)).mpr h

lemma divide_p (p : ℕ) (hp : p.Prime) (x : ZMod (p^5)) (h : (p:ZMod (p^5))*x=0) :
    ZMod.castHom (show p^4 ∣ p^5 from pow_dvd_pow _ (by decide)) (ZMod (p^4)) x = 0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
  nth_rw 1 [show p^5=p*p^4 by ring] at h
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mul_dvd_mul_left hp.pos h

theorem full_result (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n=p*m+m)
    (h3 : 3 < p) (h7 : p ≠ 7)
    (hg : G (ZMod (p^2)) m = 0) (hh : H (ZMod p) m = 0)
    (hk : IsUnit (K (ZMod p) m)) (htheta : Lift4.thetaE n (-16 : ZMod (p^3)) = 0) :
    OeisA79727.a n ≡ p^2 [MOD p^4] := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hh' : (p:ZMod (p^2)) * H (ZMod (p^2)) m = 0 := by
    have hd := kernel (show p ∣ p^2 by exact dvd_pow_self _ (by decide)) (H (ZMod (p^2)) m)
      (by rw [map_H,hh])
    obtain ⟨x,hx⟩ := hd
    rw [hx, ← mul_assoc, ← pow_two, ZMod.natCast_pow_eq_zero_of_le p (le_refl 2), zero_mul]
  have hg5 := kernel (pow_dvd_pow p (by decide : 2 ≤ 5)) (G (ZMod (p^5)) m) (by rw [map_G,hg])
  have hh5 := kernel (show p ∣ p^5 by exact dvd_pow_self _ (by decide)) (H (ZMod (p^5)) m)
    (by rw [map_H,hh])
  have hH5 := kernel (pow_dvd_pow p (by decide : 3 ≤ 5)) (H (ZMod (p^5)) n)
    (by rw [map_H]; exact third_power_H p m n hp hm hn hh htheta)
  have hK5 := kernel (pow_dvd_pow p (by decide : 2 ≤ 5)) (K (ZMod (p^5)) n)
    (by rw [map_K]; exact second_power_K p m n hp hm hn h3 hg hh')
  have e₁ := kill (p:=p) (d:=p) (e:=p^3) (by ring) (G (ZMod (p^5)) m) _
    (dvd_trans (by rw [Nat.cast_pow]; exact dvd_pow_self _ (by decide : 2 ≠ 0)) hg5) hH5
  have e₂ := kill (by ring) _ _ hh5 hH5
  have e₃ := kill (by ring) _ _ hg5 hK5
  have e₄ := boundary_mod p m n hp hm hn h3 hg hh'
  have hmain : (p:ZMod (p^5)) * (G (ZMod (p^5)) n - (p:ZMod (p^5))^2) = 0 := by
    apply (unit_left p m hp h3 h7 hg hh hk).mul_left_cancel
    rw [mul_zero]
    have hid := fifth_identity p m n hp hm hn h3
    dsimp only at hid
    linear_combination hid - 32*e₁ + 63*e₂ - 63*e₃ + e₄
  have hd := divide_p p hp _ hmain
  rw [map_sub,map_G,map_pow,map_natCast,sub_eq_zero] at hd
  rw [← ZMod.natCast_eq_natCast_iff, OeisA79727.a, Nat.cast_sum,Nat.cast_pow]
  simpa only [G,cube,Nat.cast_pow] using hd

end Rectangular

namespace OpenProblemsAttempt

open BalaCubic Rectangular

theorem solution (p : ℕ) (hp : OeisA3625.A p) :
    OeisA79727.a ((p ^ 2 - 1) / 2) ≡ p ^ 2 [MOD p ^ 4] := by
  by_cases hs : p=3
  · subst p
    decide
  have h := hp.2
  obtain ⟨m,hm⟩ := hp.1.odd_of_ne_two (by omega)
  have h3 : 3 < p := by omega
  have h7 : p ≠ 7 := by omega
  have h0 := CentralSquare.base_zero (@CentralSquare.nonsplit) p m hp.1 hm hp.2
  obtain ⟨h₁,h₂⟩ := CentralSquare.eval_pair (@CentralSquare.clausen) p m hp.1 hm h0
  obtain ⟨b₀,b₁⟩ := CentralSquare.two_bands p m hp.1 hm h₁ h₂
  have hall := CentralSquare.all_bands p m hp.1 hm b₀ b₁
  have hr := BalaCubic.regular_proof p m hp.1 hm hall
  have hb := BalaCubic.bilateral_proof p m hp.1 hm (BalaCubic.top_boundary p m hp.1 hm fun t =>
    BalaCubic.norm_congr p m t hp.1 (by omega))
  obtain ⟨hH,hK⟩ := BalaCubic.first_two_moments p m hp.1 hm h3 h7 hb hr
  obtain ⟨hg,hh,hk⟩ := Rectangular.lower_data p m hp.1 hm hr hH hK
  have hn : (p^2-1)/2=p*m+m := by
    have hpn : p^2 = 2*(p*m+m)+1 := by nlinarith
    omega
  exact Rectangular.full_result p m _ hp.1 hm hn h3 h7 hg hh hk
    (Lift4.lift4_thetaE p m _ hp.1 hm hn h3 hp.2)

end OpenProblemsAttempt
