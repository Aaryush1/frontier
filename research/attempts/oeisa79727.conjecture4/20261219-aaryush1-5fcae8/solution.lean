import FormalConjectures.OEIS.«79727»

/-!
# A079727, conjecture 4 of Peter Bala

We prove divisibility modulo each p² for the sum up to (N-1)/2,
where N is any odd multiple of p and p is 3, 5 or 6 mod 7.

1. We prove the finite Clausen identity for shifted Legendre polynomials
   by deriving the same recurrence for both sides over the integers.
2. At a root z of z²-3z+4, the Landen transformation and non-splitting
   modulo p force D_m(−z²) to vanish, m=(p−1)/2. Lucas gives the same
   for D_(p+m). Squaring in the quadratic algebra lifts both zeros
   to congruences modulo p² for E_m(−16) and E_(p+m)(−16).
3. Within each block of length p, normalized cubed central binomial
   coefficients vary affinely with the block number modulo p². Both
   the zeroth and first normalized sums vanish by step 2. This proves
   the claim for all blocks, including the last half-block.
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

def cubed (p k : ℕ) := ((2*k).choose k : ZMod (p^2))^3

lemma cubed_partial (p m : ℕ) (hp : p.Prime) (hm : p = 2*m+1)
    (hall : ∀ t, band p m t = 0) (q : ℕ) :
    (∑ k ∈ range (q*p+(m+1)), cubed p k) = 0 := by
  have full (t : ℕ) : (∑ i ∈ range p, cubed p (t*p+i)) = 0 := by
    calc
      _ = cubed p (t*p) * ∑ i ∈ range p, normalized p t i := by
        rw [Finset.mul_sum]
        exact sum_congr rfl fun i hi => cube_block p t i hp (mem_range.mp hi)
      _ = 0 := by rw [band_full _ _ _ hp hm, hall t, mul_zero]
  have chunk (t : ℕ) : (∑ i ∈ range (t*p), cubed p i) = 0 := by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.succ_mul, sum_range_add, ih, full, zero_add]
  rw [sum_range_add, chunk, zero_add]
  calc
    _ = cubed p (q*p) * band p m q := by
      rw [band, Finset.mul_sum]
      exact sum_congr rfl fun i hi => cube_block p q i hp (by rw [mem_range] at hi; omega)
    _ = 0 := by rw [hall q, mul_zero]

end CentralSquare

namespace CentralSquare

lemma eligible_odd {p : ℕ} (hp : OeisA3625.A p) : Odd p := by
  apply hp.1.odd_of_ne_two
  rintro rfl
  exact (by unfold OeisA3625.A; decide : ¬ OeisA3625.A 2) hp

lemma odd_product (S : Finset ℕ) (hS : ∀ p ∈ S, OeisA3625.A p) :
    Odd (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S h ih =>
    rw [prod_insert h]
    exact (eligible_odd (hS p (mem_insert_self p S))).mul
      (ih (fun q hq => hS q (mem_insert_of_mem hq)))

theorem local_multiple (p q : ℕ) (hp : OeisA3625.A p) :
    p^2 ∣ OeisA79727.a ((p*(2*q+1) - 1)/2) := by
  obtain ⟨m, hm⟩ := eligible_odd hp
  have h₀ := base_zero (@nonsplit) p m hp.1 hm hp.2
  obtain ⟨h₁,h₂⟩ := eval_pair (@clausen) p m hp.1 hm h₀
  obtain ⟨b₀,b₁⟩ := two_bands p m hp.1 hm h₁ h₂
  have hn : (p*(2*q+1)-1)/2+1 = q*p+(m+1) := by
    rw [show p*(2*q+1) = 2*(q*p)+p by ring]
    omega
  rw [← ZMod.natCast_eq_zero_iff, OeisA79727.a, hn, Nat.cast_sum]
  simp only [Nat.cast_pow]
  exact cubed_partial p m hp.1 hm (all_bands p m hp.1 hm b₀ b₁) q

end CentralSquare

namespace OpenProblemsAttempt
open CentralSquare OeisA79727

theorem solution (S : Finset ℕ) (hS : ∀ p ∈ S, OeisA3625.A p) :
    (∏ p ∈ S, p) ^ 2 ∣ a ((∏ p ∈ S, p - 1) / 2) := by
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp (Nat.Coprime.pow 2 2
      ((Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr hne))
  intro p hp
  obtain ⟨q, hq⟩ := odd_product (S.erase p) (fun r hr => hS r (mem_of_mem_erase hr))
  rw [← Finset.mul_prod_erase S (fun z => z) hp, hq]
  exact local_multiple p q (hS p hp)

end OpenProblemsAttempt
