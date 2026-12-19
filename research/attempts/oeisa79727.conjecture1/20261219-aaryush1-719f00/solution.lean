import FormalConjectures.OEIS.«79727»

/-!
# A079727, conjecture 1 of Peter Bala

We prove a congruence modulo p³ for the sum of cubed central binomial coefficients.

1. We prove the finite Clausen identity for shifted Legendre polynomials
   by deriving the same recurrence for both sides over the integers.
2. At a root z of z²-3z+4, the Landen transformation and non-splitting
   modulo p force D_m(−z²) to vanish, m=(p−1)/2. Lucas gives the same
   for D_(p+m). Squaring in the quadratic algebra lifts both zeros
   to congruences modulo p² for E_m(−16) and E_(p+m)(−16).
3. Within each block of length p, normalized cubed central binomial
   coefficients vary affinely with the block number modulo p². Step 2 gives
   vanishing for block numbers 0 and 1. The affine dependence then
   gives vanishing for every block modulo p².
4. We lift to p³ by telescoping a double sum in two ways. Factoring
   the sums of two cubes gives a relation on the first three moments.
   Applying the relation at t, 0, 1 yields the weighted sum of blocks.
   Finally Lucas gives the actual contributions of the blocks.
5. The remaining endpoint follows from a reduced factorial congruence.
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

open Finset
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

def cube (p k : ℕ) : ZMod (p^3) := ((2*k).choose k : ZMod (p^3))^3

lemma lucas_center (p t : ℕ) (hp : p.Prime) :
    ((2*(t*p)).choose (t*p) : ZMod p) = ((2*t).choose t : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=2*t*p) (k:=t*p)
  rw [Nat.mul_mod_left, Nat.mul_mod_left, Nat.mul_div_cancel _ hp.pos, Nat.mul_div_cancel _ hp.pos,
    Nat.choose_self, one_mul] at h
  rw [← mul_assoc]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

lemma upper_zero (p m t : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (hl : m < t) (hr : t < p) : cube p (t*p)=0 := by
  have hd : p ∣ (2*t).choose t := hp.dvd_choose hr (by omega) (by omega)
  have hd' : p ∣ (2*(t*p)).choose (t*p) := by
    rw [← ZMod.natCast_eq_zero_iff, lucas_center p t hp, ZMod.natCast_eq_zero_iff]
    exact hd
  rw [cube, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact pow_dvd_pow_of_dvd hd' 3

lemma grid (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (n : ℕ) :
    (∑ k ∈ range (n*p), cube p k) = ∑ t ∈ range n, cube p (t*p) * G p m t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    trans ∑ i ∈ range p, cube p (n*p) * normalized p n i
    · exact sum_congr rfl fun i hi => cube_block p n i hp (mem_range.mp hi)
    · rw [G, mul_sum]
      symm
      refine sum_subset (range_mono (by omega)) ?_
      intro i hi h
      simp only [mem_range] at hi h
      rw [upper_block p n i m hp hm hi (by omega), mul_zero]

lemma block_reduction (p m t : ℕ) (hp : p.Prime) (ht : t < p)
    (hd : (p:ZMod (p^3))^2 ∣ G p m t) :
    cube p (t*p) * G p m t = normalized p 0 t * G p m t := by
  have he : (p:ZMod (p^3)) ∣ cube p (t*p) - normalized p 0 t := by
    rw [kernel1 p hp, map_sub, sub_eq_zero, norm_zero p t hp ht, cube,
      map_pow, map_natCast, map_pow, map_natCast, lucas_center p t hp]
  obtain ⟨c,hc⟩ := he
  obtain ⟨b,hb⟩ := hd
  apply sub_eq_zero.mp
  rw [← sub_mul, hc, hb]
  have hz : (p:ZMod (p^3))^3=0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  linear_combination (b*c)*hz

lemma all_indices (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hr : regular p m)
    (hs : (∑ t ∈ range (m+1), normalized p 0 t * G p m t) = (p:ZMod (p^3))^2) :
    (∑ k ∈ range (p^2), cube p k) = (p:ZMod (p^3))^2 := by
  rw [pow_two p, grid p m hp hm, ← hs]
  trans ∑ t ∈ range (m+1), cube p (t*p) * G p m t
  · symm
    refine sum_subset (range_mono (by omega)) ?_
    intro t ht h
    simp only [mem_range] at ht h
    rw [upper_zero p m t hp hm (by omega) ht, zero_mul]
  · exact sum_congr rfl fun t ht =>
      block_reduction p m t hp (by have := mem_range.mp ht; omega) (hr.1 t)

lemma truncate_last (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (hs : (∑ k ∈ range (p^2), cube p k) = (p:ZMod (p^3))^2) :
    OeisA79727.a (p*(p-1)) ≡ p^2 [MOD p^3] := by
  have h := hp.two_le
  have he : p^2=(p-1)*p+p := by
    conv_lhs => rw [pow_two, ← Nat.sub_add_cancel hp.pos]
    rw [Nat.add_mul]
    simp [Nat.sub_add_cancel hp.pos, Nat.sub_mul]
  have hz (i : ℕ) (hi : i < p) : cube p ((p-1)*p+i) = 0 := by
    calc
      _ = cube p ((p-1)*p) * normalized p (p-1) i := cube_block p (p-1) i hp hi
      _ = _ := by rw [upper_zero p m (p-1) hp hm (by omega) (by omega), zero_mul]
  rw [he, sum_range_add, sum_eq_zero (fun i hi => hz i (mem_range.mp hi)), add_zero] at hs
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [OeisA79727.a, Nat.mul_comm p (p-1), Nat.cast_sum, Nat.cast_pow]
  simp only [Nat.cast_pow]
  change (∑ k ∈ range ((p-1)*p+1), cube p k) = _
  rw [sum_range_succ, show cube p ((p-1)*p) = 0 by simpa using hz 0 hp.pos, add_zero, hs]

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

/-- Weight the affine defect by the initial block and cancel its second moment. -/
lemma weighted_sum (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (h3 : 3 < p) (h7 : p ≠ 7)
    (hbil : bilateral p m) (hreg : regular p m) :
    (∑ t ∈ range (m+1), normalized p 0 t * G p m t) = (p:ZMod (p^3))^2 := by
  obtain ⟨hH,hK⟩ := first_two_moments p m hp hm h3 h7 hbil hreg
  have he (t : ℕ) : K p m 0 * (normalized p 0 t * G p m t) =
      K p m 0 * (G p m 0 * normalized p 0 t +
        (G p m 1 - G p m 0) * ((t:ZMod (p^3)) * normalized p 0 t)) +
      (p:ZMod (p^3))^2 * ((t:ZMod (p^3))^2 * normalized p 0 t -
        (t:ZMod (p^3)) * normalized p 0 t) := by
    linear_combination normalized p 0 t * moment_delta p m t hp h3 h7 hbil hreg hH
  have hsum : (∑ t ∈ range (m+1), K p m 0 * (normalized p 0 t * G p m t)) =
      K p m 0 * (G p m 0 * G p m 0 + (G p m 1 - G p m 0) * H p m 0) +
      (p:ZMod (p^3))^2 * (K p m 0 - H p m 0) := by
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp [G, H, K]
  have hGG := cubic_vanish (hreg.1 0) (dvd_trans (dvd_pow_self _ (by decide)) (hreg.1 0))
  have hGH := cubic_vanish (dvd_sub (hreg.1 1) (hreg.1 0)) hH
  have hPH := cubic_vanish (dvd_refl _) hH
  apply hK.mul_left_cancel
  rw [mul_sum, hsum, hGG, hGH, mul_sub, hPH]
  ring

end BalaCubic

namespace BalaCubic

lemma main_sum (p m : ℕ) (hp : OeisA3625.A p) (hm : p=2*m+1) (h3 : 3<p) :
    (∑ k ∈ range (p^2), cube p k) = (p:ZMod (p^3))^2 := by
  have h7 : p ≠ 7 := by rintro rfl; exact (by unfold OeisA3625.A; decide : ¬ OeisA3625.A 7) hp
  have h₀ := CentralSquare.base_zero (@CentralSquare.nonsplit) p m hp.1 hm hp.2
  obtain ⟨h₁,h₂⟩ := CentralSquare.eval_pair (@CentralSquare.clausen) p m hp.1 hm h₀
  obtain ⟨b₀,b₁⟩ := CentralSquare.two_bands p m hp.1 hm h₁ h₂
  have hall := CentralSquare.all_bands p m hp.1 hm b₀ b₁
  have hr := regular_proof p m hp.1 hm hall
  have hb := bilateral_proof p m hp.1 hm (top_boundary p m hp.1 hm fun t =>
    norm_congr p m t hp.1 (by omega))
  exact all_indices p m hp.1 hm hr (weighted_sum p m hp.1 hm h3 h7 hb hr)

end BalaCubic

namespace BalaCubic

/- Reduced residues and translated factorial blocks. -/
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


lemma endpoint (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    ((2*(p^2)).choose (p^2) : ZMod (p^3))^3 = 8 := by
  have hA := choose_cube (n:=2*p) (k:=p) (s:=1) hp h3 (by decide)
    (by rw [pow_one]; exact dvd_mul_right _ _) (by omega)
  have hB := choose_cube (n:=2) (k:=1) (s:=1) hp h3 (by decide)
    (by rw [pow_one]; exact dvd_mul_right _ _) (by decide)
  rw [show 2*p^2 = p*(2*p) by ring, pow_two p]
  rw [Nat.mul_comm p 2, mul_one, Nat.choose_one_right, Nat.cast_two] at hB
  have hh (r : ℕ) (hr : r=p^1) : ((p*(2*p)).choose (p*p) : ZMod (r^3))^3 = 8 := by
    subst r
    rw [hA, hB]
    ring
  exact hh p (pow_one p).symm

end BalaCubic

namespace OpenProblemsAttempt
open BalaCubic OeisA79727

theorem solution (p : ℕ) (hp : OeisA3625.A p) :
    a (p ^ 2) ≡ 8 + p ^ 2 [MOD p ^ 3] := by
  by_cases h3 : p=3
  · subst p
    decide
  have h := hp.2
  obtain ⟨m,hm⟩ := hp.1.odd_of_ne_two (by omega)
  have hgt : 3 < p := by omega
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [OeisA79727.a, Nat.cast_sum]
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
  change (∑ k ∈ range (p^2+1), cube p k) = _
  rw [sum_range_succ, main_sum p m hp hm hgt, cube, endpoint p hp.1 hgt, add_comm]

end OpenProblemsAttempt

