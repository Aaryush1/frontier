import FormalConjectures.OEIS.«190969»

/-!
OEIS A190969, conjecture 1 (Zhi-Wei Sun). The finite Clausen identity is
proved first by coefficient recurrences. A coefficient extraction gives a
Landen transformation, which we apply at a quadratic element z satisfying
z² = 3z − 4. Its conjugate square is 1 − z². Combining the two transformed
values gives a scalar in the quadratic algebra, so the coefficient encoding
the original recurrence vanishes. All odd primes are treated uniformly.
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

namespace CentralSquare

variable {R : Type*} [CommRing R]

lemma landen_sq (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hzp : (p:R)^2=0)
    (z : R) (hz : z^2 = 3*z-4) :
    H m (z^2)^2 = ((1-z)^(p-1))^4 * D m (-z^2)^2 := by
  have h2 := two_unit hp hm hzp
  have h4 : IsUnit (-4:R) := by rw [show (-4:R) = -(2^2) by ring]; exact (h2.pow _).neg
  have hd : (p:R) ∣ H m (z^2) - D m (-z^2) := by
    rw [H,D,← sum_sub_distrib]
    apply dvd_sum
    intro k hk
    obtain ⟨q,hq⟩ := (vw_props hp hm hzp k (mem_range_succ_iff.mp hk)).2.2
    unfold V W at hq
    apply (h4.pow k).dvd_mul_left.mp
    refine ⟨((m.choose k:R) * (z^2)^k) * q, ?_⟩
    rw [show (4:R)^k = (-4)^k * (-1)^k by rw [← mul_pow]; ring] at hq
    linear_combination ((m.choose k:R) * (z^2)^k)*hq
  have hh := landen_mixed p m hp hm hzp z hz
  suffices ∀ h d l : R, (p:R) ∣ h-d → 2*h=l*(h+d) → h^2=l^4*d^2 from this _ _ _ hd hh
  rintro h d l ⟨q,hq⟩ he
  have h0 : (h-d)^2=0 := by rw [hq, mul_pow, hzp, zero_mul]
  have ht : 2*((1-l)*h) = -l*(h-d) := by linear_combination he
  have hz' : ((1-l)*h)^2 = 0 := by
    apply (h2.pow 2).mul_left_cancel
    rw [← mul_pow, ht, mul_pow, h0, mul_zero, mul_zero]
  have hj : l*d=(2-l)*h := by linear_combination -he
  calc
    _ = l^2*((2-l)*h)^2 := by linear_combination (1+2*l-l^2)*hz'
    _ = _ := by rw [← hj]; ring

lemma CM_transform (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hzp : (p:R)^2=0)
    (z u : R) (hz : z^2 = 3*z-4) (hu : 16*u=1-z^2) :
    D m (-u)^2 = D m (-z^2)^2 := by
  let y := 3-z
  have hy : y^2=3*y-4 := by unfold y; linear_combination hz
  have hy2 : y^2=1-z^2 := by unfold y; linear_combination 2*hz
  have hy3 : (1-y)^2 = -z := by unfold y; linear_combination hz
  have hw : z^2*(1-z^2)=16 := by linear_combination -(z^2+3*z+4)*hz
  have hu2 : u*z^2 = 1 := by
    have h16 : IsUnit (16:R) := by
      rw [show (16:R)=2^4 by ring]
      exact (two_unit hp hm hzp).pow 4
    apply h16.mul_left_cancel
    linear_combination z^2*hu + hw
  have hb : D m (-y^2) = (-1)^m * D m (-z^2) := by
    rw [hy2, show -(1-z^2) = -1 - (-z^2) by ring, D_flip]
  have hc : ((-u)^m)^2 * ((1-y)^(p-1))^4 * ((-1:R)^m)^2 = 1 := by
    rw [show p-1=2*m by omega, pow_mul (1-y), hy3]
    calc
      _ = (u*z^2)^(2*m) := by
        ring_nf
        rw [pow_mul (-1:R) m 8, ← pow_mul, Nat.mul_comm m 8, pow_mul]
        norm_num
      _ = 1 := by rw [hu2, one_pow]
  rw [D_recip m hu2, ← hy2, mul_pow, landen_sq p m hp hm hzp y hy, hb, mul_pow]
  linear_combination (D m (-z^2))^2 * hc

lemma CM_value (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hzp : (p:R)^2=0)
    (z u : R) (hz : z^2 = 3*z-4) (hu : 16*u=1-z^2)
    (hcl : ∀ a : R, D m a ^ 2 = E m (a*(1+a))) :
    E m ((-u)*(1 + -u)) = E m (-16 : R) := by
  have hw : z^2*(1-z^2)=16 := by linear_combination -(z^2+3*z+4)*hz
  rw [← hcl, CM_transform p m hp hm hzp z u hz hu, hcl,
    show -z^2*(1 + -z^2) = -16 by linear_combination -hw]

end CentralSquare

namespace CentralSquare

open OeisA190969
variable {R : Type*} [CommRing R]

lemma scaled_entry (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hzp : (p:R)^2=0)
    (z u : R) (hz : z^2 = 3*z-4) (hu : 16*u=1-z^2)
    (k : ℕ) (hk : k ≤ m) :
    (-4096:R)^k * ((m.choose k:R) * (m+k).choose k * (2*k).choose k * ((-u)*(1 + -u))^k) =
      (z+1)^(4*k) * ((2*k).choose k:R)^3 := by
  have ht : 256*((-u)*(1 + -u)) = (z+1)^4 := by
    linear_combination (16*u + (1-z^2) - 16)*hu - (4*(z+1))*hz
  have he := central_pair p m hp hm hzp k hk
  calc
    _ = (-256:R)^k * (16^k*((m.choose k:R)*(m+k).choose k)) *
        ((2*k).choose k:R) * ((-u)*(1 + -u))^k := by
          rw [show (-4096:R)^k = (-256)^k*16^k by rw [← mul_pow]; ring]
          ring
    _ = _ := by
      rw [he, pow_mul (z+1), ← ht, mul_pow (256:R),
        show (256:R)^k = (-256)^k*(-1)^k by rw [← mul_pow]; ring]
      ring

abbrev QR (R : Type*) [CommRing R] := QuadraticAlgebra R (-4) 3

lemma qroot : (QuadraticAlgebra.omega : QR R)^2 = 3*QuadraticAlgebra.omega-4 := by
  rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  rw [map_neg, map_ofNat, map_ofNat]
  ring

def qproj : QR R →+ R where
  toFun z := z.im
  map_zero' := rfl
  map_add' _ _ := rfl

lemma qproj_E (m : ℕ) : qproj (E m (-16 : QR R)) = 0 := by
  have he : (algebraMap R (QR R)) (E m (-16:R)) = E m (-16:QR R) := by simp [E, map_ofNat]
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

lemma proj_term (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (hzp : (p : QR (ZMod (p^2)))^2 = 0)
    (u : QR (ZMod (p^2))) (hu : 16*u=1-QuadraticAlgebra.omega^2)
    (k : ℕ) (hk : k ≤ m) :
    qproj ((m.choose k:QR (ZMod (p^2))) * ((m+k).choose k:QR (ZMod (p^2))) *
      ((2*k).choose k:QR (ZMod (p^2))) * ((-u)*(1 + -u))^k) =
      (a (4*k):ZMod (p^2))*((2*k).choose k : ZMod (p^2))^3 * ((-4096:ZMod (p^2))^k)⁻¹ := by
  have hz : (p:ZMod (p^2))^2=0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hi : IsUnit (-4096:ZMod (p^2)) := by
    rw [show (-4096:ZMod (p^2))=-(2^12) by ring]
    exact ((two_unit hp hm hz).pow 12).neg
  have he := scaled_entry p m hp hm hzp QuadraticAlgebra.omega u qroot hu k hk
  let f := algebraMap (ZMod (p^2)) (QR (ZMod (p^2)))
  have hsc (b : ZMod (p^2)) (q : QR (ZMod (p^2))) : qproj (f b * q) = b*qproj q := by
    change (algebraMap _ _ b * q).im = b*q.im
    simp
  have eq : (-4096:QR (ZMod (p^2)))^k = f ((-4096:ZMod (p^2))^k) := by simp [f, map_ofNat]
  have ec : ((2*k).choose k : QR (ZMod (p^2)))^3 = f (((2*k).choose k : ZMod (p^2))^3) := by
    simp [f]
  have hg := congrArg (qproj (R:=ZMod (p^2))) he
  rw [eq,hsc,ec,mul_comm _ (f _),hsc] at hg
  change _ = _ * ((QuadraticAlgebra.omega+1:QR (ZMod (p^2)))^(4*k)).im at hg
  rw [alpha_proj] at hg
  apply (hi.pow k).mul_left_cancel
  rw [hg, mul_left_comm, ZMod.mul_inv_of_unit _ (hi.pow k), mul_one, mul_comm]

lemma reduce_to_clausen (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (hcl : ∀ a : QR (ZMod (p^2)), D m a ^ 2 = E m (a*(1+a))) : sMod p 2 = 0 := by
  have hz : (p:ZMod (p^2))^2=0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have hzp : (p:QR (ZMod (p^2)))^2=0 := by
    simpa using congrArg (algebraMap (ZMod (p^2)) (QR (ZMod (p^2)))) hz
  have h16 : IsUnit (16:QR (ZMod (p^2))) := by
    rw [show (16:QR (ZMod (p^2))) = 2^4 by ring]
    exact (two_unit hp hm hzp).pow 4
  obtain ⟨u,hu⟩ := (h16.dvd : (16:QR (ZMod (p^2))) ∣ 1-QuadraticAlgebra.omega^2)
  have he := CM_value p m hp hm hzp QuadraticAlgebra.omega u qroot hu.symm hcl
  have hg := congrArg (qproj (R:=ZMod (p^2))) he
  rw [qproj_E, E, map_sum] at hg
  unfold sMod
  rw [← hg]
  symm
  trans ∑ k ∈ range (m+1), (a (4*k):ZMod (p^2))*((2*k).choose k : ZMod (p^2))^3 *
    ((-4096:ZMod (p^2))^k)⁻¹
  · exact sum_congr rfl fun k hk => proj_term p m hp hm hzp u hu.symm k (mem_range_succ_iff.mp hk)
  · refine sum_subset (range_mono (by omega)) ?_
    intro k hk h
    simp only [mem_range] at hk h
    have hd : p ∣ (2*k).choose k := hp.dvd_choose hk (by omega) (by omega)
    have hd3 : p^2 ∣ ((2*k).choose k)^3 :=
      (pow_dvd_pow p (by decide : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd hd 3)
    rw [← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).mpr hd3, mul_zero, zero_mul]

end CentralSquare

open OeisA190969
namespace OpenProblemsAttempt

theorem solution (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : sMod p 2 = 0 := by
  obtain ⟨m,hm⟩ := hp.odd_of_ne_two hp2
  exact CentralSquare.reduce_to_clausen p m hp hm (CentralSquare.clausen m)

end OpenProblemsAttempt

