import FormalConjectures.OEIS.«179537»

/-!
# A179537, first conjecture of Zhi-Wei Sun

The alternating sum reduces to a sum of cubed central binomial coefficients.
By a finite Clausen identity, it suffices to compute the square of a Legendre
polynomial at 3√(-7). These polynomials are coefficients of the invariant
differential of a Jacobi quartic. We prove the required complex multiplication
formulas directly using formal power series, degrees of rational functions and
the p-adic norm.

This is an independent derivation. A newer Formal Conjectures snapshot
credits an earlier formal proof at PALOMAR-2026-12-04-000038.
-/

noncomputable section
open PowerSeries

namespace JacCM
variable {K : Type} [Field K] [CharZero K]

def f (j : K) (x : PowerSeries K) : PowerSeries K :=
  1 - 6 * C j * x^2 + x^4

structure JacLog (j : K) where
  L : PowerSeries K
  zero : L.constantCoeff = 0
  one : L.coeff 1 = 1
  eqn : (derivative K L)^2 * f j X = 1

variable {j : K}

def R (l : JacLog j) (u : K) : PowerSeries K :=
  (l.L.substInvOfIsUnit (by rw [l.one]; exact isUnit_one)).subst (C u * l.L)

def IsRat (w : PowerSeries K) : Prop :=
  ∃ P Q : Polynomial K, Q ≠ 0 ∧ w * (Q : PowerSeries K) = (P : PowerSeries K)

structure Frac (w : PowerSeries K) where
  P : Polynomial K
  Q : Polynomial K
  hQ : Q ≠ 0
  hcop : IsCoprime P Q
  heq : w * (Q : PowerSeries K) = (P : PowerSeries K)

def ht (w : PowerSeries K) : ℕ :=
  open Classical in
  if h : Nonempty (Frac w) then
    max h.some.P.natDegree h.some.Q.natDegree
  else 0

end JacCM
end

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

noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] {j : K}

theorem cc_diff (w : PowerSeries K) : (derivative K w).constantCoeff = w.coeff 1 := by
  simpa only [coeff_zero_eq_constantCoeff, Nat.cast_zero, zero_add, mul_one] using
    coeff_derivative w 0

theorem cc_sub {w : PowerSeries K} (hw : w.constantCoeff = 0) (g : PowerSeries K) :
    PowerSeries.constantCoeff (g.subst w) = g.constantCoeff := by
  have hj : PowerSeries.constantCoeff ((g - C g.constantCoeff).subst w) = 0 :=
    constantCoeff_subst_eq_zero (a := w) hw _ (by simp)
  rw [subst_sub (HasSubst.of_constantCoeff_zero' hw), subst_C] at hj
  change PowerSeries.constantCoeff (g.subst w - C g.constantCoeff) = 0 at hj
  rw [map_sub, constantCoeff_C] at hj
  exact sub_eq_zero.mp hj

private theorem sc_zero (l : JacLog j) (u : K) :
    (C u * l.L).constantCoeff = 0 := by simp [l.zero]

theorem R_zero (l : JacLog j) (u : K) : (R l u).constantCoeff = 0 := by
  unfold R
  rw [cc_sub (sc_zero l u), constantCoeff_substInvOfIsUnit]

theorem R_eq (l : JacLog j) (u : K) : l.L.subst (R l u) = C u * l.L := by
  have hg := HasSubst.of_constantCoeff_zero' (sc_zero l u)
  have hu : IsUnit (l.L.coeff 1) := by rw [l.one]; exact isUnit_one
  unfold R
  rw [← subst_comp_subst_apply (HasSubst.substInvOfIsUnit l.L hu) hg,
      subst_substInvOfIsUnit_right _ l.zero, subst_X hg]

private theorem R_of_eq (l : JacLog j) (u : K) (w : PowerSeries K)
    (hw : w.constantCoeff = 0) (h : l.L.subst w = C u * l.L) : w = R l u := by
  have hu : IsUnit (l.L.coeff 1) := by rw [l.one]; exact isUnit_one
  have hg := HasSubst.of_constantCoeff_zero' hw
  unfold R
  rw [← h, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' l.zero) hg,
      subst_substInvOfIsUnit_left _ l.zero hu, subst_X hg]

private theorem sub_diffeq (l : JacLog j) (w : PowerSeries K) (hw : w.constantCoeff = 0) :
    ((derivative K l.L).subst w : PowerSeries K)^2 * f j w = 1 := by
  have ha := HasSubst.of_constantCoeff_zero' hw
  let hom : PowerSeries K →ₐ[K] PowerSeries K := substAlgHom ha
  have hh (g : PowerSeries K) : hom g = g.subst w := congrFun (coe_substAlgHom ha) g
  have hx : hom X = w := (hh X).trans (subst_X ha)
  have hc : hom (C j) = C j := (hh (C j)).trans (subst_C j)
  have he := congrArg hom l.eqn
  simp only [f, map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, hx, hc] at he
  rw [hh] at he
  exact he

def Y (l : JacLog j) (u : K) : PowerSeries K :=
  ((derivative K l.L).subst (R l u) : PowerSeries K)⁻¹

theorem Y_cc (l : JacLog j) (u : K) : (Y l u).constantCoeff = 1 := by
  rw [Y, constantCoeff_inv, cc_sub (R_zero l u), cc_diff, l.one, inv_one]

private theorem Y_mul (l : JacLog j) (u : K) :
    (derivative K l.L).subst (R l u) * Y l u = (1 : PowerSeries K) := by
  apply PowerSeries.mul_inv_cancel
  rw [cc_sub (R_zero l u), cc_diff, l.one]
  exact one_ne_zero

theorem Y_sq (l : JacLog j) (u : K) : Y l u ^ 2 = f j (R l u) := by
  calc
    _ = (((derivative K l.L).subst (R l u) : PowerSeries K)^2 *
          f j (R l u)) * Y l u ^ 2 := by rw [sub_diffeq l _ (R_zero l u), one_mul]
    _ = ((derivative K l.L).subst (R l u) * Y l u : PowerSeries K)^2 *
          f j (R l u) := by ring
    _ = _ := by rw [Y_mul, one_pow, one_mul]

theorem R_diff (l : JacLog j) (u : K) :
    derivative K (R l u) = C u * derivative K l.L * Y l u := by
  have he := congrArg (derivative K) (R_eq l u)
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' (R_zero l u)),
      Derivation.leibniz, derivative_C, smul_eq_mul, smul_zero, add_zero] at he
  rw [← he, mul_right_comm, Y_mul, one_mul]

theorem R_one (l : JacLog j) (u : K) : (R l u).coeff 1 = u := by
  rw [← cc_diff, R_diff]
  simp [Y_cc, cc_diff, l.one]

theorem R_target (l : JacLog j) (u : K) :
    (derivative K (R l u))^2 * f j X = C u ^ 2 * f j (R l u) := by
  rw [R_diff, mul_pow, mul_pow, Y_sq]
  linear_combination C u^2 * f j (R l u) * l.eqn

variable [CharZero K]

theorem R_uniq (l : JacLog j) (u : K) (w : PowerSeries K)
    (hw : w.constantCoeff = 0) (h1 : w.coeff 1 = u)
    (he : (derivative K w)^2 * f j X = C u ^ 2 * f j w) : w = R l u := by
  have ha := HasSubst.of_constantCoeff_zero' hw
  apply R_of_eq l u w hw
  apply derivative.ext
  · rw [derivative_subst ha, Derivation.leibniz, derivative_C, smul_eq_mul, smul_zero, add_zero]
    have hs : ((derivative K l.L).subst w * derivative K w : PowerSeries K)^2 =
        (C u * derivative K l.L)^2 := by
      calc
        _ = ((derivative K l.L).subst w : PowerSeries K)^2 *
              ((derivative K w)^2 * f j X) * (derivative K l.L)^2 := by
              rw [mul_pow]
              linear_combination -(((derivative K l.L).subst w : PowerSeries K)^2 *
                (derivative K w)^2) * l.eqn
        _ = _ := by
          rw [he, mul_pow]
          linear_combination C u^2 * (derivative K l.L)^2 * sub_diffeq l w hw
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact h
    · have hn := congrArg (constantCoeff (R := K)) h
      simp only [map_mul, map_neg, constantCoeff_C, cc_sub hw, cc_diff, h1, l.one,
        one_mul, mul_one] at hn
      have hu : u = 0 := by
        apply (mul_eq_zero.mp (show (2 : K) * u = 0 from by linear_combination hn)).resolve_left
        norm_num
      rw [h, hu, map_zero, zero_mul, neg_zero]
  · rw [cc_sub hw, l.zero, sc_zero]
end JacCM
end
noncomputable section
open PowerSeries
namespace JacCM
variable {S : Type} [CommRing S]

private def addPoly (c x y A B : S) : S :=
  (A*B - c*x*y)*(1+x^2*y^2) + 2*x*y*(x^2+y^2)

private theorem addPoly_sq (c x y A B : S)
    (hA : A^2 = 1 - c*x^2 + x^4) (hB : B^2 = 1 - c*y^2 + y^4) :
    addPoly c x y A B ^ 2 =
      (1-x^2*y^2)^4 - c*(x*B+y*A)^2*(1-x^2*y^2)^2 + (x*B+y*A)^4 := by
  have hN : (x*B+y*A)^2 =
      (x^2+y^2)*(1+x^2*y^2)+2*x*y*(A*B-c*x*y) := by
    linear_combination y^2 * hA + x^2 * hB
  have hU : (A*B-c*x*y)^2 - (x^2+y^2)^2 =
      (1-x^2*y^2)^2 - c*(x*B+y*A)^2 := by
    linear_combination (B^2+c*y^2) * hA + (1+x^4) * hB
  calc
    _ = ((A*B-c*x*y)^2 - (x^2+y^2)^2)*(1-x^2*y^2)^2 + (x*B+y*A)^4 := by
      rw [show (x*B+y*A)^4 = ((x*B+y*A)^2)^2 from by ring, hN]
      unfold addPoly
      ring
    _ = _ := by rw [hU]; ring

private theorem addPoly_diff (c x y A B a b : S)
    (hA : A^2 = 1 - c*x^2 + x^4) (hB : B^2 = 1 - c*y^2 + y^4) :
    (x * b * (-c*y+2*y^3) + B * (a*A) + (y * a * (-c*x+2*x^3) + A * (b*B))) *
      (1-x^2*y^2) - (x*B+y*A)*(-(x^2 * (2*y*(b*B)) + y^2 * (2*x*(a*A)))) =
      (a+b) * addPoly c x y A B := by
  unfold addPoly
  linear_combination 2*a*x*y^3 * hA + 2*b*x^3*y * hB

end JacCM
end
noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] [CharZero K] {j : K}

theorem Y_diff (l : JacLog j) (u : K) :
    derivative K (Y l u) =
      C u * derivative K l.L * (-(6*C j)*R l u + 2*(R l u)^3) := by
  have hY : Y l u ≠ 0 := by
    intro hz
    have h := Y_cc l u
    rw [hz, map_zero] at h
    exact zero_ne_one h
  have hc : derivative K (6 * C j) = 0 := by
    rw [← map_ofNat (C (R := K)) 6, ← map_mul, derivative_C]
  have h := congrArg (derivative K) (Y_sq l u)
  rw [f, derivative_pow, map_add, map_sub, derivative_one, Derivation.leibniz, hc,
      smul_zero, add_zero, smul_eq_mul, derivative_pow, derivative_pow, R_diff] at h
  norm_num at h
  have h2 : (2 : PowerSeries K) ≠ 0 := by
    intro hn
    have hh := congrArg (constantCoeff (R := K)) hn
    rw [map_ofNat, map_zero] at hh
    norm_num at hh
  apply mul_left_cancel₀ (mul_ne_zero h2 hY)
  linear_combination h

omit [CharZero K] in
private theorem quotient_diff (D N Z : PowerSeries K) (h : Z * D = N) :
    derivative K Z * D^2 = derivative K N * D - N * derivative K D := by
  rw [← h, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

private theorem add_diff (l : JacLog j) (u v : K) (Z : PowerSeries K)
    (he : Z * (1 - R l u^2 * R l v^2) = R l u * Y l v + R l v * Y l u) :
    derivative K Z * (1 - R l u^2 * R l v^2)^2 =
      C (u+v) * derivative K l.L *
        addPoly (6*C j) (R l u) (R l v) (Y l u) (Y l v) := by
  rw [quotient_diff _ _ _ he, map_add, map_sub, derivative_one, zero_sub]
  simp only [Derivation.leibniz, smul_eq_mul, derivative_pow, R_diff, Y_diff]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [map_add, add_mul _ _ (derivative K l.L), ← mul_assoc (R l u) (C v * _),
      ← mul_assoc (R l v) (C u * _)]
  exact addPoly_diff _ _ _ _ _ _ _ (Y_sq l u) (Y_sq l v)
end JacCM
end
noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] [CharZero K] {j : K}

private theorem add_uniq (l : JacLog j) (u : K) (Z D Q : PowerSeries K)
    (hz : Z.constantCoeff = 0) (hd : D.constantCoeff = 1) (hq : Q.constantCoeff = 1)
    (hdiff : derivative K Z * D^2 = C u * derivative K l.L * Q)
    (hsq : Q^2 = f j Z * D^4) : Z = R l u := by
  have hD : D ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact zero_ne_one hd
  apply R_uniq l u Z hz
  · have h := congrArg (constantCoeff (R := K)) hdiff
    simpa only [map_mul, cc_diff, map_pow, hd, hq, l.one, constantCoeff_C, one_pow, mul_one] using h
  · apply mul_right_cancel₀ (pow_ne_zero 4 hD)
    calc
      _ = (derivative K Z * D^2)^2 * f j X := by ring
      _ = _ := by
        rw [hdiff, mul_pow, mul_pow, hsq]
        linear_combination C u^2 * (f j Z * D^4) * l.eqn

omit [CharZero K] in
private theorem add_cc (l : JacLog j) (u v : K) :
    (1 - R l u^2 * R l v^2).constantCoeff = 1 := by
  simp [R_zero]

theorem R_add (l : JacLog j) (u v : K) :
    R l (u+v) * (1 - R l u^2 * R l v^2) = R l u * Y l v + R l v * Y l u := by
  let D := 1 - R l u^2 * R l v^2
  let N := R l u * Y l v + R l v * Y l u
  let Z := N * D⁻¹
  let Q := addPoly (6*C j) (R l u) (R l v) (Y l u) (Y l v)
  have hd : D.constantCoeff = 1 := add_cc l u v
  have he : Z * D = N := by
    rw [show Z = N * D⁻¹ from rfl, mul_assoc, PowerSeries.inv_mul_cancel D (by rw [hd]; exact one_ne_zero), mul_one]
  have hz : Z.constantCoeff = 0 := by simp [Z, N, R_zero]
  have hq : Q.constantCoeff = 1 := by simp [Q, addPoly, R_zero, Y_cc]
  have hsq : Q^2 = f j Z * D^4 := by
    have h : Q^2 = D^4 - (6*C j)*N^2*D^2 + N^4 :=
      addPoly_sq _ _ _ _ _ (Y_sq l u) (Y_sq l v)
    rw [h, ← he, f]
    ring
  have hr := add_uniq l (u+v) Z D Q hz hd hq (add_diff l u v Z he) hsq
  rw [← hr]
  exact he

theorem R_neg (l : JacLog j) (u : K) : R l (-u) = -R l u := by
  symm
  apply R_uniq l (-u) (-R l u)
  · rw [map_neg, R_zero, neg_zero]
  · rw [map_neg, R_one]
  · rw [map_neg, neg_sq, map_neg, neg_sq, R_target]
    unfold f; ring

theorem Y_neg (l : JacLog j) (u : K) : Y l (-u) = Y l u := by
  have h : Y l (-u)^2 = Y l u^2 := by rw [Y_sq, Y_sq, R_neg]; unfold f; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact h
  · have hh := congrArg (constantCoeff (R := K)) h
    rw [map_neg, Y_cc, Y_cc] at hh
    have hh' : (2 : K) = 0 := by linear_combination hh
    norm_num at hh'

theorem R_sub (l : JacLog j) (u v : K) :
    R l (u-v) * (1 - R l u^2 * R l v^2) = R l u * Y l v - R l v * Y l u := by
  simpa only [R_neg, Y_neg, neg_sq, neg_mul, sub_eq_add_neg] using R_add l u (-v)

theorem R_prod (l : JacLog j) (u v : K) :
    R l (u+v) * R l (u-v) * (1 - R l u^2 * R l v^2) = R l u^2 - R l v^2 := by
  have hn : 1 - R l u^2 * R l v^2 ≠ 0 := by
    intro h
    have hh := add_cc l u v
    rw [h, map_zero] at hh
    exact zero_ne_one hh
  apply mul_right_cancel₀ hn
  rw [mul_right_comm (R l (u+v)) (R l (u-v)), mul_assoc (R l (u+v) * _), R_add, R_sub]
  have hu := Y_sq l u
  have hv := Y_sq l v
  unfold f at hu hv
  linear_combination R l u^2 * hv - R l v^2 * hu

theorem R_sum (l : JacLog j) (u v : K) :
    (R l (u+v)^2 + R l (u-v)^2) * (1 - R l u^2 * R l v^2)^2 =
      2 * (R l u^2 * f j (R l v) + R l v^2 * f j (R l u)) := by
  rw [add_mul, ← mul_pow (R l (u+v)), ← mul_pow (R l (u-v)), R_add, R_sub, ← Y_sq l u, ← Y_sq l v]
  ring
end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] [CharZero K]

private def leglog (j : K) : PowerSeries K :=
  PowerSeries.mk fun n => if n % 2 = 1 then
    CentralSquare.D (n/2) ((3*j-1)/2) / n else 0

private theorem leglog_odd (j : K) (m : ℕ) :
    ((2*m+1:ℕ):K) * (leglog j).coeff (2*m+1) =
      CentralSquare.D m ((3*j-1)/2) := by
  rw [leglog, coeff_mk, if_pos (by omega), show (2*m+1)/2 = m by omega, mul_comm]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))

omit [CharZero K] in
private theorem leglog_even (j : K) (m : ℕ) : (leglog j).coeff (2*m) = 0 := by
  rw [leglog, coeff_mk, if_neg (by omega)]

private theorem legdiff_even (j : K) (m : ℕ) :
    (derivative K (leglog j)).coeff (2*m) = CentralSquare.D m ((3*j-1)/2) := by
  rw [coeff_derivative, ← leglog_odd, Nat.cast_add, Nat.cast_one, mul_comm]

omit [CharZero K] in
private theorem legdiff_odd (j : K) (m : ℕ) :
    (derivative K (leglog j)).coeff (2*m+1) = 0 := by
  rw [coeff_derivative, show 2*m+1+1 = 2*(m+1) by omega, leglog_even, zero_mul]

private theorem legdiff_initial (j : K) :
    (derivative K (leglog j)).coeff 0 = 1 ∧
    (derivative K (leglog j)).coeff 1 = 0 ∧
    (derivative K (leglog j)).coeff 2 = 3*j ∧
    (derivative K (leglog j)).coeff 3 = 0 := by
  refine ⟨?_, legdiff_odd j 0, ?_, legdiff_odd j 1⟩
  · rw [show 0 = 2 * (0:ℕ) by rfl, legdiff_even]
    simp [CentralSquare.D]
  · change (derivative K (leglog j)).coeff (2*1) = 3*j
    rw [legdiff_even]
    norm_num [CentralSquare.D, Finset.sum_range_succ, Nat.choose]
    ring

private theorem coeff_euler (g : PowerSeries K) (n : ℕ) :
    (derivative K g * X).coeff n = (n:K) * g.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_mul_X, coeff_derivative, Nat.cast_succ, mul_comm]

/-- Legendre's recurrence in differential form for the even series. -/
private theorem legdiff_ode (j : K) :
    let g := derivative K (leglog j)
    let e := derivative K g * X
    e - (C (6*j) * (e+g)) * X^2 + (e+g+g) * X^4 = 0 := by
  intro g e
  obtain ⟨h0,h1,h2,h3⟩ := legdiff_initial j
  ext n
  rw [map_add, map_sub, map_zero, coeff_mul_X_pow', coeff_mul_X_pow']
  by_cases hn : n < 4
  · interval_cases n <;>
      norm_num only [e, g, coeff_euler, coeff_C_mul, map_add, if_true, if_false, h0, h1, h2, h3] <;> ring
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+4 := ⟨n-4, by omega⟩
  rw [if_pos (by omega), if_pos (by omega), show m+4-4 = m by omega,
    show m+4-2 = m+2 by omega, coeff_C_mul, map_add, map_add, map_add]
  dsimp only [e, g]
  simp only [coeff_euler]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 2*k ∨ m = 2*k+1 := ⟨m/2, by omega⟩
  rcases hk with rfl|rfl
  · rw [show 2*k+4 = 2*(k+2) by omega, show 2*k+2 = 2*(k+1) by omega]
    simp only [legdiff_even]
    push_cast
    linear_combination 2 * CentralSquare.D_rec k ((3*j-1)/2)
  · rw [show 2*k+1+4 = 2*(k+2)+1 by omega, show 2*k+1+2 = 2*(k+1)+1 by omega]
    simp [legdiff_odd]

private theorem legdiff_eqn (j : K) :
    (derivative K (leglog j))^2 * f j X = 1 := by
  let g := derivative K (leglog j)
  have h := legdiff_ode j
  change derivative K g * X - (C (6*j) * (derivative K g * X + g)) * X^2 +
    (derivative K g * X + g + g) * X^4 = 0 at h
  rw [map_mul, map_ofNat] at h
  have hc : derivative K (6 * C j) = 0 := by
    rw [← map_ofNat (C (R := K)) 6, ← map_mul, derivative_C]
  apply derivative.ext
  · change derivative K (g^2 * f j X) = derivative K 1
    apply mul_right_cancel₀ (X_ne_zero (R:=K))
    rw [f, Derivation.leibniz, map_add, map_sub, derivative_one, Derivation.leibniz,
      hc, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul, derivative_pow,
      derivative_pow, derivative_pow, derivative_X]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linear_combination 2 * g * h
  · have hc0 := (legdiff_initial j).1
    rw [coeff_zero_eq_constantCoeff] at hc0
    simp [f, hc0]

theorem mk_log (j : K) : ∃ l : JacLog j,
    (∀ m : ℕ, ((2*m+1:ℕ):K)*l.L.coeff (2*m+1) = CentralSquare.D m ((3*j-1)/2)) ∧
    ∀ m : ℕ, l.L.coeff (2*m) = 0 := by
  have h0 : (leglog j).constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    exact leglog_even j 0
  have h1 : (leglog j).coeff 1 = 1 := by
    simpa only [coeff_derivative, Nat.cast_zero, zero_add, mul_one] using
      (legdiff_initial j).1
  exact ⟨⟨leglog j, h0, h1, legdiff_eqn j⟩, leglog_odd j, leglog_even j⟩

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM

section
variable {A : Type} [CommRing A]

/-- The numerator and denominator for multiplication by a square root of -7. -/
def mP (j t : A) := j*t - 21*t^3 - 5*j*t^5 + t^7
def mQ (j t : A) := 1 - 5*j*t^2 - 21*t^4 + j*t^6
def mDP (j t : A) := j - 63*t^2 - 25*j*t^4 + 7*t^6
def mDQ (j t : A) := -10*j*t - 84*t^3 + 6*j*t^5
def mN (j t : A) := mDP j t * mQ j t - mP j t * mDQ j t

set_option maxHeartbeats 1600000 in
lemma mN_sq {j : A} (hj : j^2 = -7) (t : A) :
    mN j t ^ 2 * (1 - 6*j*t^2 + t^4) =
      j^2 * (mQ j t^4 - 6*j*mP j t^2*mQ j t^2 + mP j t^4) := by
  unfold mN mDP mDQ mP mQ
  linear_combination
    (j^5*(150*t^22 - 1560*t^18 + 4356*t^14 - 1560*t^10 + 150*t^6)
      + j^4*(-61*t^24 - 5033*t^20 + 20198*t^16 + 20198*t^12 - 5033*t^8 - 61*t^4)
      + j^3*(6*t^26 + 1592*t^22 - 22*t^18 + 167856*t^14 - 22*t^10 + 1592*t^6 + 6*t^2)
      + j^2*(-10*t^24 + 15646*t^20 + 92396*t^16 + 92396*t^12 + 15646*t^8 - 10*t^4)
      + j*(-18*t^26 - 6118*t^22 - 69894*t^18 - 208900*t^14 - 69894*t^10 - 6118*t^6 - 18*t^2)
      + 567*t^24 + 8379*t^20 + 35854*t^16 + 35854*t^12 + 8379*t^8 + 567*t^4) * hj

end

variable {K : Type} [Field K] {j : K}

lemma mDiff {r : PowerSeries K} (h : r * mQ (C j) X = mP (C j) X) :
    derivative K r * mQ (C j) X ^ 2 = mN (C j) X := by
  have h5 : derivative K 5 = 0 := by rw [← map_ofNat (C (R := K)) 5, derivative_C]
  have h21 : derivative K 21 = 0 := by rw [← map_ofNat (C (R := K)) 21, derivative_C]
  have hd : derivative K (mP (C j) X) = mDP (C j) X := by
    simp [mP,mDP,Derivation.leibniz,smul_eq_mul,h5,h21]
    ring
  have he : derivative K (mQ (C j) X) = mDQ (C j) X := by
    simp [mQ,mDQ,Derivation.leibniz,smul_eq_mul,h5,h21]
    ring
  have h' := congrArg (derivative K) h
  rw [Derivation.leibniz,hd,he,smul_eq_mul,smul_eq_mul] at h'
  unfold mN
  linear_combination mQ (C j) X * h' - mDQ (C j) X * h

lemma mQ_cc (j : K) : constantCoeff (mQ (C j) X) = 1 := by simp [mQ]

lemma mQ_ne (j : K) : mQ (C j) X ≠ 0 := by
  intro h
  simpa [h] using mQ_cc j

lemma mP_cc (j : K) : constantCoeff (mP (C j) X) = 0 := by simp [mP]

variable [CharZero K]
lemma R_id (l : JacLog j) : R l 1 = X := by
  symm
  refine R_uniq l 1 X (by simp) (by simp) ?_
  simp

lemma R_cm (l : JacLog j) (hj : j^2 = -7) : R l j * mQ (C j) X = mP (C j) X := by
  let r := mP (C j) X * (mQ (C j) X)⁻¹
  have he : r * mQ (C j) X = mP (C j) X := by
    rw [show r = _ from rfl, mul_assoc, mul_comm (_:PowerSeries K)⁻¹,
      PowerSeries.mul_inv_cancel _ (by rw [mQ_cc]; exact one_ne_zero),mul_one]
  have h : r = R l j := by
    apply R_uniq
    · simpa [mP_cc,mQ_cc] using congrArg constantCoeff he
    · have hd := congrArg constantCoeff (mDiff he)
      simpa [mN,mDP,mP_cc,mQ_cc,cc_diff] using hd
    · have hh : (C j)^2 = -7 := by rw [← map_pow,hj,map_neg,map_ofNat]
      have hx := mN_sq hh X
      apply mul_right_cancel₀ (pow_ne_zero 4 (mQ_ne j))
      unfold f
      rw [← mDiff he, ← he] at hx
      linear_combination hx
  rwa [← h]

omit [CharZero K] in
lemma R_comp (l : JacLog j) (u v : K) :
    (R l u).subst (R l v) = R l (u*v) := by
  have hr := HasSubst.of_constantCoeff_zero' (R_zero l v)
  unfold R at *
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (by simp [l.zero])) hr]
  rw [subst_mul hr, subst_C]
  have h := R_eq l v
  unfold R at h
  rw [h,map_mul,mul_assoc]
  rfl

lemma R_cm_mul (l : JacLog j) (hj : j^2 = -7) (u : K) :
    R l (j*u) * mQ (C j) (R l u) = mP (C j) (R l u) := by
  let h := HasSubst.of_constantCoeff_zero' (R_zero l u)
  let g : PowerSeries K →ₐ[K] PowerSeries K := substAlgHom h
  have hg (w : PowerSeries K) : g w = w.subst (R l u) := congrFun (coe_substAlgHom h) w
  have hx : g X = R l u := (hg X).trans (subst_X h)
  have hc : g (C j) = C j := (hg (C j)).trans (subst_C j)
  have hr := (hg (R l j)).trans (R_comp l j u)
  have e := congrArg g (R_cm l hj)
  simp only [mP,mQ,map_sub,map_add,map_pow,map_ofNat,map_one,map_mul,hx,hc,hr] at e
  exact e

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
abbrev Mer (K : Type) [Field K] := FractionRing (PowerSeries K)
variable {K : Type} [Field K]

abbrev emb : PowerSeries K →+* Mer K := algebraMap _ _

def rev : Polynomial K →+* Mer K :=
  Polynomial.eval₂RingHom (emb.comp C) (emb X)⁻¹

lemma emb_inj : Function.Injective (emb (K:=K)) := IsFractionRing.injective _ _

@[simp] lemma emb_zero {x : PowerSeries K} : emb x = 0 ↔ x = 0 :=
  map_eq_zero_iff emb emb_inj

lemma emb_ne {x : PowerSeries K} (h : x ≠ 0) : emb x ≠ 0 := mt emb_zero.mp h

@[simp] lemma rev_X : rev (Polynomial.X : Polynomial K) = (emb X)⁻¹ := by
  simp [rev]

@[simp] lemma rev_C (x : K) : rev (Polynomial.C x) = emb (C x) := by
  simp [rev]

lemma emb_poly (P : Polynomial K) :
    P.eval₂ (emb.comp C) (emb X) = emb (P : PowerSeries K) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp [ha,hb]
  | monomial n a => simp [← Polynomial.C_mul_X_pow_eq_monomial]

lemma rev_mul_pow (P : Polynomial K) {n : ℕ} (hn : P.natDegree ≤ n) :
    rev P * (emb X)^n = emb ((P.reflect n) : PowerSeries K) := by
  let := invertibleOfNonzero (emb_ne (X_ne_zero (R:=K)))
  have hb : (P.reflect n).natDegree ≤ n :=
    Polynomial.natDegree_reflect_le.trans (max_le le_rfl hn)
  have h := Polynomial.eval₂_reflect_mul_pow (emb.comp C) (emb X) n (P.reflect n) hb
  rw [Polynomial.reflect_reflect, invOf_eq_inv, emb_poly] at h
  exact h

lemma rev_ne {P : Polynomial K} (h : P ≠ 0) : rev P ≠ 0 := by
  intro he
  have H := rev_mul_pow P le_rfl
  rw [he, zero_mul, eq_comm, emb_zero, Polynomial.coe_eq_zero_iff] at H
  apply h
  simpa using congrArg (Polynomial.reflect P.natDegree) H

/-- A rational series and its value after replacing the variable by its reciprocal. -/
def Seen (x : PowerSeries K) (v : Mer K) : Prop :=
  ∃ P Q : Polynomial K, Q ≠ 0 ∧ x*(Q:PowerSeries K)=(P:PowerSeries K) ∧ v*rev Q=rev P

variable {x y z : PowerSeries K} {u v : Mer K}

lemma Seen.rat (h : Seen x u) : IsRat x := by
  obtain ⟨P,Q,hQ,h,_⟩ := h
  exact ⟨P,Q,hQ,h⟩

lemma Seen.ne (h : Seen x u) (hx : x ≠ 0) : u ≠ 0 := by
  obtain ⟨P,Q,hQ,h,h'⟩ := h
  have hp : P ≠ 0 := by
    intro he
    rw [he, Polynomial.coe_zero] at h
    exact mul_ne_zero hx (mt Polynomial.coe_eq_zero_iff.mp hQ) h
  intro hu
  rw [hu,zero_mul] at h'
  exact rev_ne hp h'.symm

lemma Seen.ext (h : Seen x u) {P Q : Polynomial K}
    (hp : x*(Q:PowerSeries K)=(P:PowerSeries K)) : u*rev Q=rev P := by
  obtain ⟨A,B,hB,he,hr⟩ := h
  have hh : P*B=Q*A := by
    apply Polynomial.coe_injective K
    rw [Polynomial.coe_mul,Polynomial.coe_mul,← hp,← he]
    ring
  apply mul_right_cancel₀ (rev_ne hB)
  rw [← map_mul,hh,map_mul,← hr]
  ring

lemma Seen.poly (P : Polynomial K) : Seen (P:PowerSeries K) (rev P) := by
  exact ⟨P,1,one_ne_zero,by simp,by simp⟩

lemma Seen.X : Seen (PowerSeries.X:PowerSeries K) (emb PowerSeries.X)⁻¹ := by
  simpa using Seen.poly (Polynomial.X : Polynomial K)

lemma Seen.C (k : K) : Seen (PowerSeries.C k) (emb (PowerSeries.C k)) := by
  simpa using Seen.poly (Polynomial.C k)

lemma Seen.nat (n : ℕ) : Seen (n:PowerSeries K) (n:Mer K) := by
  simpa using Seen.C (n:K)

lemma Seen.one : Seen (1:PowerSeries K) 1 := by simpa using Seen.nat (K:=K) 1

lemma Seen.zero : Seen (0:PowerSeries K) 0 := by simpa using Seen.nat (K:=K) 0

lemma Seen.mul (h : Seen x u) (k : Seen y v) : Seen (x*y) (u*v) := by
  obtain ⟨A,B,hB,hx,hu⟩ := h
  obtain ⟨P,Q,hQ,hy,hv⟩ := k
  refine ⟨A*P,B*Q,mul_ne_zero hB hQ,?_,?_⟩
  · rw [Polynomial.coe_mul,Polynomial.coe_mul,mul_mul_mul_comm,hx,hy]
  · rw [map_mul,map_mul,mul_mul_mul_comm,hu,hv]

lemma Seen.pow (h : Seen x u) (n : ℕ) : Seen (x^n) (u^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Seen.one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Seen.sub (h : Seen x u) (k : Seen y v) : Seen (x-y) (u-v) := by
  obtain ⟨A,B,hB,hx,hu⟩ := h
  obtain ⟨P,Q,hQ,hy,hv⟩ := k
  refine ⟨A*Q-P*B,B*Q,mul_ne_zero hB hQ,?_,?_⟩
  · simp only [Polynomial.coe_sub,Polynomial.coe_mul,← hx,← hy]
    ring
  · simp only [map_sub,map_mul,← hu,← hv]
    ring

lemma Seen.add (h : Seen x u) (k : Seen y v) : Seen (x+y) (u+v) := by
  simpa only [zero_sub,sub_neg_eq_add] using h.sub (Seen.zero.sub k)

lemma Seen.solve (h : Seen x u) (k : Seen y v) (hy : y ≠ 0) (hz : z*y=x) :
    Seen z (u/v) := by
  have hv0 := k.ne hy
  obtain ⟨A,B,hB,hx,hu⟩ := h
  obtain ⟨P,Q,hQ,hy,hv⟩ := k
  have hp : P ≠ 0 := by
    intro he
    rw [he,map_zero] at hv
    exact mul_ne_zero hv0 (rev_ne hQ) hv
  refine ⟨A*Q,P*B,mul_ne_zero hp hB,?_,?_⟩
  · rw [Polynomial.coe_mul,Polynomial.coe_mul,← hx,← hy,← hz]
    ring
  · rw [map_mul,map_mul,← hu,← hv]
    field_simp

lemma IsRat.seen (h : IsRat x) : ∃ u, Seen x u := by
  obtain ⟨P,Q,hQ,h⟩ := h
  exact ⟨rev P / rev Q,P,Q,hQ,h,div_mul_cancel₀ _ (rev_ne hQ)⟩

lemma IsRat.mul (h : IsRat x) (k : IsRat y) : IsRat (x*y) :=
  (h.seen.choose_spec.mul k.seen.choose_spec).rat

lemma IsRat.add (h : IsRat x) (k : IsRat y) : IsRat (x+y) :=
  (h.seen.choose_spec.add k.seen.choose_spec).rat

lemma IsRat.sub (h : IsRat x) (k : IsRat y) : IsRat (x-y) :=
  (h.seen.choose_spec.sub k.seen.choose_spec).rat

lemma IsRat.pow (h : IsRat x) (n : ℕ) : IsRat (x^n) := (h.seen.choose_spec.pow n).rat

lemma IsRat.solve (h : IsRat x) (k : IsRat y) (hy : y ≠ 0) (hz : z*y=x) : IsRat z :=
  (h.seen.choose_spec.solve k.seen.choose_spec hy hz).rat

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K]

def Shape (r : PowerSeries K) (o : Bool) : Prop :=
  if o then Seen r (emb r)⁻¹ else Seen (r^2) ((emb r)^2)

lemma Shape.rat {r : PowerSeries K} {o : Bool} (h : Shape r o) : IsRat (r^2) := by
  unfold Shape at h
  split at h
  · exact (h.pow 2).rat
  · exact h.rat

lemma Shape.neg {r : PowerSeries K} (h : Shape r true) : Shape (-r) true := by
  change Seen r (emb r)⁻¹ at h
  change Seen (-r) (emb (-r))⁻¹
  simpa using Seen.zero.sub h

private lemma even_step_field {A : Type} [Field A] (j x y z : A)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (he : z * (1-x^2*y^2)^2 =
      2 * (x^2 * (1-6*j*y^2+y^4) + y^2 * (1-6*j*x^2+x^4))) :
    z * (1-(x⁻¹)^2*(y⁻¹)^2)^2 =
      2 * ((x⁻¹)^2 * (1-6*j*(y⁻¹)^2+(y⁻¹)^4) + (y⁻¹)^2 * (1-6*j*(x⁻¹)^2+(x⁻¹)^4)) := by
  field_simp
  linear_combination he

private lemma odd_step_field {A : Type} [Field A] (x y z w : A)
    (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (he : w * z * (1-x^2*y^2) = x^2-y^2) :
    w⁻¹ * (z⁻¹ * (1-x^2*(y⁻¹)^2)) = x^2-(y⁻¹)^2 := by
  field_simp
  linear_combination he

lemma Seen.solve' {a b c : PowerSeries K} {u v w : Mer K}
    (h : Seen a u) (k : Seen b v) (hb : b ≠ 0) (hc : c*b=a)
    (hw : w*v=u) : Seen c w := by
  rw [(eq_div_iff (k.ne hb)).mpr hw]
  exact h.solve k hb hc

lemma even_step {j : K} {x y z w : PowerSeries K}
    (hsx : Shape x true) (hsy : Shape y true) (hsz : Shape z false)
    (hx : x ≠ 0) (hy : y ≠ 0) (hd : 1-x^2*y^2 ≠ 0)
    (he : (w^2+z^2)*(1-x^2*y^2)^2 = 2*(x^2 * f j y + y^2 * f j x)) :
    Shape w false := by
  change Seen x (emb x)⁻¹ at hsx
  change Seen y (emb y)⁻¹ at hsy
  change Seen (z^2) ((emb z)^2) at hsz
  let hF {r : PowerSeries K} (h : Seen r (emb r)⁻¹) :=
    (Seen.one.sub (((Seen.nat 6).mul (Seen.C j)).mul (h.pow 2))).add (h.pow 4)
  have hsum : Seen (w^2+z^2) ((emb w)^2+(emb z)^2) := by
    have ha := (Seen.nat 2).mul (((hsx.pow 2).mul (hF hsy)).add ((hsy.pow 2).mul (hF hsx)))
    have hb := (Seen.one.sub ((hsx.pow 2).mul (hsy.pow 2))).pow 2
    refine ha.solve' hb (pow_ne_zero 2 hd) ?_ ?_
    · simpa [f] using he
    · have h := congrArg emb he
      simp only [f,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow] at h
      simpa using even_step_field (emb (C j)) (emb x) (emb y) _ (emb_ne hx) (emb_ne hy) h
  change Seen (w^2) ((emb w)^2)
  simpa using hsum.sub hsz

lemma odd_step {x y z w : PowerSeries K}
    (hsx : Shape x false) (hsy : Shape y true) (hsz : Shape z true)
    (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) (hd : 1-x^2*y^2 ≠ 0)
    (he : w*z*(1-x^2*y^2) = x^2-y^2) : Shape w true := by
  change Seen (x^2) ((emb x)^2) at hsx
  change Seen y (emb y)⁻¹ at hsy
  change Seen z (emb z)⁻¹ at hsz
  change Seen w (emb w)⁻¹
  have ha := hsx.sub (hsy.pow 2)
  have hb := hsz.mul (Seen.one.sub (hsx.mul (hsy.pow 2)))
  refine ha.solve' hb (mul_ne_zero hz hd) (by rwa [← mul_assoc]) ?_
  have h := congrArg emb he
  simp only [map_mul,map_pow,map_sub,map_one] at h
  exact odd_step_field (emb x) (emb y) (emb z) (emb w) (emb_ne hy) (emb_ne hz) (emb_ne hw) h

variable [CharZero K] {j : K}

lemma R_denom (l : JacLog j) (u v : K) : 1 - R l u^2 * R l v^2 ≠ 0 := by
  intro h
  simpa [R_zero] using congrArg constantCoeff h

omit [CharZero K] in
lemma R_ne {u : K} (l : JacLog j) (hu : u ≠ 0) : R l u ≠ 0 := by
  intro h
  exact hu (by rw [← R_one l u,h,map_zero])

lemma shape_shift (l : JacLog j) (u v : K) (b : Bool)
    (ha : Shape (R l u) b) (hb : Shape (R l v) true)
    (hc : Shape (R l (u-v)) (!b)) (hvn : v ≠ 0)
    (hu : b = true → u ≠ 0)
    (hup : b = false → u+v ≠ 0) (hdn : b = false → u-v ≠ 0) :
    Shape (R l (u+v)) (!b) := by
  cases b
  · exact odd_step ha hb hc (R_ne l hvn) (R_ne l (hdn rfl))
      (R_ne l (hup rfl)) (R_denom l u v) (R_prod l u v)
  · exact even_step ha hb hc (R_ne l (hu rfl)) (R_ne l hvn)
      (R_denom l u v) (R_sum l u v)

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM

section
variable {A : Type} [Field A]

private lemma cm_rev {t r j : A} (ht : t ≠ 0) (hr : r ≠ 0)
    (h : r*mQ j t = mP j t) :
    r⁻¹ * mQ j t⁻¹ = mP j t⁻¹ := by
  unfold mQ mP at h ⊢
  field_simp
  linear_combination -h

private lemma cm_rev_diff {t r j d : A} (ht : t ≠ 0) (hr : r ≠ 0)
    (h : r*mQ j t = mP j t) (hd : d*mQ j t^2 = mN j t) :
    (d*t^2/r^2)*mQ j t⁻¹^2 = mN j t⁻¹ := by
  have he : mQ j t⁻¹ = mP j t / t^7 := by
    unfold mP mQ
    field_simp
    ring
  have hn : mN j t⁻¹ = mN j t / t^12 := by
    unfold mN mP mQ mDP mDQ
    field_simp
    ring
  rw [he,hn,← h,← hd]
  field_simp

private lemma mix_field {t r j d m : A} (ht : t ≠ 0) (hr : r ≠ 0)
    (h : m^2*(j*(1-t^2*r^2))^2 = (t*d + j*r)^2*(1-6*j*t^2+t^4)) :
    m^2*(j*(1-(t⁻¹)^2*(r⁻¹)^2))^2 =
    (t⁻¹*(d*t^2/r^2) + j*r⁻¹)^2*(1-6*j*(t⁻¹)^2+(t⁻¹)^4) := by
  field_simp
  linear_combination h

end

variable {K : Type} [Field K] {j : K}

lemma mP_seen (j : K) : Seen (mP (C j) X) (mP (emb (C j)) (emb X)⁻¹) := by
  have h := Seen.poly (mP (Polynomial.C j) Polynomial.X)
  simp only [← Polynomial.coeToPowerSeries.ringHom_apply,mP,map_pow,map_mul,map_sub,map_add,
    map_ofNat,rev_X,rev_C] at h
  simpa [mP] using h

lemma mQ_seen (j : K) : Seen (mQ (C j) X) (mQ (emb (C j)) (emb X)⁻¹) := by
  have h := Seen.poly (mQ (Polynomial.C j) Polynomial.X)
  simp only [← Polynomial.coeToPowerSeries.ringHom_apply,mQ,map_pow,map_mul,map_sub,map_add,
    map_one,map_ofNat,rev_X,rev_C] at h
  simpa [mQ] using h

lemma mN_seen (j : K) : Seen (mN (C j) X) (mN (emb (C j)) (emb X)⁻¹) := by
  have h := Seen.poly (mN (Polynomial.C j) Polynomial.X)
  simp only [← Polynomial.coeToPowerSeries.ringHom_apply,mN,mQ,mP,mDP,mDQ,map_pow,map_mul,
    map_sub,map_add,map_one,map_ofNat,map_neg,rev_X,rev_C] at h
  simpa [mN,mDP,mDQ,mP,mQ] using h

variable [CharZero K]

lemma j_ne (hj : j^2 = -7) : j ≠ 0 := by
  intro h
  rw [h] at hj
  norm_num at hj

lemma shape_j (l : JacLog j) (hj : j^2 = -7) : Shape (R l j) true := by
  change Seen (R l j) (emb (R l j))⁻¹
  refine (mP_seen j).solve' (mQ_seen j) (mQ_ne j) (R_cm l hj) ?_
  apply cm_rev (emb_ne X_ne_zero) (emb_ne (R_ne l (j_ne hj)))
  simpa [mP,mQ,map_ofNat] using congrArg emb (R_cm l hj)

lemma seen_j_diff (l : JacLog j) (hj : j^2 = -7) :
    Seen (derivative K (R l j)) (emb (derivative K (R l j)) * emb X^2 / emb (R l j)^2) := by
  have hd := mDiff (R_cm l hj)
  refine (mN_seen j).solve' ((mQ_seen j).pow 2) (pow_ne_zero 2 (mQ_ne j)) hd ?_
  apply cm_rev_diff (emb_ne X_ne_zero) (emb_ne (R_ne l (j_ne hj)))
  · simpa [mP,mQ,map_ofNat] using congrArg emb (R_cm l hj)
  · simpa [mN,mDP,mDQ,mP,mQ,map_ofNat] using congrArg emb hd

lemma mix_sq (l : JacLog j) :
    R l (1+j)^2 * (C j * (1-X^2*R l j^2))^2 =
      (X*derivative K (R l j) + C j*R l j)^2 * f j X := by
  have h := R_add l 1 j
  rw [R_id] at h
  have hu := R_diff l 1
  rw [R_id,derivative_X,map_one,one_mul] at hu
  have hy : derivative K (R l j) * Y l 1 = C j * Y l j := by
    rw [R_diff]
    linear_combination -C j * Y l j * hu
  have h' : R l (1+j)*(C j*(1-X^2*R l j^2)) =
      (X*derivative K (R l j) + C j*R l j)*Y l 1 := by
    linear_combination C j*h - X*hy
  rw [← mul_pow,h',mul_pow,Y_sq,R_id]

lemma shape_mix (l : JacLog j) (hj : j^2 = -7) : Shape (R l (1+j)) false := by
  have hr : Seen (R l j) (emb (R l j))⁻¹ := shape_j l hj
  have hd := seen_j_diff l hj
  have hx := Seen.X (K:=K)
  have hc := Seen.C j
  have hf := (Seen.one.sub (((Seen.nat 6).mul hc).mul (hx.pow 2))).add (hx.pow 4)
  have ha := ((((hx.mul hd).add (hc.mul hr)).pow 2)).mul hf
  have hb := (hc.mul (Seen.one.sub ((hx.pow 2).mul (hr.pow 2)))).pow 2
  have hn : C j * (1-X^2*R l j^2) ≠ 0 := by
    apply mul_ne_zero
    · intro h
      exact j_ne hj (by simpa using congrArg constantCoeff h)
    · simpa [R_id] using R_denom l 1 j
  change Seen (R l (1+j)^2) (emb (R l (1+j))^2)
  refine ha.solve' hb (pow_ne_zero 2 hn) ?_ ?_
  · simpa [f] using mix_sq l
  · have h := congrArg emb (mix_sq l)
    simp only [f,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow] at h
    simpa using mix_field (emb_ne X_ne_zero) (emb_ne (R_ne l (j_ne hj))) h

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] [CharZero K] {j : K}

/-- Along an integer line on which the two shapes alternate, any two successive
shapes propagate both ways. Only odd lattice points have to avoid zero. -/
private theorem shape_line (l : JacLog j) (F : ℤ → K) (b : ℤ → Bool)
    (v : K) (hv : v ≠ 0) (hv' : Shape (R l v) true)
    (hf : ∀ n, F (n+1) = F n + v) (hb : ∀ n, b (n+1) = !(b n))
    (hne : ∀ n, b n = true → F n ≠ 0)
    (h0 : Shape (R l (F 0)) (b 0)) (h1 : Shape (R l (F 1)) (b 1)) (z : ℤ) :
    Shape (R l (F z)) (b z) := by
  let P (n : ℤ) := Shape (R l (F n)) (b n)
  have hn (n : ℤ) (h : P n) : P (n-1) ↔ P (n+1) := by
    have hf' : F (n-1) = F n - v := by
      apply eq_sub_iff_add_eq.mpr
      rw [← hf, sub_add_cancel]
    have hb' : b (n-1) = !(b n) := by
      have h' := hb (n-1)
      rw [sub_add_cancel] at h'
      rw [h', Bool.not_not]
    have hu : b n = false → F n + v ≠ 0 := by
      intro he
      rw [← hf]
      exact hne _ (by rw [hb, he]; rfl)
    have hd : b n = false → F n - v ≠ 0 := by
      intro he
      rw [← hf']
      exact hne _ (by rw [hb', he]; rfl)
    dsimp only [P]
    rw [hf', hf, hb', hb]
    constructor
    · exact fun hm => shape_shift l _ _ _ h hv' hm hv (hne n) hu hd
    · intro hp
      have hm : Shape (R l (-v)) true := by rw [R_neg]; exact hv'.neg
      have hs := shape_shift l (F n) (-v) (b n) h hm
        (by rw [sub_neg_eq_add]; exact hp) (neg_ne_zero.mpr hv) (hne n)
        (by rw [← sub_eq_add_neg]; exact hd) (by rw [sub_neg_eq_add]; exact hu)
      rwa [← sub_eq_add_neg] at hs
  have h : P z ∧ P (z+1) := by
    refine Int.inductionOn' z 0 ⟨h0,h1⟩ ?_ ?_
    · intro n _ ih
      exact ⟨ih.2, (hn (n+1) ih.2).mp (by rw [add_sub_cancel_right]; exact ih.1)⟩
    · intro n _ ih
      exact ⟨(hn n ih.1).mpr ih.2, by rw [sub_add_cancel]; exact ih.1⟩
  exact h.1

private theorem lattice_odd_ne (hj : j^2 = -7) (x y : ℤ)
    (h : decide ((x+y)%2=1) = true) : (x:K) + y*j ≠ 0 := by
  intro hx
  have he : (x:K)^2 + 7*(y:K)^2 = 0 := by
    linear_combination ((x:K)-y*j) * hx + (y:K)^2 * hj
  have hi : x^2 + 7*y^2 = (0:ℤ) := by exact_mod_cast he
  have hx0 : x = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg y])
  have hy0 : y = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x])
  simp [hx0,hy0] at h

private theorem shape_origin (l : JacLog j) : Shape (R l 0) false := by
  have hz : (0 : PowerSeries K) = R l 0 := R_uniq l _ _ (by simp) (by simp) (by simp)
  rw [← hz]
  change Seen ((0:PowerSeries K)^2) ((emb 0)^2)
  simpa only [map_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using Seen.zero (K:=K)

theorem shape_all (l : JacLog j) (hj : j^2 = -7) (h1 : Shape (R l 1) true)
    (hj1 : Shape (R l j) true) (hmix : Shape (R l (1+j)) false) (x y : ℤ) :
    Shape (R l ((x:K)+y*j)) (decide ((x+y)%2=1)) := by
  have hnj : j ≠ 0 := by
    intro hz
    rw [hz] at hj
    norm_num at hj
  have horizontal (n : ℤ)
      (ha : Shape (R l (n*j)) (decide ((0+n)%2=1)))
      (hb : Shape (R l (1+n*j)) (decide ((1+n)%2=1))) :
      Shape (R l ((x:K)+n*j)) (decide ((x+n)%2=1)) := by
    apply shape_line l (fun a => (a:K)+n*j) (fun a => decide ((a+n)%2=1)) 1
      one_ne_zero h1 _ _ (fun a => lattice_odd_ne hj a n) _ _ x
    · intro a; push_cast; ring
    · intro a; rw [Bool.eq_iff_iff]; simp; omega
    · simpa only [Int.cast_zero, zero_add] using ha
    · simpa only [Int.cast_one] using hb
  apply shape_line l (fun a => (x:K)+a*j) (fun a => decide ((x+a)%2=1)) j
    hnj hj1 _ _ (fun a => lattice_odd_ne hj x a) _ _ y
  · intro a; push_cast; ring
  · intro a; rw [Bool.eq_iff_iff]; simp; omega
  · exact horizontal 0 (by simpa using shape_origin l) (by simpa using h1)
  · exact horizontal 1 (by simpa using hj1) (by simpa using hmix)

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM

namespace HeightTools
open Polynomial
variable {K : Type} [Field K]

/- If C clears the denominators of xy and x+y, the product of the
   denominators in lowest terms divides C, even when they overlap. -/
private lemma left_div {a b c d z : K[X]} (hab : IsCoprime a b) (hcd : IsCoprime c d)
    (hp : b ∣ a*c*z) (hs : b ∣ (a*d+b*c)*z) : b ∣ z := by
  have hc : b ∣ c*z := hab.symm.dvd_of_dvd_mul_left (by rwa [← mul_assoc])
  have hd : b ∣ d*z := by
    apply hab.symm.dvd_of_dvd_mul_left
    rw [← mul_assoc]
    rw [add_mul] at hs
    exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp hs
  obtain ⟨u,v,h⟩ := hcd
  have he : z = u*(c*z) + v*(d*z) := by
    rw [← mul_assoc, ← mul_assoc, ← add_mul, h, one_mul]
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right hd _)

private lemma denom_div {a b c d z A B : K[X]}
    (hab : IsCoprime a b) (hcd : IsCoprime c d) (hb : b ≠ 0)
    (hp : a*c*z = b*d*A) (hs : (a*d+b*c)*z = b*d*B) : b*d ∣ z := by
  obtain ⟨w,hw⟩ := left_div (z:=z) hab hcd
    (by rw [hp]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    (by rw [hs]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hp' : c*a*w = d*A := by
    apply mul_left_cancel₀ hb
    rw [hw] at hp
    linear_combination hp
  have hs' : (c*b+d*a)*w = d*B := by
    apply mul_left_cancel₀ hb
    rw [hw] at hs
    linear_combination hs
  obtain ⟨r,hr⟩ := left_div (z:=w) hcd hab ⟨A,hp'⟩ ⟨B,hs'⟩
  exact ⟨r, by rw [hw, hr, mul_assoc]⟩

private lemma lower_degree {k r : K[X]} (hk : k ≠ 0) :
    r.natDegree ≤ (r*k).natDegree := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [natDegree_mul hr hk]
    omega

private lemma projective_degrees {a b c d : K[X]} {N : ℕ}
    (hb : b ≠ 0) (hd : d ≠ 0)
    (hp : (a*c).natDegree ≤ N) (hs : (a*d+b*c).natDegree ≤ N)
    (hz : (b*d).natDegree ≤ N) :
    max a.natDegree b.natDegree + max c.natDegree d.natDegree ≤ N := by
  rw [natDegree_mul hb hd] at hz
  by_cases hx : b.natDegree < a.natDegree
  · have ha : a ≠ 0 := by intro h; simp [h] at hx
    by_cases hy : d.natDegree < c.natDegree
    · have hc : c ≠ 0 := by intro h; simp [h] at hy
      rw [natDegree_mul ha hc] at hp
      omega
    · have hlt : (b*c).natDegree < (a*d).natDegree := by
        rw [natDegree_mul ha hd]
        exact natDegree_mul_le.trans_lt (by omega)
      rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_mul ha hd] at hs
      omega
  · by_cases hy : d.natDegree < c.natDegree
    · have hc : c ≠ 0 := by intro h; simp [h] at hy
      have hlt : (a*d).natDegree < (b*c).natDegree := by
        rw [natDegree_mul hb hc]
        exact natDegree_mul_le.trans_lt (by omega)
      rw [natDegree_add_eq_right_of_natDegree_lt hlt, natDegree_mul hb hc] at hs
      omega
    · omega

private lemma pair_bound {a b c d z A B : K[X]} {N : ℕ}
    (hab : IsCoprime a b) (hcd : IsCoprime c d) (hb : b ≠ 0) (hd : d ≠ 0)
    (hz : z ≠ 0) (hp : a*c*z = b*d*A) (hs : (a*d+b*c)*z = b*d*B)
    (hA : A.natDegree ≤ N) (hB : B.natDegree ≤ N) (hZ : z.natDegree ≤ N) :
    max a.natDegree b.natDegree + max c.natDegree d.natDegree ≤ N := by
  obtain ⟨k,hk⟩ := denom_div hab hcd hb hp hs
  have hk0 : k ≠ 0 := by intro h; simp [hk, h] at hz
  have h₁ : a*c*k = A := by
    apply mul_left_cancel₀ (mul_ne_zero hb hd)
    rw [hk] at hp
    linear_combination hp
  have h₂ : (a*d+b*c)*k = B := by
    apply mul_left_cancel₀ (mul_ne_zero hb hd)
    rw [hk] at hs
    linear_combination hs
  refine projective_degrees hb hd (le_trans (lower_degree hk0) ?_)
    (le_trans (lower_degree hk0) ?_) (le_trans (lower_degree hk0) ?_)
  · rwa [h₁]
  · rwa [h₂]
  · rwa [← hk]

end HeightTools
open HeightTools
variable {K : Type} [Field K]

theorem IsRat.frac {w : PowerSeries K} (hw : IsRat w) : Nonempty (Frac w) := by
  obtain ⟨a,b,hb,he⟩ := hw
  classical
  let g := EuclideanDomain.gcd a b
  obtain ⟨x,y,hg⟩ : ∃ x y, g = a*x + b*y :=
    ⟨_,_,EuclideanDomain.gcd_eq_gcd_ab a b⟩
  obtain ⟨a',ha'⟩ : g ∣ a := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b',hb'⟩ : g ∣ b := EuclideanDomain.gcd_dvd_right a b
  have h0 : g ≠ 0 := by intro h; exact hb (by rw [hb',h,zero_mul])
  have hb0 : b' ≠ 0 := by intro h; exact hb (by rw [hb',h,mul_zero])
  refine ⟨⟨a', b', hb0, ⟨x,y,?_⟩, ?_⟩⟩
  · apply mul_left_cancel₀ h0
    rw [ha', hb'] at hg
    linear_combination -hg
  · have hg' : (g : PowerSeries K) ≠ 0 := mt Polynomial.coe_eq_zero_iff.mp h0
    apply mul_left_cancel₀ hg'
    rw [mul_left_comm, ← Polynomial.coe_mul, ← Polynomial.coe_mul,
      ← hb', ← ha', he]

private lemma frac_le {w : PowerSeries K} (f : Frac w)
    {A B : Polynomial K} (hb : B ≠ 0) (he : w * (B : PowerSeries K) = A) :
    max f.P.natDegree f.Q.natDegree ≤ max A.natDegree B.natDegree := by
  have h : f.P*B = f.Q*A := by
    apply Polynomial.coe_injective K
    rw [Polynomial.coe_mul, Polynomial.coe_mul, ← f.heq, ← he]
    ring
  obtain ⟨k,hk⟩ := f.hcop.symm.dvd_of_dvd_mul_left (show f.Q ∣ f.P*B by
    rw [h]; exact dvd_mul_right _ _)
  have hk0 : k ≠ 0 := by intro e; exact hb (by rw [hk, e, mul_zero])
  have hp : A = f.P*k := by
    apply mul_left_cancel₀ f.hQ
    rw [← h, hk, mul_left_comm]
  rw [hp, hk]
  exact max_le_max (lower_degree hk0) (lower_degree hk0)

theorem ht_eq {w : PowerSeries K} (h : Frac w) : ht w = max h.P.natDegree h.Q.natDegree := by
  rw [ht, dif_pos (show Nonempty (Frac w) from ⟨h⟩)]
  let g := (show Nonempty (Frac w) from ⟨h⟩).some
  exact le_antisymm (frac_le g h.hQ h.heq) (frac_le h g.hQ g.heq)

theorem ht_rep_le {w : PowerSeries K} (hw : IsRat w)
    {A B : Polynomial K} (hb : B ≠ 0) (he : w * (B : PowerSeries K) = A) :
    ht w ≤ max A.natDegree B.natDegree := by
  rw [ht_eq hw.frac.some]
  exact frac_le _ hb he

namespace HeightTools
open Polynomial

private lemma pair_height {x y : PowerSeries K} (fx : Frac x) (fy : Frac y)
    (A B z : K[X]) {N : ℕ} (hz : (z : PowerSeries K) ≠ 0)
    (hp : x*y*(z : PowerSeries K) = A) (hs : (x+y)*(z : PowerSeries K) = B)
    (hA : A.natDegree ≤ N) (hB : B.natDegree ≤ N) (hZ : z.natDegree ≤ N) :
    ht x + ht y ≤ N := by
  rw [ht_eq fx, ht_eq fy]
  refine pair_bound fx.hcop fy.hcop fx.hQ fy.hQ
    (show z ≠ 0 by intro h; simp [h] at hz) ?_ ?_ hA hB hZ
  · apply Polynomial.coe_injective K
    simp only [Polynomial.coe_mul, ← fx.heq, ← fy.heq, ← hp]
    ring
  · apply Polynomial.coe_injective K
    simp only [Polynomial.coe_mul, Polynomial.coe_add, ← fx.heq, ← fy.heq, ← hs]
    ring

private def form (j : K) (a b : K[X]) : K[X] :=
  b^2 - Polynomial.C (6*j)*(a*b) + a^2

private lemma form_deg {a b : K[X]} {m : ℕ} (j : K)
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) :
    (form j a b).natDegree ≤ 2*m := by
  unfold form
  refine (natDegree_add_le _ _).trans (max_le ?_ (natDegree_pow_le_of_le _ ha))
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le_of_le _ hb) ?_)
  rw [two_mul]
  exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le ha hb)

private lemma form_coe {u : PowerSeries K} (j : K) (f : Frac u) :
    (form j f.P f.Q : PowerSeries K) =
      (1 - 6 * PowerSeries.C j * u + u^2)*(f.Q : PowerSeries K)^2 := by
  simp only [form, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_pow, ← f.heq]
  rw [map_mul, map_ofNat]
  ring

private lemma sub_sq_deg {a b c d : K[X]} {m n : ℕ}
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m)
    (hc : c.natDegree ≤ n) (hd : d.natDegree ≤ n) :
    ((a*c-b*d)^2).natDegree ≤ 2*m + 2*n := by
  rw [← mul_add]
  exact natDegree_pow_le_of_le _ ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le_of_le ha hc) (natDegree_mul_le_of_le hb hd)))

private lemma mixed_deg {a b c d : K[X]} {m n : ℕ} (j : K)
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m)
    (hc : c.natDegree ≤ n) (hd : d.natDegree ≤ n) :
    (a*b*form j c d).natDegree ≤ 2*m + 2*n := by
  apply natDegree_mul_le_of_le _ (form_deg j hc hd)
  rw [two_mul]
  exact natDegree_mul_le_of_le ha hb

end HeightTools

theorem ht_add {x y u v : PowerSeries K} (j : K)
    (hx : IsRat x) (hy : IsRat y) (hu : IsRat u) (hv : IsRat v) (hn : 1 - u*v ≠ 0)
    (hprod : x*y*(1-u*v)^2=(u-v)^2)
    (hsum : (x+y)*(1-u*v)^2 = 2*(u*(1-6*C j*v+v^2)+v*(1-6*C j*u+u^2))) :
    ht x + ht y ≤ 2 * ht u + 2 * ht v := by
  obtain ⟨l⟩ := hu.frac
  obtain ⟨r⟩ := hv.frac
  let z := (l.Q*r.Q-l.P*r.P)^2
  let A := (l.P*r.Q-l.Q*r.P)^2
  let B := Polynomial.C (2:K) * (l.P*l.Q*form j r.P r.Q + r.P*r.Q*form j l.P l.Q)
  let t := (l.Q : PowerSeries K)^2 * (r.Q : PowerSeries K)^2
  have hz : (z : PowerSeries K) = (1-u*v)^2*t := by
    simp only [z, t, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_mul,
      ← l.heq, ← r.heq]
    ring
  have hA : (A : PowerSeries K) = (u-v)^2*t := by
    simp only [A, t, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_mul,
      ← l.heq, ← r.heq]
    ring
  have hB : (B : PowerSeries K) =
      2*(u*(1-6*C j*v+v^2)+v*(1-6*C j*u+u^2))*t := by
    simp only [B, t, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_C,
      form_coe j l, form_coe j r, ← l.heq, ← r.heq]
    rw [map_ofNat]
    ring
  have ht0 : t ≠ 0 := mul_ne_zero
    (pow_ne_zero 2 (mt Polynomial.coe_eq_zero_iff.mp l.hQ))
    (pow_ne_zero 2 (mt Polynomial.coe_eq_zero_iff.mp r.hQ))
  have hlp : l.P.natDegree ≤ ht u := by rw [ht_eq l]; exact le_max_left _ _
  have hlq : l.Q.natDegree ≤ ht u := by rw [ht_eq l]; exact le_max_right _ _
  have hrp : r.P.natDegree ≤ ht v := by rw [ht_eq r]; exact le_max_left _ _
  have hrq : r.Q.natDegree ≤ ht v := by rw [ht_eq r]; exact le_max_right _ _
  refine pair_height hx.frac.some hy.frac.some A B z ?_ ?_ ?_
    (sub_sq_deg hlp hlq hrq hrp) ?_ (sub_sq_deg hlq hlp hrq hrp)
  · rw [hz]
    exact mul_ne_zero (pow_ne_zero 2 hn) ht0
  · rw [hA, hz, ← mul_assoc, hprod]
  · rw [hB, hz, ← mul_assoc, hsum]
  · refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_add_le _ _).trans (max_le (mixed_deg j hlp hlq hrp hrq) ?_))
    rw [add_comm]
    exact mixed_deg j hrp hrq hlp hlq

variable {j : K}
namespace HeightTools
open Polynomial

/- The norm of the quadratic factor controls both coprimality and
   possible cancellation at the highest degree. -/
private lemma form_norm (hj : j^2 = -7) (a b : K[X]) :
    form j a b * form (-j) a b =
      Polynomial.C (256:K)*(a*b)^2 + (b^2-a^2)^2 := by
  have hj' : (Polynomial.C j)^2 = -7 := by
    rw [← map_pow, hj, map_neg, map_ofNat]
  simp only [form, map_mul, map_neg, map_ofNat]
  linear_combination (-36*a^2*b^2)*hj'

variable [CharZero K]

private lemma dup_coprime {a b : K[X]} (hj : j^2 = -7) (hab : IsCoprime a b) :
    IsCoprime (Polynomial.C (4:K)*(a*b*form j a b)) ((b^2-a^2)^2) := by
  have hc : IsCoprime (a*b) (b^2-a^2) := by
    apply IsCoprime.mul_left
    · rw [sq a, IsCoprime.sub_mul_left_right_iff]
      exact hab.pow_right
    · rw [sq b, IsCoprime.mul_sub_left_right_iff]
      exact hab.symm.pow_right
  have h4 := (isUnit_iff_ne_zero.mpr (by norm_num : (4:K) ≠ 0)).map Polynomial.C
  have h256 := (isUnit_iff_ne_zero.mpr (by norm_num : (256:K) ≠ 0)).map Polynomial.C
  rw [isCoprime_mul_unit_left_left h4]
  refine hc.pow_right.mul_left ?_
  have hu : IsCoprime (Polynomial.C (256:K)*(a*b)^2) ((b^2-a^2)^2) := by
    rw [isCoprime_mul_unit_left_left h256]
    exact hc.pow
  have hq : IsCoprime (form j a b * form (-j) a b) ((b^2-a^2)^2) := by
    rw [form_norm hj]
    simpa only [mul_one] using hu.add_mul_left_left 1
  exact hq.of_mul_left_left

private lemma dup_degree (hj : j^2 = -7) (a b : K[X]) :
    4 * max a.natDegree b.natDegree ≤
      max (Polynomial.C (4:K)*(a*b*form j a b)).natDegree ((b^2-a^2)^2).natDegree := by
  let m := max a.natDegree b.natDegree
  by_cases h : 4*m ≤ ((b^2-a^2)^2).natDegree
  · exact le_max_of_le_right h
  apply le_max_of_le_left
  have hdeg : a.natDegree = b.natDegree := by
    rw [natDegree_pow] at h
    rcases lt_trichotomy a.natDegree b.natDegree with hlt|he|hgt
    · have hlt' : (a^2).natDegree < (b^2).natDegree := by
        rw [natDegree_pow, natDegree_pow]; omega
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt', natDegree_pow] at h
      omega
    · exact he
    · have hgt' : (b^2).natDegree < (a^2).natDegree := by
        rw [natDegree_pow, natDegree_pow]; omega
      rw [natDegree_sub_eq_right_of_natDegree_lt hgt', natDegree_pow] at h
      omega
  have ha : a ≠ 0 := by intro he; rw [he,natDegree_zero] at hdeg; subst a; simp [m,hdeg.symm] at h
  have hb : b ≠ 0 := by intro he; rw [he,natDegree_zero] at hdeg; subst b; simp [m,hdeg] at h
  have hab : (a*b).natDegree = 2*m := by rw [natDegree_mul ha hb]; omega
  have ht : (Polynomial.C (256:K)*(a*b)^2).natDegree = 4*m := by
    rw [natDegree_C_mul (by norm_num : (256:K) ≠ 0), natDegree_pow, hab]; omega
  have hf : 2*m ≤ (form j a b).natDegree := by
    have hn : (form j a b * form (-j) a b).natDegree = 4*m := by
      rw [form_norm hj, natDegree_add_eq_left_of_natDegree_lt (by omega), ht]
    have hf' : (form (-j) a b).natDegree ≤ 2*m :=
      form_deg (-j) (le_max_left _ _) (le_max_right _ _)
    have hle := natDegree_mul_le (p := form j a b) (q := form (-j) a b)
    omega
  have hq : form j a b ≠ 0 := by intro he; rw [he, natDegree_zero] at hf; omega
  rw [natDegree_C_mul (by norm_num : (4:K) ≠ 0),
    natDegree_mul (mul_ne_zero ha hb) hq, hab]
  omega

end HeightTools

variable [CharZero K]

theorem ht_dup {x u : PowerSeries K} (hj : j^2 = -7) (hx : IsRat x) (hu : IsRat u)
    (hn : 1 - u^2 ≠ 0) (he : x*(1-u^2)^2 = 4*u*(1-6*C j*u+u^2)) :
    ht x = 4 * ht u := by
  apply le_antisymm
  · have hz : IsRat (0 : PowerSeries K) := ⟨0,1,one_ne_zero,by simp⟩
    have h := ht_add j hx hz hu hu (by rwa [← sq])
      (by simp) (by rw [← sq, add_zero, he]; ring)
    omega
  · obtain ⟨r⟩ := hu.frac
    let z := (r.Q^2-r.P^2)^2
    let A := Polynomial.C (4:K)*(r.P*r.Q*form j r.P r.Q)
    have hz : (z : PowerSeries K) = (1-u^2)^2*(r.Q : PowerSeries K)^4 := by
      simp only [z, Polynomial.coe_pow, Polynomial.coe_sub, ← r.heq]
      ring
    have hz0 : z ≠ 0 := by
      have h : (z : PowerSeries K) ≠ 0 := by
        rw [hz]
        exact mul_ne_zero (pow_ne_zero 2 hn)
          (pow_ne_zero 4 (mt Polynomial.coe_eq_zero_iff.mp r.hQ))
      exact mt Polynomial.coe_eq_zero_iff.mpr h
    have hA : x * (z : PowerSeries K) = A := by
      rw [hz, ← mul_assoc, he]
      simp only [A, Polynomial.coe_mul, Polynomial.coe_C, form_coe j r, ← r.heq]
      rw [map_ofNat]
      ring
    let g : Frac x := ⟨A,z,hz0,dup_coprime hj r.hcop,hA⟩
    rw [ht_eq g, ht_eq r]
    exact dup_degree hj r.P r.Q


end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM

variable {K : Type} [Field K]

theorem ht_sq {w : PowerSeries K} (hw : IsRat w) : ht (w^2) = 2 * ht w := by
  obtain ⟨f⟩ := hw.frac
  have he : w^2 * (↑(f.Q^2) : PowerSeries K) = ↑(f.P^2) := by
    rw [Polynomial.coe_pow, Polynomial.coe_pow, ← mul_pow, f.heq]
  let g : Frac (w^2) := ⟨f.P^2, f.Q^2, pow_ne_zero _ f.hQ, f.hcop.pow, he⟩
  rw [ht_eq g, ht_eq f]
  change max (f.P^2).natDegree (f.Q^2).natDegree = _
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow]
  omega

theorem ht_one : ht ((X : PowerSeries K)^2) = 2 := by
  have he : (X : PowerSeries K) * (↑(1 : Polynomial K) : PowerSeries K) = ↑(Polynomial.X : Polynomial K) := by
    simp
  let f : Frac (X : PowerSeries K) := ⟨Polynomial.X, 1, one_ne_zero, isCoprime_one_right, he⟩
  rw [ht_sq (show IsRat (X : PowerSeries K) from ⟨_,_,one_ne_zero,he⟩), ht_eq f]
  simp [f]

namespace HeightTools
open Polynomial

/- The numerator and denominator use the same homogeneous cubic in
   reversed order. Only their degrees are needed here. -/
private def cubic (j : K) (a b : K[X]) : K[X] :=
  b^3 - Polynomial.C (5*j)*(a*b^2) - Polynomial.C (21:K)*(a^2*b) + Polynomial.C j*a^3

private lemma cubic_deg {a b : K[X]} {m : ℕ} (j : K)
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) :
    (cubic j a b).natDegree ≤ 3*m := by
  unfold cubic
  refine (natDegree_add_le _ _).trans (max_le ?_
    ((natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le _ ha)))
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (natDegree_sub_le _ _).trans (max_le (natDegree_pow_le_of_le _ hb) ?_)
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_mul_le_of_le ha (natDegree_pow_le_of_le 2 hb)).trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans
      ((natDegree_mul_le_of_le (natDegree_pow_le_of_le 2 ha) hb).trans (by omega))

private lemma degree_seven {a b : K[X]} {m : ℕ} (j : K)
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) :
    (b * cubic j a b ^ 2).natDegree ≤ 7*m :=
  (natDegree_mul_le_of_le hb (natDegree_pow_le_of_le 2 (cubic_deg j ha hb))).trans (by omega)

end HeightTools

theorem ht_cm {u v : PowerSeries K} (hu : IsRat u) (hv : IsRat v) (j : K)
    (hne : 1 - 5*C j*u - 21*u^2 + C j*u^3 ≠ 0)
    (he : v * (1 - 5*C j*u - 21*u^2 + C j*u^3)^2 =
      u * (C j - 21*u - 5*C j*u^2 + u^3)^2) :
    ht v ≤ 7 * ht u := by
  obtain ⟨f⟩ := hu.frac
  let A := f.P * HeightTools.cubic j f.Q f.P ^ 2
  let B := f.Q * HeightTools.cubic j f.P f.Q ^ 2
  have hP : (HeightTools.cubic j f.Q f.P : PowerSeries K) =
      (C j - 21*u - 5*C j*u^2 + u^3)*(f.Q : PowerSeries K)^3 := by
    simp only [HeightTools.cubic, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, ← f.heq]
    simp only [map_mul, map_ofNat]
    ring
  have hQ : (HeightTools.cubic j f.P f.Q : PowerSeries K) =
      (1 - 5*C j*u - 21*u^2 + C j*u^3)*(f.Q : PowerSeries K)^3 := by
    simp only [HeightTools.cubic, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, ← f.heq]
    simp only [map_mul, map_ofNat]
    ring
  have hB : B ≠ 0 := by
    refine mul_ne_zero f.hQ (pow_ne_zero _ ?_)
    apply mt Polynomial.coe_eq_zero_iff.mpr
    rw [hQ]
    exact mul_ne_zero hne (pow_ne_zero _ (mt Polynomial.coe_eq_zero_iff.mp f.hQ))
  have hv' : v * (B : PowerSeries K) = A := by
    simp only [A, B, Polynomial.coe_mul, Polynomial.coe_pow, hP, hQ, ← f.heq]
    linear_combination (f.Q : PowerSeries K)^7 * he
  rw [ht_eq f]
  exact (ht_rep_le hv hB hv').trans (max_le
    (HeightTools.degree_seven j (le_max_right _ _) (le_max_left _ _))
    (HeightTools.degree_seven j (le_max_left _ _) (le_max_right _ _)))

/- A function on the integers with constant second difference is
   determined by the values at 0 and 1. -/
private lemma second_diff (u : ℤ → ℤ) (c : ℤ)
    (hd : ∀ n, u (n+1) + u (n-1) = 2*u n + 2*c) (x : ℤ) :
    u x = u 0 + x*(u 1-u 0-c) + x^2*c := by
  let v := fun n : ℤ => u 0 + n*(u 1-u 0-c) + n^2*c
  have hv (n : ℤ) : v (n+1) + v (n-1) = 2*v n + 2*c := by
    unfold v
    ring
  have h (n : ℤ) : u n = v n ∧ u (n+1) = v (n+1) := by
    induction n using Int.induction_on with
    | zero =>
      constructor
      · simp [v]
      · simp [v]; ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hu := hd ((n:ℤ)+1)
      have hw := hv ((n:ℤ)+1)
      rw [add_sub_cancel_right] at hu hw
      omega
    | pred n ih =>
      rw [sub_add_cancel]
      refine ⟨?_,ih.1⟩
      have hu := hd (-(n:ℤ))
      have hw := hv (-(n:ℤ))
      omega
  exact (h x).1

private lemma quadratic_lattice (H : ℤ → ℤ → ℤ)
    (h1 : H 1 0 = 2) (h0 : H 0 0 = 0)
    (hpar : ∀ x y z w, H (x+z) (y+w) + H (x-z) (y-w) = 2*H x y + 2*H z w)
    (hcm : ∀ x y, H (-7*y) x ≤ 7*H x y) (x y : ℤ) :
    H x y = 2*(x^2+7*y^2) := by
  have row (a b : ℤ) :
      H a b = H 0 b + a*(H 1 b - H 0 b - 2) + a^2*2 := by
    refine second_diff (fun n => H n b) 2 ?_ a
    intro n
    simpa only [add_zero, sub_zero, h1] using hpar n b 1 0
  have col (a b : ℤ) :
      H a b = H a 0 + b*(H a 1 - H a 0 - H 0 1) + b^2*H 0 1 := by
    refine second_diff (H a) (H 0 1) ?_ b
    intro n
    simpa only [add_zero, sub_zero] using hpar a n 0 1
  have formula (a b : ℤ) :
      H a b = 2*a^2 + H 0 1*b^2 + (H 1 1 - 2 - H 0 1)*a*b := by
    rw [row, col 0 b, col 1 b, h0, h1]
    ring
  have h01 : H 0 1 = 14 := by
    have hu := hcm 1 0
    have hl := hcm 0 1
    rw [mul_zero, h1] at hu
    rw [formula (-7*1) 0] at hl
    linarith
  have h11 : H 1 1 = 16 := by
    have hu := hcm 1 1
    have hl := hcm 1 (-1)
    rw [formula (-7*1) 1, h01] at hu
    rw [formula (-7*(-1)) 1, formula 1 (-1), h01] at hl
    linarith
  rw [formula, h01, h11]
  ring

theorem ht_lattice (j : K) (hj : j^2 = -7) (h : K → ℕ)
    (h1 : h 1 = 2) (h0 : h 0 = 0)
    (hpar : ∀ x y : ℤ, ∀ z w : ℤ,
      h ((x+y*j)+(z+w*j)) + h ((x+y*j)-(z+w*j)) =
      2*h (x+y*j) + 2*h (z+w*j))
    (hcm : ∀ x y : ℤ, h (j*(x+y*j)) ≤ 7*h (x+y*j))
    (x y : ℤ) : (h (x+y*j):ℤ) = 2*(x^2+7*y^2) := by
  let H := fun a b : ℤ => (h (a+b*j):ℤ)
  refine quadratic_lattice H ?_ ?_ ?_ ?_ x y
  · simp [H, h1]
  · simp [H, h0]
  · intro a b c d
    unfold H
    push_cast
    rw [show (a:K)+c+((b:K)+d)*j = (a+b*j)+(c+d*j) by ring,
      show (a:K)-c+((b:K)-d)*j = (a+b*j)-(c+d*j) by ring]
    exact_mod_cast hpar a b c d
  · intro a b
    unfold H
    push_cast
    rw [show -7*(b:K)+a*j = j*(a+b*j) by linear_combination -(b:K)*hj]
    exact_mod_cast hcm a b


end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] [CharZero K] {j : K}

private lemma ht_R_zero (l : JacLog j) : R l 0 = 0 := by
  symm
  exact R_uniq l 0 0 (by simp) (by simp) (by simp)

private lemma ht_R_denom (l : JacLog j) (u v : K) :
    1 - R l u^2 * R l v^2 ≠ 0 := by
  intro h
  simpa [R_zero] using congrArg constantCoeff h

private lemma ht_R_upper (l : JacLog j) (u v : K)
    (hu : IsRat (R l u^2)) (hv : IsRat (R l v^2))
    (hp : IsRat (R l (u+v)^2)) (hm : IsRat (R l (u-v)^2)) :
    ht (R l (u+v)^2) + ht (R l (u-v)^2) ≤ 2*ht (R l u^2) + 2*ht (R l v^2) := by
  apply ht_add j hp hm hu hv (ht_R_denom l u v)
  · rw [← mul_pow, ← mul_pow, R_prod]
  · have h := R_sum l u v
    unfold f at h
    linear_combination h

private lemma ht_R_double (l : JacLog j) (hj : j^2 = -7) (u : K)
    (hu : IsRat (R l u^2)) (hd : IsRat (R l (u+u)^2)) :
    ht (R l (u+u)^2) = 4*ht (R l u^2) := by
  apply ht_dup hj hd hu
  · simpa only [sq] using ht_R_denom l u u
  · have h := R_sum l u u
    rw [sub_self, ht_R_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    unfold f at h
    linear_combination h

private lemma ht_R_par (l : JacLog j) (hj : j^2 = -7) (u v : K)
    (hu : IsRat (R l u^2)) (hv : IsRat (R l v^2))
    (hp : IsRat (R l (u+v)^2)) (hm : IsRat (R l (u-v)^2))
    (huu : IsRat (R l (u+u)^2)) (hvv : IsRat (R l (v+v)^2)) :
    ht (R l (u+v)^2) + ht (R l (u-v)^2) = 2*ht (R l u^2) + 2*ht (R l v^2) := by
  apply le_antisymm (ht_R_upper l u v hu hv hp hm)
  have e₁ : (u+v)+(u-v) = u+u := by ring
  have e₂ : (u+v)-(u-v) = v+v := by ring
  have h := ht_R_upper l (u+v) (u-v) hp hm (by rw [e₁]; exact huu) (by rw [e₂]; exact hvv)
  rw [e₁, e₂, ht_R_double l hj u hu huu, ht_R_double l hj v hv hvv] at h
  omega

private lemma ht_R_cm (l : JacLog j) (hj : j^2 = -7) (u : K)
    (hu : IsRat (R l u^2)) (hv : IsRat (R l (j*u)^2)) :
    ht (R l (j*u)^2) ≤ 7*ht (R l u^2) := by
  apply ht_cm hu hv j
  · intro h
    simpa [R_zero] using congrArg constantCoeff h
  · rw [← mul_pow, ← mul_pow]
    apply congrArg (fun w : PowerSeries K => w^2)
    have h := R_cm_mul l hj u
    unfold mP mQ at h
    linear_combination h

theorem CM_height (l : JacLog j) (hj : j^2 = -7)
    (hr : ∀ x y : ℤ, IsRat (R l ((x:K)+y*j)^2)) (x y : ℤ) :
    (ht (R l ((x:K)+y*j)^2) : ℤ) = 2*(x^2+7*y^2) := by
  let L := fun a b : ℤ => (a:K)+b*j
  have e₁ (a b c d : ℤ) : L a b + L c d = L (a+c) (b+d) := by
    unfold L
    push_cast
    ring
  have e₂ (a b c d : ℤ) : L a b - L c d = L (a-c) (b-d) := by
    unfold L
    push_cast
    ring
  have e₃ (a b : ℤ) : j*L a b = L (-7*b) a := by
    unfold L
    push_cast
    linear_combination (b:K)*hj
  refine ht_lattice j hj (fun z => ht (R l z^2)) ?_ ?_ ?_ ?_ x y
  · rw [R_id]
    exact ht_one
  · rw [ht_R_zero, zero_pow (by decide : 2 ≠ 0)]
    let f : Frac (0 : PowerSeries K) := ⟨0,1,one_ne_zero,isCoprime_one_right,by simp⟩
    rw [ht_eq f]
    simp [f]
  · intro a b c d
    refine ht_R_par l hj (L a b) (L c d) (hr a b) (hr c d) ?_ ?_ ?_ ?_
    · rw [e₁]; exact hr _ _
    · rw [e₂]; exact hr _ _
    · rw [e₁]; exact hr _ _
    · rw [e₁]; exact hr _ _
  · intro a b
    apply ht_R_cm l hj (L a b) (hr a b)
    rw [e₃]
    exact hr _ _

end JacCM
end

noncomputable section
open PowerSeries

namespace JacCM

variable {p : ℕ} [Fact p.Prime]

/-- Choose the lift of the square root with the prescribed sign at p. -/
theorem split_root (hp2 : p ≠ 2) (hp7 : p ≠ 7) (x y : ℤ)
    (h : (p:ℤ) = x^2 + 7*y^2) :
    ∃ j : ℚ_[p], j^2 = -7 ∧ ‖(x:ℚ_[p]) + y*j‖ = ‖(p:ℚ_[p])‖ ∧ ‖(x:ℚ_[p]) - y*j‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have hx : x ≠ 0 := by
    intro hx
    have hd : 7 ∣ p := by
      have : (7:ℤ) ∣ (p:ℤ) := ⟨y^2, by simp [h, hx]⟩
      exact_mod_cast this
    rcases hp.eq_one_or_self_of_dvd _ hd with h1 | he
    · omega
    · exact hp7 he.symm
  have hnx : ¬ (p:ℤ) ∣ x := by
    intro hd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.natCast_dvd.mp hd)
    have hsq : x.natAbs^2 ≤ p := by
      have : (x.natAbs:ℤ)^2 ≤ (p:ℤ) := by
        rw [Int.natCast_natAbs, sq_abs]
        nlinarith [sq_nonneg y]
      exact_mod_cast this
    nlinarith
  have hy : (y:ℚ_[p]) ≠ 0 := by
    have hy' : y ≠ 0 := by
      intro hy
      have hd : (p:ℤ) ∣ x^2 := by rw [h, hy]; simp
      have hpr : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      exact hnx (hpr.dvd_of_dvd_pow hd)
    exact_mod_cast hy'
  have hxu : ‖(x : ℚ_[p])‖ = 1 :=
    le_antisymm (Padic.norm_int_le_one x)
      (le_of_not_gt (fun hlt => hnx (Padic.norm_intCast_lt_one_iff.mp hlt)))
  have h2 : ‖(2:ℚ_[p])‖ = 1 := by
    have : ‖((2:ℕ):ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp3))
    simpa using this
  let F : Polynomial ℤ_[p] := Polynomial.X^2 + Polynomial.C (7*(y:ℤ_[p])^2)
  have heval (a : ℤ_[p]) : Polynomial.aeval a F = a^2 + 7*(y:ℤ_[p])^2 := by
    simp [F]
  have hder : ‖Polynomial.aeval (x:ℤ_[p]) F.derivative‖ = 1 := by
    have hd : Polynomial.aeval (x:ℤ_[p]) F.derivative = 2*(x:ℤ_[p]) := by
      unfold F
      rw [Polynomial.derivative_add, Polynomial.derivative_C, add_zero]
      simp
      ring_nf
      simp
    rw [hd, PadicInt.norm_def]
    change ‖(2:ℚ_[p]) * (x:ℚ_[p])‖ = 1
    rw [norm_mul, h2, hxu, one_mul]
  have hh : ‖Polynomial.aeval (x:ℤ_[p]) F‖ < ‖Polynomial.aeval (x:ℤ_[p]) F.derivative‖^2 := by
    have he : (p:ℤ_[p]) = (x:ℤ_[p])^2 + 7*(y:ℤ_[p])^2 := by exact_mod_cast h
    rw [heval, ← he, hder, one_pow, PadicInt.norm_def, PadicInt.coe_natCast]
    exact Padic.norm_p_lt_one
  obtain ⟨a, ha, hd, -⟩ := hensels_lemma hh
  rw [heval] at ha
  rw [hder, PadicInt.norm_def] at hd
  have ha' : (a:ℚ_[p])^2 + 7*(y:ℚ_[p])^2 = 0 := by
    exact congrArg (fun t : ℤ_[p] => (t:ℚ_[p])) ha
  let j : ℚ_[p] := -(a:ℚ_[p]) / y
  have hyj : (y:ℚ_[p]) * j = -(a:ℚ_[p]) := mul_div_cancel₀ _ hy
  have hj : j^2 = -7 := by
    dsimp [j]
    rw [div_pow, neg_sq, div_eq_iff (pow_ne_zero _ hy)]
    linear_combination ha'
  have hb : ‖(x:ℚ_[p]) - y*j‖ = 1 := by
    have hu : ‖(2:ℚ_[p]) * x‖ = 1 := by rw [norm_mul, h2, hxu, one_mul]
    refine (Padic.norm_eq_of_norm_sub_lt_right ?_).trans hu
    rw [hyj, hu, show (x:ℚ_[p]) - -a - 2*x = (a:ℚ_[p]) - x by ring]
    exact hd
  have hprod : ((x:ℚ_[p]) + y*j) * ((x:ℚ_[p]) - y*j) = p := by
    have hh' : (p:ℚ_[p]) = (x:ℚ_[p])^2 + 7*(y:ℚ_[p])^2 := by exact_mod_cast h
    rw [hh', ← sq_sub_sq, mul_pow, hj]
    ring
  refine ⟨j, hj, ?_, hb⟩
  simpa only [norm_mul, hb, mul_one] using congrArg norm hprod


/-- In a product of at least two series with zero constant term, every
contributing index is strictly below the requested degree. -/
private theorem pow_small {w : PowerSeries ℚ_[p]} (hw : w.constantCoeff = 0)
    {k n : ℕ} (hk : 2 ≤ k) (h : ∀ i < n, ‖w.coeff i‖ ≤ ‖(p:ℚ_[p])‖) :
    ‖(w^k).coeff n‖ ≤ ‖(p:ℚ_[p])‖^k := by
  rw [coeff_pow]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro u hu
  have hsum := (Finset.mem_finsuppAntidiag.mp hu).1
  by_cases hz : ∃ i ∈ Finset.range k, u i = 0
  · obtain ⟨i, hi, he⟩ := hz
    rw [Finset.prod_eq_zero hi (by rw [he, coeff_zero_eq_constantCoeff, hw]), norm_zero]
    positivity
  push Not at hz
  rw [norm_prod]
  have hc : ‖(p:ℚ_[p])‖^k = ∏ _i ∈ Finset.range k, ‖(p:ℚ_[p])‖ := by simp
  rw [hc]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro i hi
  apply h
  have he : ((Finset.range k).erase i).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hi, Finset.card_range]
    omega)
  have hpos : 0 < ∑ j ∈ (Finset.range k).erase i, u j :=
    Finset.sum_pos (fun j hj => Nat.pos_of_ne_zero (hz j (Finset.mem_erase.mp hj).2)) he
  rw [← Finset.sum_erase_add _ _ hi] at hsum
  omega

private theorem log_small {L : PowerSeries ℚ_[p]}
    (hint : ∀ i : ℕ, ‖(i:ℚ_[p]) * L.coeff i‖ ≤ 1)
    {i : ℕ} (h0 : 0 < i) (h : i < p) : ‖L.coeff i‖ ≤ 1 := by
  have hu : ‖(i:ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h0 h))
  simpa only [norm_mul, hu, one_mul] using hint i

/-- All terms except the linear term of L(w) contribute at most p⁻².
At k = p one factor of p is lost to the logarithm's denominator. -/
private theorem log_tail {w L : PowerSeries ℚ_[p]} (hw : w.constantCoeff = 0)
    (hl : L.coeff 1 = 1) (hp : 3 ≤ p)
    (hint : ∀ i : ℕ, ‖(i:ℚ_[p]) * L.coeff i‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (h : ∀ i < n, ‖w.coeff i‖ ≤ ‖(p:ℚ_[p])‖) :
    ‖PowerSeries.coeff n (L.subst w) - w.coeff n‖ ≤ ‖(p:ℚ_[p])‖^2 := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hw), finsum_eq_sum_of_support_subset _
    (s := Finset.range (n + 1)) ?_]
  · have h1 : 1 ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have hsum := Finset.sum_erase_eq_sub
      (f := fun k => L.coeff k • (w^k).coeff n) h1
    rw [hl, one_smul, pow_one] at hsum
    rw [← hsum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
    intro k hk
    obtain ⟨hk1, hkn⟩ := Finset.mem_erase.mp hk
    rw [Finset.mem_range] at hkn
    by_cases hk0 : k = 0
    · simp only [hk0, pow_zero, coeff_one, if_neg hn.ne', smul_zero, norm_zero]
      positivity
    have hk : 2 ≤ k := by omega
    have hpow := pow_small hw hk h
    have hnrm : ‖(p:ℚ_[p])‖ ≤ 1 := Padic.norm_p_lt_one.le
    rw [smul_eq_mul, norm_mul]
    by_cases hkp : k = p
    · subst k
      have h3 := hpow.trans (pow_le_pow_of_le_one (norm_nonneg _) hnrm hp)
      calc
        _ ≤ ‖L.coeff p‖ * ‖(p:ℚ_[p])‖^3 :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = ‖(p:ℚ_[p]) * L.coeff p‖ * ‖(p:ℚ_[p])‖^2 := by rw [norm_mul]; ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) (hint p)
    · exact (mul_le_of_le_one_left (norm_nonneg _)
        (log_small hint (by omega : 0 < k) (by omega))).trans
          (hpow.trans (pow_le_pow_of_le_one (norm_nonneg _) hnrm hk))
  · intro k hsupport
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! hlt
    have ho : (n : ENat) < (w^k).order :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : n < k))
        (le_order_pow_of_constantCoeff_eq_zero k hw)
    exact hsupport (by simp only [coeff_of_lt_order n ho, smul_zero])

private theorem padic_sub_bound {u v : ℚ_[p]} {c : ℝ} (hu : ‖u‖ ≤ c) (hv : ‖v‖ ≤ c) :
    ‖u-v‖ ≤ c := by
  rw [sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le hu (by rwa [norm_neg]))

private theorem low_coeff {w L : PowerSeries ℚ_[p]} {a : ℚ_[p]}
    (hw : w.constantCoeff = 0) (hl : L.coeff 1 = 1) (hp : 3 ≤ p)
    (hint : ∀ i : ℕ, ‖(i:ℚ_[p]) * L.coeff i‖ ≤ 1)
    (hsub : L.subst w = C a * L) (ha : ‖a‖ = ‖(p:ℚ_[p])‖) :
    ∀ i < p, ‖w.coeff i‖ ≤ ‖(p:ℚ_[p])‖ := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hip
    rcases eq_zero_or_pos i with rfl | hi
    · rw [coeff_zero_eq_constantCoeff, hw, norm_zero]
      exact norm_nonneg _
    have he := log_tail hw hl hp hint hi hip.le (fun d hd => ih d hd (hd.trans hip))
    rw [hsub, coeff_C_mul] at he
    have hu : ‖a * L.coeff i‖ ≤ ‖(p:ℚ_[p])‖ := by
      rw [norm_mul, ha]
      exact mul_le_of_le_one_right (norm_nonneg _) (log_small hint hi hip)
    have hl' : ‖(p:ℚ_[p])‖^2 ≤ ‖(p:ℚ_[p])‖ := by
      rw [sq]
      exact mul_le_of_le_one_right (norm_nonneg _) Padic.norm_p_lt_one.le
    simpa only [sub_sub_cancel] using padic_sub_bound hu (he.trans hl')


/-- The reciprocal symmetry forces every nonconstant coefficient of the
denominator through degree p to be small compared with its constant term. -/
private theorem reciprocal_estimate {w : PowerSeries ℚ_[p]}
    (P Q : Polynomial ℚ_[p]) (ε : ℚ_[p]) (he : ε^2 = 1)
    (hQ : Q.coeff 0 ≠ 0) (hrev : ∀ i ≤ p, Q.coeff i = ε * P.coeff (p-i))
    (hr : w * (Q : PowerSeries ℚ_[p]) = (P : PowerSeries ℚ_[p]))
    (hw : ∀ i < p, ‖w.coeff i‖ ≤ ‖(p:ℚ_[p])‖) :
    ‖w.coeff p - ε‖ ≤ ‖(p:ℚ_[p])‖^2 := by
  have hc (n : ℕ) : P.coeff n =
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal n, w.coeff z.1 * Q.coeff z.2 := by
    rw [← Polynomial.coeff_coe P, ← hr, coeff_mul]
    simp only [Polynomial.coeff_coe]
  have hu : ‖ε‖ = 1 := by
    have h := congrArg norm he
    rw [norm_pow, norm_one] at h
    nlinarith [norm_nonneg ε]
  have h0 : 0 ∈ Finset.range (p+1) := Finset.mem_range.mpr (by omega)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun i => ‖Q.coeff i‖) ⟨0, h0⟩
  have hpos : 0 < ‖Q.coeff 0‖ := norm_pos_iff.mpr hQ
  have hsmall (i : ℕ) (hi : 0 < i) (hip : i ≤ p) :
      ‖Q.coeff i‖ ≤ ‖(p:ℚ_[p])‖ * ‖Q.coeff m‖ := by
    rw [hrev i hip, norm_mul, hu, one_mul, hc]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
    intro z hz
    have hz' := Finset.HasAntidiagonal.mem_antidiagonal.mp hz
    rw [norm_mul]
    exact mul_le_mul (hw _ (by omega)) (hmax _ (Finset.mem_range.mpr (by omega)))
      (norm_nonneg _) (norm_nonneg _)
  have hm0 : m = 0 := by
    by_contra hne
    have hpos' : 0 < ‖Q.coeff m‖ := lt_of_lt_of_le hpos (hmax 0 h0)
    have hs := hsmall m (by omega) (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
    exact (not_lt_of_ge hs) (mul_lt_of_lt_one_left hpos' Padic.norm_p_lt_one)
  subst m
  have hq0 : ε * Q.coeff 0 = P.coeff p := by
    rw [hrev 0 (Nat.zero_le _), Nat.sub_zero, ← mul_assoc, ← sq, he, one_mul]
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [← norm_mul, sub_mul, hq0, norm_sub_rev, hc]
  have hp0 : (p, 0) ∈ Finset.HasAntidiagonal.antidiagonal p :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)
  rw [← Finset.sum_erase_eq_sub (f := fun z => w.coeff z.1 * Q.coeff z.2) hp0]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro z hz
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hz
  have hz' := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
  have hpos' : 0 < z.2 := by
    by_contra! h
    exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
  rw [norm_mul, sq, mul_assoc]
  exact mul_le_mul (hw _ (by omega)) (hsmall _ hpos' (by omega))
    (norm_nonneg _) (norm_nonneg _)

theorem local_estimate {j : ℚ_[p]} (l : JacLog j) (hp2 : p ≠ 2)
    (x y : ℤ) (h : (p:ℤ) = x^2 + 7*y^2) (hj : j^2 = -7)
    (hπ : ‖(x:ℚ_[p]) + y*j‖ = ‖(p:ℚ_[p])‖) (hβ : ‖(x:ℚ_[p]) - y*j‖ = 1)
    (hint : ∀ i : ℕ, ‖(i:ℚ_[p]) * l.L.coeff i‖ ≤ 1)
    (P Q : Polynomial ℚ_[p]) (ε : ℚ_[p]) (he : ε^2 = 1)
    (hQ : Q.coeff 0 ≠ 0) (hrev : ∀ i ≤ p, Q.coeff i = ε * P.coeff (p-i))
    (hr : R l ((x:ℚ_[p]) + y*j) * (Q : PowerSeries ℚ_[p]) = (P : PowerSeries ℚ_[p]))
    (hrl : l.L.subst (R l ((x:ℚ_[p]) + y*j)) = C ((x:ℚ_[p]) + y*j) * l.L)
    (hr0 : (R l ((x:ℚ_[p]) + y*j)).constantCoeff = 0) :
    ‖((p:ℚ_[p]) * l.L.coeff p)^2 - (4*(x:ℚ_[p])^2-2*(p:ℚ_[p]))‖ ≤ ‖(p:ℚ_[p])‖^2 := by
  let a : ℚ_[p] := x + y*j
  let b : ℚ_[p] := x - y*j
  have hp : 3 ≤ p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp2.symm
  have hab : b * a = p := by
    have h' : (p:ℚ_[p]) = (x:ℚ_[p])^2 + 7*(y:ℚ_[p])^2 := by exact_mod_cast h
    dsimp only [a, b]
    rw [mul_comm, ← sq_sub_sq, mul_pow, hj, h']
    ring
  have hsq : 4*(x:ℚ_[p])^2 - 2*(p:ℚ_[p]) = b^2 + a^2 := by
    rw [← hab]
    dsimp only [a, b]
    ring
  have hlow := low_coeff hr0 l.one hp hint hrl hπ
  have hlog := log_tail hr0 l.one hp hint (by omega : 0 < p) le_rfl hlow
  rw [hrl, coeff_C_mul] at hlog
  have hright := reciprocal_estimate P Q ε he hQ hrev hr hlow
  have hnear : ‖a * l.L.coeff p - ε‖ ≤ ‖(p:ℚ_[p])‖^2 := by
    have hsum := (Padic.nonarchimedean _ _).trans (max_le hlog hright)
    simpa only [sub_add_sub_cancel] using hsum
  have hbe : ‖(p:ℚ_[p]) * l.L.coeff p - b*ε‖ ≤ ‖(p:ℚ_[p])‖^2 := by
    have hmul : ‖b * (a*l.L.coeff p - ε)‖ ≤ ‖(p:ℚ_[p])‖^2 := by
      rw [norm_mul, show ‖b‖ = 1 from hβ, one_mul]
      exact hnear
    rwa [mul_sub, ← mul_assoc, hab] at hmul
  have he1 : ‖ε‖ = 1 := by
    have h' := congrArg norm he
    rw [norm_pow, norm_one] at h'
    nlinarith [norm_nonneg ε]
  have hplus : ‖(p:ℚ_[p]) * l.L.coeff p + b*ε‖ ≤ 1 := by
    apply (Padic.nonarchimedean _ _).trans
    refine max_le (hint p) ?_
    rw [norm_mul, show ‖b‖ = 1 from hβ, he1, one_mul]
  rw [hsq, ← sub_sub]
  apply padic_sub_bound
  · have hd : ‖((p:ℚ_[p])*l.L.coeff p)^2 - (b*ε)^2‖ ≤ ‖(p:ℚ_[p])‖^2 := by
      rw [sq_sub_sq, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hplus).trans hbe
    rwa [mul_pow b ε, he, mul_one] at hd
  · rw [norm_pow, show ‖a‖ = ‖(p:ℚ_[p])‖ from hπ]

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {p : ℕ} [Fact p.Prime]

theorem log_integral {j : ℚ_[p]} (hp2 : p ≠ 2) (hj : j^2 = -7) (l : JacLog j)
    (ho : ∀ m : ℕ, ((2*m+1:ℕ):ℚ_[p])*l.L.coeff (2*m+1) = CentralSquare.D m ((3*j-1)/2))
    (he : ∀ m : ℕ, l.L.coeff (2*m) = 0) :
    ∀ i : ℕ, ‖(i:ℚ_[p])*l.L.coeff i‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hnat (n : ℕ) : ‖(n:ℚ_[p])‖ ≤ 1 := by
    simpa only [Int.cast_natCast] using Padic.norm_int_le_one (p := p) (n : ℤ)
  have h2 : ‖(2:ℚ_[p])‖ = 1 := by
    have : ‖((2:ℕ):ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide)
        (lt_of_le_of_ne hp.two_le hp2.symm)))
    simpa using this
  have hunit : ‖j‖ ≤ 1 := by
    have h7 : ‖(7:ℚ_[p])‖ ≤ 1 := by simpa using hnat 7
    have hsq : ‖j‖^2 ≤ 1 := by rwa [← norm_pow, hj, norm_neg]
    nlinarith
  have hcoeff : ‖(3*j-1)/2‖ ≤ 1 := by
    rw [norm_div, h2, div_one, sub_eq_add_neg]
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_mul, norm_neg, norm_one]
    exact max_le (mul_le_one₀ (by simpa using hnat 3) (norm_nonneg _) hunit) le_rfl
  intro i
  obtain ⟨m, hmi⟩ : ∃ m, i = 2*m ∨ i = 2*m+1 := ⟨i/2, by omega⟩
  rcases hmi with h | h
  · rw [h, he, mul_zero, norm_zero]
    exact zero_le_one
  rw [h, ho, CentralSquare.D]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_
  intro k _
  rw [norm_mul, norm_mul, norm_pow]
  exact mul_le_one₀ (mul_le_one₀ (hnat _) (norm_nonneg _) (hnat _))
    (by positivity) (pow_le_one₀ (norm_nonneg _) hcoeff)

theorem norm_dvd {a b : ℤ} (h : ‖(a:ℚ_[p]) - b‖ ≤ ‖(p:ℚ_[p])‖^2) :
    a ≡ b [ZMOD (p:ℤ)^2] := by
  rw [Int.modEq_iff_dvd, ← Padic.norm_int_le_pow_iff_dvd, ← Padic.norm_p_pow,
    norm_pow, Int.cast_sub, norm_sub_rev]
  exact h

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM

/-- Reciprocal symmetry in the fraction field determines the reversed
denominator of a reduced fraction, up to a scalar of square one. -/
theorem extract {K : Type} [Field K] {w : PowerSeries K} (D : Frac w) (p : ℕ)
    (h : max D.P.natDegree D.Q.natDegree = p) (hw : w.constantCoeff = 0) (hn : w ≠ 0)
    (hm : Seen w (emb w)⁻¹) :
    D.Q.coeff 0 ≠ 0 ∧ ∃ ε : K, ε^2 = 1 ∧ ∀ i ≤ p, D.Q.coeff i = ε * D.P.coeff (p-i) := by
  constructor
  · have hp : D.P.coeff 0 = 0 := by
      rw [← Polynomial.coeff_coe, coeff_zero_eq_constantCoeff, ← D.heq, map_mul, hw, zero_mul]
    intro hq
    rw [Polynomial.coeff_zero_eq_eval_zero] at hp hq
    obtain ⟨a,b,hc⟩ := D.hcop
    have hc' := congrArg (Polynomial.eval 0) hc
    simp [hp,hq] at hc'
  have hP : D.P ≠ 0 := by
    intro he
    have hz := D.heq
    rw [he, Polynomial.coe_zero] at hz
    exact mul_ne_zero hn (mt Polynomial.coe_eq_zero_iff.mp D.hQ) hz
  have hrev : emb w * rev D.P = rev D.Q := by
    rw [← hm.ext D.heq, mul_inv_cancel_left₀ (emb_ne hn)]
  have hp : D.P.natDegree ≤ p := (le_max_left _ _).trans h.le
  have hq : D.Q.natDegree ≤ p := (le_max_right _ _).trans h.le
  have hprod : D.P * D.P.reflect p = D.Q * D.Q.reflect p := by
    apply Polynomial.coe_injective K
    apply emb_inj
    rw [Polynomial.coe_mul, Polynomial.coe_mul, map_mul, map_mul, ← rev_mul_pow D.P hp,
      ← rev_mul_pow D.Q hq, ← D.heq, map_mul, ← hrev]
    ring
  obtain ⟨A, hA⟩ : D.P ∣ D.Q.reflect p :=
    D.hcop.dvd_of_dvd_mul_left ⟨_, hprod.symm⟩
  have hB : D.P.reflect p = D.Q * A := by
    apply mul_left_cancel₀ hP
    rw [hprod, hA]
    ring
  have hAn : A ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hA
    apply D.hQ
    simpa only [Polynomial.reflect_reflect, Polynomial.reflect_zero] using
      congrArg (Polynomial.reflect p) hA
  have hd : A.natDegree = 0 := by
    have hp' : (D.P.reflect p).natDegree ≤ p :=
      Polynomial.natDegree_reflect_le.trans (max_le le_rfl hp)
    have hq' : (D.Q.reflect p).natDegree ≤ p :=
      Polynomial.natDegree_reflect_le.trans (max_le le_rfl hq)
    rw [hB, Polynomial.natDegree_mul D.hQ hAn] at hp'
    rw [hA, Polynomial.natDegree_mul hP hAn] at hq'
    omega
  let ε : K := A.coeff 0
  have ha : A = Polynomial.C ε := Polynomial.eq_C_of_natDegree_eq_zero hd
  rw [ha, mul_comm] at hA hB
  have hr : D.Q = Polynomial.C ε * D.P.reflect p := by
    have hr' := congrArg (Polynomial.reflect p) hA
    rwa [Polynomial.reflect_reflect, Polynomial.reflect_C_mul] at hr'
  refine ⟨ε, ?_, ?_⟩
  · apply Polynomial.C_injective (R := K)
    apply mul_right_cancel₀ D.hQ
    rw [map_pow, map_one, one_mul, sq, mul_assoc, ← hB]
    exact hr.symm
  · intro i hi
    rw [hr, Polynomial.coeff_C_mul, Polynomial.coeff_reflect, Polynomial.revAt_le hi]

end JacCM
end

open Finset
namespace SunAlt
variable {R : Type*} [CommRing R]

def B (R : Type*) [CommRing R] (r n : ℕ) : R := (-1)^n * (n.choose r:R)^2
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
  rw [mul_left_comm, ← mul_pow, choose_step n r, mul_pow]
  ring

lemma B_next (r n : ℕ) :
    (((n:R)+1)-r)^2 * B R r (n+1) = -((n:R)+1)^2 * B R r n := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.add_one_mul_choose_eq n r)
  push_cast at h
  rw [mul_comm _ ((r:R)+1), choose_step (n+1) r,Nat.cast_add_one] at h
  unfold B
  rw [pow_succ (-1:R) n, mul_left_comm, ← mul_pow, ← h]
  ring

lemma sweep (p r : ℕ) (hz : (p:R)^2=0) (f : R → R) :
    ∑ n ∈ range p, ((((n:R)+1)^2*f (n+1) + ((n:R)-r)^2*f n)*B R r n) = 0 := by
  let F := fun n : ℕ => ((n:R)-r)^2 * B R r n * f n
  have he (n : ℕ) :
      (((n:R)+1)^2*f (n+1) + ((n:R)-r)^2*f n)*B R r n = -(F (n+1)-F n) := by
    dsimp only [F]
    rw [Nat.cast_add_one, B_next]
    ring
  have h0 : F 0 = 0 := by
    unfold F B
    cases r <;> simp
  have hp : F p = 0 := by
    cases p with
    | zero => exact h0
    | succ p =>
      unfold F
      rw [Nat.cast_add_one, B_next]
      rw [Nat.cast_add_one] at hz
      rw [hz]
      ring
  simp only [he, sum_neg_distrib, sum_range_sub,h0,hp,sub_zero,neg_zero]

def f (r x : R) := 2*x^2 - 6*x*r - 8*x + 5*r^2 + 13*r + 8

lemma telescope (r n : ℕ) :
    (((n:R)+1)^2*f (r:R) (n+1) + ((n:R)-r)^2*f (r:R) n)*B R r n =
    ((r:R)+1)^2*(r+2)*(4*(r+2)*B R (r+2) n + (r+1)*B R r n) := by
  have e := B_step (R:=R) (r+1) n
  rw [Nat.cast_add_one] at e
  unfold f
  linear_combination -4*((r:R)+1)^2*e - 4*((n:R)-r-1)^2*B_step (R:=R) r n

lemma unit_p {p : ℕ} (hp : p.Prime) (hz : (p:R)^2=0) {n : ℕ} (hl : 0 < n) (hu : n < p) :
    IsUnit (n:R) := by
  have h := ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hl hu)).symm.pow_right 2).cast
    (R:=R)
  rwa [Nat.cast_pow,hz,isCoprime_zero_right] at h

lemma recur (p r : ℕ) (hp : p.Prime) (hz : (p:R)^2=0) (hr : r+2 < p) :
    4*((r:R)+2)*T R p (r+2) + (r+1)*T R p r = 0 := by
  have hu := unit_p hp hz (show 0 < r+1 by omega) (by omega)
  have hv := unit_p hp hz (show 0 < r+2 by omega) hr
  push_cast at hu hv
  apply ((hu.pow 2).mul hv).mul_left_cancel
  rw [mul_zero,← sweep p r hz (f r)]
  simp only [T,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun n _ => (telescope r n).symm

end SunAlt
namespace SunAlt
variable {R : Type*} [CommRing R]

lemma h00 (m : ℕ) : T R (2*m+1) 0 = 1 := by
  induction m with
  | zero => simp [T,B]
  | succ m ih =>
    rw [T,show 2*(m+1)+1 = 2*m+1+1+1 by omega,sum_range_succ,sum_range_succ, ← T,ih]
    simp only [B,Nat.choose_zero_right,Nat.cast_one,one_pow, mul_one]
    rw [pow_succ (-1:R) (2*m+1)]
    ring

lemma step2 (k : ℕ) :
    ((k:R)+1) * (Nat.centralBinom (k+1):R) = 2*(2*k+1) * (Nat.centralBinom k:R) := by
  have h := congrArg (Nat.cast : ℕ → R) (Nat.succ_mul_centralBinom_succ k)
  push_cast at h
  rw [h]

lemma even_col (p m k : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^2=0) (hk : k ≤ m) :
    (-16:R)^k * T R p (2*k) = (Nat.centralBinom k:R) := by
  induction k with
  | zero => simp [hm,h00]
  | succ k ih =>
    have recu := recur p (2*k) hp hz (by omega)
    have hu := unit_p hp hz (show 0 < k+1 by omega) (by omega)
    push_cast at hu recu
    apply hu.mul_left_cancel
    rw [show 2*(k+1)=2*k+2 by omega,pow_succ]
    linear_combination -2*(-16:R)^k*recu + 2*(2*(k:R)+1)*ih (by omega) - step2 (R:=R) k

lemma product (n k : ℕ) :
    (n.choose k:R)^2 * ((n-k).choose k:R)^2 =
    (n.choose (2*k):R)^2 * (Nat.centralBinom k:R)^2 := by
  have h := Nat.choose_mul (n:=n) (k:=2*k) (s:=k) (by omega)
  rw [show 2*k-k=k by omega] at h
  rw [← mul_pow, ← mul_pow, ← Nat.cast_mul, ← Nat.cast_mul, ← h]
  rfl

lemma alt_split (p m : ℕ) (hm : p=2*m+1) (u : ℕ → R) :
    (∑ n ∈ range p, u n * (-1)^n * (OeisA179537.a n:R)) =
    ∑ k ∈ range (m+1), ((-16:R)^k * (Nat.centralBinom k:R)^2) *
      ∑ n ∈ range p, u n * B R (2*k) n := by
  simp only [OeisA179537.a, Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_ofNat, Int.cast_natCast, mul_sum]
  rw [sum_comm (s:=range (m+1))]
  apply sum_congr rfl
  intro n hn
  rw [mem_range] at hn
  let g := fun k => (-16:R)^k * (Nat.centralBinom k:R)^2 * (u n * B R (2*k) n)
  trans ∑ k ∈ range (n+1), g k
  · apply sum_congr rfl
    intro k _
    dsimp only [g,B]
    rw [product]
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

theorem unweighted (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^2=0) :
    (∑ n ∈ range p, (-1:R)^n * (OeisA179537.a n:R)) =
    ∑ k ∈ range (m+1), (Nat.centralBinom k:R)^3 := by
  have hd := alt_split p m hm (fun _ => (1:R))
  simp only [one_mul] at hd
  rw [hd]
  apply sum_congr rfl
  intro k hk
  change _ * T R p (2*k) = _
  linear_combination (Nat.centralBinom k:R)^2*even_col p m k hp hm hz (by rw [mem_range] at hk; omega)

end SunAlt
namespace CentralSquare

variable {R : Type*} [CommRing R]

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

end CentralSquare

noncomputable section
open PowerSeries Finset CentralSquare
namespace JacCM

lemma eval_eq {K : Type} [Field K] [CharZero K] (j : K) (hj : j^2 = -7) (m : ℕ) :
    ((E m (-16:ℤ) : ℤ):K) = D m ((3*j-1)/2)^2 := by
  have h : ((3*j-1)/2) * (1+(3*j-1)/2) = -16 := by linear_combination (9/4)*hj
  rw [clausen,h]
  simp [E]

lemma congr_sum {p m : ℕ} (hp : p.Prime) (hm : p = 2*m+1) :
    (∑ n ∈ range p, (-1:ℤ)^n * OeisA179537.a n) ≡ E m (-16:ℤ) [ZMOD (p:ℤ)^2] := by
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sum,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_mul]
  rw [SunAlt.unweighted p m hp hm (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))]
  unfold E
  push_cast
  apply sum_congr rfl
  intro k hk
  have h₀ := central_pair p m hp hm
    (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)) k (by rw [mem_range] at hk; omega)
  have he : (-1 : ZMod (p^2))^k * (-1)^k = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  rw [Nat.centralBinom_eq_two_mul_choose,neg_pow]
  linear_combination -(-1:ZMod (p^2))^k*((2*k).choose k:ZMod (p^2))*h₀ -
    ((2*k).choose k:ZMod (p^2))^3*he

lemma congr_E {p m : ℕ} [Fact p.Prime] (hm : p = 2*m+1)
    {j : ℚ_[p]} (hj : j^2 = -7) (l : JacLog j)
    (ho : ∀ i : ℕ, ((2*i+1:ℕ):ℚ_[p])*l.L.coeff (2*i+1) = D i ((3*j-1)/2))
    (x : ℤ) (hb : ‖((p:ℚ_[p]) * l.L.coeff p)^2 - (4*(x:ℚ_[p])^2-2*(p:ℚ_[p]))‖ ≤
      ‖(p:ℚ_[p])‖^2) :
    E m (-16:ℤ) ≡ 4*x^2-2*(p:ℤ) [ZMOD (p:ℤ)^2] := by
  have hd : (p:ℚ_[p])*l.L.coeff p = D m ((3*j-1)/2) := by
    simpa only [← hm] using ho m
  apply norm_dvd
  rw [eval_eq j hj, ← hd]
  push_cast
  exact hb

end JacCM
end

noncomputable section
open Finset PowerSeries
namespace JacCM

lemma split_odd {p : ℕ} (x y : ℤ) (h : (p:ℤ) = x^2 + 7*y^2) : p ≠ 2 := by
  intro hp
  subst p
  norm_num at h
  have hy : y = 0 := by
    by_contra hy
    have hyy : 1 ≤ y^2 := by nlinarith [sq_pos_of_ne_zero hy]
    nlinarith
  subst y
  have hx : -2 < x ∧ x < 2 := by constructor <;> nlinarith
  obtain ⟨hx,hx'⟩ := hx
  interval_cases x <;> norm_num at h

lemma split_parity {p m : ℕ} (x y : ℤ) (h : (p:ℤ) = x^2 + 7*y^2)
    (hm : p = 2*m+1) : decide ((x+y)%2 = 1) = true := by
  have hs (t : ℤ) : t^2%2 = t%2 := by
    rw [sq, Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one t with hh|hh <;> rw [hh] <;> decide
  have hx := hs x
  have hy := hs y
  apply decide_eq_true
  omega

lemma split_estimate {p m : ℕ} [hp : Fact p.Prime] (hp7 : p ≠ 7) (x y : ℤ)
    (h : (p:ℤ) = x^2 + 7*y^2) (hm : p = 2*m+1) :
    CentralSquare.E m (-16:ℤ) ≡ 4*x^2-2*(p:ℤ) [ZMOD (p:ℤ)^2] := by
  have hp2 := split_odd x y h
  obtain ⟨j,hj,hπ,hβ⟩ := split_root hp2 hp7 x y h
  obtain ⟨l,ho,he⟩ := mk_log j
  have hs := shape_all l hj (by rw [R_id]; exact Seen.X) (shape_j l hj) (shape_mix l hj)
  have hr : ∀ a b : ℤ, IsRat (R l ((a:ℚ_[p])+b*j)^2) := fun a b => (hs a b).rat
  have ht := CM_height l hj hr x y
  have hxy := hs x y
  rw [split_parity x y h hm] at hxy
  change Seen (R l ((x:ℚ_[p])+y*j)) (emb (R l ((x:ℚ_[p])+y*j)))⁻¹ at hxy
  obtain ⟨D⟩ := hxy.rat.frac
  have hh : max D.P.natDegree D.Q.natDegree = p := by
    rw [← h,ht_sq hxy.rat,ht_eq D] at ht
    omega
  have hn : (x:ℚ_[p])+y*j ≠ 0 := by
    intro hx
    rw [hx,norm_zero] at hπ
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:ℚ_[p]) ≠ 0) (norm_eq_zero.mp hπ.symm)
  obtain ⟨hQ,ε,hε,hrev⟩ := extract D p hh (R_zero l _) (R_ne l hn) hxy
  have hu := log_integral hp2 hj l ho he
  have hcomp := local_estimate l hp2 x y h hj hπ hβ hu D.P D.Q ε hε hQ hrev D.heq
    (R_eq l _) (R_zero l _)
  exact congr_E hm hj l ho x hcomp

end JacCM
end

namespace OpenProblemsAttempt
open OeisA179537 Finset

theorem solution (p : ℕ) [hp : Fact p.Prime] (hp7 : p ≠ 7)
    (_h_leg : letI : Fact (Nat.Prime 7) := ⟨by decide⟩; legendreSym 7 p = 1)
    (x y : ℤ) (h_sq : (p : ℤ) = x ^ 2 + 7 * y ^ 2) :
    (∑ k ∈ range p, (-1 : ℤ) ^ k * a k) ≡
      4 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  obtain ⟨m,hm⟩ := hp.out.odd_of_ne_two (JacCM.split_odd x y h_sq)
  exact (JacCM.congr_sum hp.out hm).trans (JacCM.split_estimate hp7 x y h_sq hm)

end OpenProblemsAttempt

