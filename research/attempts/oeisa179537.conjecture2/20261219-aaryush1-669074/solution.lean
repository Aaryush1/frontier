import FormalConjectures.OEIS.«179537»

/-!
# A179537, second conjecture of Zhi-Wei Sun

For each r let T(r) be the alternating sum of squared binomial
coefficients n choose r over 0 ≤ n < p. A quadratic telescoper yields
4(r+2) T(r+2) = −(r+1) T(r) modulo p². The even columns convert the
target sum to a sum of cubed central binomial coefficients. A finite
Clausen identity and the Landen transformation at a nonsplit quadratic
point finish the proof.

Developed independently. An earlier proof was reported in
google-deepmind/formal-conjectures PR 8673.
-/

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

end CentralSquare
namespace CentralSquare

lemma cubic_vanish (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (h7 : p%7=3 ∨ p%7=5 ∨ p%7=6) :
    (∑ k ∈ range (m+1), (Nat.centralBinom k:ZMod (p^2))^3) = 0 := by
  have h := lift_E_zero (@clausen) p m (base_zero (@nonsplit) p m hp hm h7)
  refine Eq.trans ?_ h
  unfold E
  apply sum_congr rfl
  intro k hk
  have h₀ := central_pair p m hp hm
    (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)) k (by rw [mem_range] at hk; omega)
  have he : (-1 : ZMod (p^2))^k * (-1)^k = 1 := by
    rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  rw [Nat.centralBinom_eq_two_mul_choose,neg_pow]
  linear_combination -(-1:ZMod (p^2))^k*((2*k).choose k:ZMod (p^2))*h₀ -
    ((2*k).choose k:ZMod (p^2))^3*he

end CentralSquare

namespace OpenProblemsAttempt
open OeisA179537

theorem solution (p : ℕ) [hp : Fact p.Prime] (_hp7 : p ≠ 7)
    (h_leg : letI : Fact (Nat.Prime 7) := ⟨by decide⟩; legendreSym 7 p = -1) :
    (∑ k ∈ range p, (-1 : ℤ) ^ k * a k) ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h : legendreSym 7 p = -1 := h_leg
  have hv := legendreSym.eq_pow 7 p
  rw [h] at hv
  push_cast at hv
  rw [← ZMod.natCast_mod p 7] at hv
  have h7 : p%7=3 ∨ p%7=5 ∨ p%7=6 := by
    have hi : p%7 < 7 := Nat.mod_lt _ (by decide)
    interval_cases p%7 <;> first | decide | revert hv; decide
  obtain ⟨m,hm⟩ := hp.out.odd_of_ne_two (by omega)
  have he := SunAlt.unweighted p m hp.out hm (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
  rw [CentralSquare.cubic_vanish p m hp.out hm h7] at he
  rw [Int.modEq_zero_iff_dvd, ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using he

end OpenProblemsAttempt
