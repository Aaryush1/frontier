import FormalConjectures.OEIS.«179537»

/-!
# Sun's divisibility conjecture for A179537

The column sums T(r) of the signed squares of binomial coefficients
satisfy a two-step recurrence with a boundary term divisible by n.
We factor the boundary over the integers before cancelling. Thus the
recurrence holds even when r+1 or r+2 has common factors with n.
A second finite telescoping identity absorbs the even columns, and the
odd columns are individually divisible after a central binomial factor.

Independently derived. An earlier proof is recorded in the updated
Formal Conjectures catalog as PALOMAR-2026-12-04-000039.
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

def f (r x : R) := 2*x^2 - 6*x*r - 8*x + 5*r^2 + 13*r + 8

lemma telescope (r n : ℕ) :
    (((n:R)+1)^2*f (r:R) (n+1) + ((n:R)-r)^2*f (r:R) n)*B R r n =
    ((r:R)+1)^2*(r+2)*(4*(r+2)*B R (r+2) n + (r+1)*B R r n) := by
  have e := B_step (R:=R) (r+1) n
  rw [Nat.cast_add_one] at e
  unfold f
  linear_combination -4*((r:R)+1)^2*e - 4*((n:R)-r-1)^2*B_step (R:=R) r n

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

lemma alt_split (p m : ℕ) (hm : p ≤ 2*m+1) (u : ℕ → R) :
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

end SunAlt
namespace CubeSum

def row (n j : ℕ) : ℤ := ((n+j-1).choose j : ℤ)
def squareSum (n : ℕ) : ℤ := ∑ j ∈ range n, row n j ^ 2

lemma row_step (n j : ℕ) :
    ((j:ℤ)+1)*row n (j+1) = n*row (n+1) j := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq (n+j) j)
  rw [Nat.add_sub_cancel] at h
  push_cast at h
  rw [row, row, show n+(j+1)-1=n+j by omega,show n+1+j-1=n+j by omega]
  linear_combination h

lemma row_left (n j : ℕ) (hn : 0 < n) : (n:ℤ)*row (n+1) j = (n+j:ℤ)*row n j := by
  have he := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (n+j-1) j)
  rw [Nat.sub_add_cancel (by omega)] at he
  push_cast at he
  rw [← row_step, row, row, show n+(j+1)-1=n+j by omega]
  linear_combination -he

lemma row_corner (n : ℕ) (hn : 0 < n) : 2*row n n = (Nat.centralBinom n:ℤ) := by
  have h := row_left n n hn
  rw [row, show n+1+n-1=2*n by omega] at h
  apply mul_left_cancel₀ (show (n:ℤ) ≠ 0 by omega)
  rw [Nat.centralBinom_eq_two_mul_choose]
  linear_combination -h

def edge (n j : ℕ) : ℤ := (j:ℤ)^2*row n j^2*(2*j+3*n)

lemma edge_diff (n j : ℕ) (hn : 0 < n) :
    edge n (j+1)-edge n j =
      (n:ℤ)^2*(2*(2*n+1)*row (n+1) j^2 - n*row n j^2) := by
  have h := row_step n j
  have h' := row_left n j hn
  have ha := congrArg (fun x : ℤ => x^2) h
  have hb := congrArg (fun x : ℤ => x^2) h'
  unfold edge
  push_cast
  linear_combination (2*(j:ℤ)+2+3*n)*ha + (2*(j:ℤ)-n)*hb

lemma square_step (n : ℕ) :
    4*(2*(2*(n:ℤ)+1)*squareSum (n+1)-n*squareSum n) =
    (21*(n:ℤ)+8)*(Nat.centralBinom n:ℤ)^2 := by
  by_cases hn : n=0
  · subst n
    simp [squareSum,row]
  have hp : 0 < n := by omega
  have h : (n:ℤ)^2*(2*(2*n+1)*(∑ j ∈ range n, row (n+1) j ^ 2) - n*squareSum n) =
      edge n n := by
    simp only [squareSum, mul_sum, ← sum_sub_distrib]
    rw [show edge n n = ∑ j ∈ range n, (edge n (j+1)-edge n j) by
      rw [sum_range_sub]
      simp [edge]]
    exact sum_congr rfl (fun j _ => (edge_diff n j hp).symm)
  have he : row (n+1) n = (Nat.centralBinom n:ℤ) := by
    rw [row,show n+1+n-1=2*n by omega,Nat.centralBinom_eq_two_mul_choose]
  have hc := congrArg (fun x : ℤ => x^2) (row_corner n hp)
  unfold edge at h
  rw [squareSum,sum_range_succ,he]
  apply mul_left_cancel₀ (show (n:ℤ)^2 ≠ 0 by positivity)
  linear_combination 4*h + 5*(n:ℤ)^3*hc

end CubeSum
namespace SunAlt

def U (n r : ℕ) : ℤ := n.choose (r+1)
def Q (n r : ℕ) : ℤ := (n-1).choose r
def sg (n : ℕ) : ℤ := -(-1)^n

lemma nstep (n r : ℕ) (hn : 0 < n) : (n:ℤ)*Q n r = (r+1)*U n r := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (n-1) r)
  rw [Nat.sub_add_cancel hn] at h
  push_cast at h
  unfold Q U
  linear_combination h

lemma all_sweep (n r : ℕ) (hn : 0 < n) (f : ℤ → ℤ) :
    (∑ j ∈ range n, ((((j:ℤ)+1)^2*f (j+1) + ((j:ℤ)-r)^2*f j)*B ℤ r j)) =
      sg n * ((n:ℤ)*Q n r)^2 * f n := by
  let F := fun j : ℕ => ((j:ℤ)-r)^2 * B ℤ r j * f j
  have he (j : ℕ) :
      (((j:ℤ)+1)^2*f (j+1) + ((j:ℤ)-r)^2*f j)*B ℤ r j = -(F (j+1)-F j) := by
    dsimp only [F]
    rw [Nat.cast_add_one, B_next]
    ring
  have h0 : F 0 = 0 := by unfold F B; cases r <;> simp
  have he' : ((n:ℤ)-r)*n.choose r = (n:ℤ)*Q n r := by
    rw [nstep n r hn, U, choose_step]
  simp only [he, sum_neg_distrib, sum_range_sub, h0, sub_zero]
  change -(((n:ℤ)-r)^2 * ((-1)^n * (n.choose r:ℤ)^2) * f n) = _
  rw [mul_left_comm, ← mul_pow, he', sg]
  ring

def factor (n r : ℕ) : ℤ :=
  2*(U n r-Q n r)*U n (r+1) + 3*U n r*Q n r - 2*(U n r)^2

lemma cancel_factor (n r : ℕ) (hn : 0 < n) :
    (U n r)^2 * f (r:ℤ) n = (n:ℤ)*(r+2)*factor n r := by
  have h : ((r:ℤ)+2)*U n (r+1) = ((n:ℤ)-r-1)*U n r := by
    unfold U
    have h := choose_step (R:=ℤ) n (r+1)
    rw [Nat.cast_add_one] at h
    linear_combination h
  have e := nstep n r hn
  unfold f factor
  linear_combination -2*((n:ℤ)-r-1)*U n r*h -
    (3*((r:ℤ)+2)*U n r - 2*((r:ℤ)+2)*U n (r+1))*e

lemma all_recur (n r : ℕ) (hn : 0 < n) :
    4*((r:ℤ)+2)*T ℤ n (r+2) + (r+1)*T ℤ n r = sg n*n*factor n r := by
  have hs := all_sweep n r hn (f r)
  rw [nstep n r hn,mul_pow, mul_assoc, mul_assoc, cancel_factor n r hn] at hs
  apply mul_left_cancel₀ (show ((r:ℤ)+1)^2*(r+2) ≠ 0 by positivity)
  rw [show ((r:ℤ)+1)^2*(r+2)*(sg n*n*factor n r) =
     sg n*(((r:ℤ)+1)^2*(n*(r+2)*factor n r)) by ring,← hs]
  simp only [T,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => (telescope r j).symm

lemma all_moment (n r : ℕ) (hn : 0 < n) :
    2*M ℤ n r - (((r:ℤ)-1)*T ℤ n r - 2*(r+1)*T ℤ n (r+1)) =
      sg n*n*Q n r * U n r := by
  have hs := all_sweep n r hn (fun _ => 1)
  apply mul_left_cancel₀ (show ((r:ℤ)+1) ≠ 0 by positivity)
  rw [show ((r:ℤ)+1)*(sg n*n*Q n r*U n r) =
    sg n*((n:ℤ)*Q n r)^2*1 by linear_combination -sg n*n*Q n r*nstep n r hn,← hs]
  simp only [T,M,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  linear_combination 2*B_step (R:=ℤ) r j

end SunAlt
namespace SunAlt
open CubeSum

lemma base_odd (n : ℕ) : 2*T ℤ n 1 = sg n*n*((n:ℤ)-1) := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [T,sum_range_succ,← T,B,Nat.choose_one_right,Nat.cast_succ,sg,pow_succ]
    unfold sg at ih
    linear_combination ih

lemma odd_dvd (n k : ℕ) (hn : 0 < n) :
    (n:ℤ) ∣ 2*(2*(k:ℤ)+1)*Nat.centralBinom k*T ℤ n (2*k+1) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_add,Nat.centralBinom_zero,Nat.cast_one,mul_one,base_odd]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  | succ k ih =>
    have h := all_recur n (2*k+1) hn
    have e := step2 (R:=ℤ) k
    obtain ⟨d,hd⟩ := Nat.two_dvd_centralBinom_succ k
    have hd' : (Nat.centralBinom (k+1):ℤ) = 2*d := by exact_mod_cast hd
    obtain ⟨a,ha⟩ := ih
    refine ⟨sg n*factor n (2*k+1)*d - a, ?_⟩
    rw [show 2*(k+1)+1=2*k+1+2 by omega]
    push_cast at h ⊢
    linear_combination (d:ℤ)*h - ha - T ℤ n (2*k+1)*e +
      (2*(2*(k:ℤ)+3)*T ℤ n (2*k+1+2) + (k+1)*T ℤ n (2*k+1))*hd'

def acc (n k : ℕ) : ℤ := 8*k*squareSum k*(-16)^k*T ℤ n (2*k)

lemma contribution (n k : ℕ) (hn : 0 < n) :
    (n:ℤ) ∣ ((-16:ℤ)^k * (Nat.centralBinom k:ℤ)^2) *
      (42*M ℤ n (2*k) + 37*T ℤ n (2*k)) - (acc n (k+1)-acc n k) := by
  have h := all_recur n (2*k) hn
  have e := all_moment n (2*k) hn
  have c := square_step k
  obtain ⟨a,ha⟩ := odd_dvd n k hn
  refine ⟨(-16:ℤ)^k * (16*squareSum (k+1)*sg n*factor n (2*k)
    + 21*(Nat.centralBinom k:ℤ)^2*sg n*Q n (2*k)*U n (2*k)
    - 21*(Nat.centralBinom k:ℤ)*a), ?_⟩
  unfold acc
  rw [show 2*(k+1)=2*k+2 by omega,pow_succ (-16:ℤ) k]
  push_cast at h e ⊢
  linear_combination (-16:ℤ)^k * (16*squareSum (k+1)*h - 2*T ℤ n (2*k)*c +
    21*(Nat.centralBinom k:ℤ)^2*e - 21*(Nat.centralBinom k:ℤ)*ha)

lemma close (n : ℕ) : acc n n = 0 := by
  have ht : T ℤ n (2*n) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [mem_range] at hj
    simp [B, Nat.choose_eq_zero_of_lt (show j < 2*n by omega)]
  rw [acc,ht,mul_zero]

end SunAlt

namespace OpenProblemsAttempt
open SunAlt OeisA179537

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (n : ℤ) ∣ ∑ k ∈ range n, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k) := by
  have hs : (∑ k ∈ range n, (acc n (k+1) - acc n k)) = 0 := by
    rw [sum_range_sub,close]
    simp [acc]
  have h := alt_split n n (by omega) (fun j => 42*(j:ℤ)+37)
  simp only [Int.cast_id] at h
  rw [h, ← sub_zero (∑ _k ∈ range (n+1), _), ← hs]
  rw [show (∑ k ∈ range n, (acc n (k+1) - acc n k)) =
      ∑ k ∈ range (n+1), (acc n (k+1) - acc n k) by
        rw [sum_range_succ,close,show acc n (n+1)=0 by
          have ht : T ℤ n (2*(n+1))=0 := by
            apply sum_eq_zero
            intro j hj
            rw [mem_range] at hj
            simp [B,Nat.choose_eq_zero_of_lt (show j < 2*(n+1) by omega)]
          rw [acc,ht,mul_zero]]
        ring, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro k _
  have h := contribution n k hn
  simpa only [T,M,mul_sum,← sum_add_distrib,add_mul,mul_assoc] using h

end OpenProblemsAttempt
