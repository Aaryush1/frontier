import FormalConjectures.OEIS.«179524»

/-!
# A179524, conjecture 2

A binomial recurrence and a finite Clausen identity transform the sum into
a weighted combination of coefficients of two Jacobi quartics. For the
local computation we use degree-two and degree-three maps between conjugate quartics.
We construct the maps by formal logarithms, prove rationality and
reciprocity by addition, and compute the degree using a quadratic form.
The top coefficient and the norm of the lower coefficients give the
desired congruence over the algebraic closure of the p-adic field.

A newer Formal Conjectures snapshot credits an earlier Lean formalization
at PALOMAR-2026-12-04-000032. Mira Leung’s public outline of the inert
case informed the use of a perturbed Clausen identity in our common
reduction. The Lean proof here is an independent implementation.
-/

section
open Finset Polynomial
namespace SunH
variable {R : Type*} [CommRing R]

noncomputable def den (R : Type*) [CommRing R] : R[X] := X * (1-X)
noncomputable def lin (R : Type*) [CommRing R] : R[X] := 1-2*X

lemma denom_der : derivative (den R) = lin R := by
  simp [den,lin,derivative_mul]
  ring
lemma lin_der : derivative (lin R) = -2 := by simp [lin,derivative_mul]
lemma lin_sq : lin R ^ 2 = 1-4*den R := by unfold lin den; ring

noncomputable def L2 (s : R) (y : R[X]) :=
  16*den R*derivative (derivative y)+16*(1+C s)*lin R*derivative y-(3+16*C s)*y

noncomputable def L3 (s : R) (w : R[X]) :=
  8*den R^2 * derivative (derivative (derivative w)) +
  24*(1+C s)*den R*lin R*derivative (derivative w) +
  (8*(1+3*C s)*lin R^2-(22+48*C s)*den R)*derivative w -
  (3+22*C s)*lin R*w

lemma L3_sub (s : R) (a b : R[X]) : L3 s (a-b) = L3 s a - L3 s b := by
  simp only [L3,map_sub]
  ring

lemma L3_smul (s c : R) (a : R[X]) : L3 s (C c * a) = C c * L3 s a := by
  simp only [L3,derivative_C_mul]
  ring

lemma L3_sum (s : R) (a : ℕ → R[X]) (n : ℕ) :
    L3 s (∑ i ∈ range n, a i) = ∑ i ∈ range n, L3 s (a i) := by
  simp only [L3,map_sum,mul_sum,sum_add_distrib,sum_sub_distrib]

lemma square_lift (s : R) (hs : s^2=0) (y : R[X]) (h : L2 s y = 0) : L3 s (y^2)=0 := by
  have hz : C s ^ 2=0 := by rw [← map_pow,hs,map_zero]
  have hd := congrArg derivative h
  simp only [L2,derivative_mul,map_sub,map_add,derivative_C,denom_der,lin_der,map_zero,
    derivative_ofNat,derivative_one,zero_mul,mul_zero,add_zero,zero_add] at hd
  unfold L2 at h
  rw [pow_two]
  simp only [L3,derivative_mul,map_add]
  linear_combination den R*y*hd +
    (3*den R*derivative y+(1+2*C s)*lin R*y)*h +
    (-32*lin R^2*y*derivative y+32*lin R*y^2)*hz

end SunH

namespace SunH
variable {R : Type*} [CommRing R]

lemma denD (n : ℕ) :
    den R * derivative (den R ^ n) = (n:R[X]) * den R ^ n * lin R := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow,denom_der, Nat.add_sub_cancel,pow_succ,map_natCast]
    ring

lemma first (n : ℕ) :
    derivative (den R^(n+1)) = (n+1:R[X]) * den R ^ n * lin R := by
  rw [derivative_pow,denom_der,Nat.add_sub_cancel,map_natCast,Nat.cast_succ]

lemma second (n : ℕ) :
    den R * derivative (derivative (den R^(n+1))) =
      (n+1:R[X]) * den R^n * (n*lin R^2-2*den R) := by
  rw [first,derivative_mul,derivative_mul,lin_der,map_add,derivative_natCast,derivative_one]
  linear_combination (n+1:R[X])*lin R*denD (R:=R) n

lemma third (n : ℕ) :
    den R^2 * derivative (derivative (derivative (den R^(n+1)))) =
      (n+1:R[X]) * den R^n * (n*(n-1)*lin R^3-6*n*den R*lin R) := by
  have h := congrArg derivative (second (R:=R) n)
  simp only [derivative_mul,map_add,map_sub,derivative_natCast,derivative_one,derivative_ofNat,
    denom_der,lin_der,derivative_sq,map_ofNat,zero_mul,add_zero,zero_add] at h
  linear_combination den R*h - lin R * second (R:=R) n +
    (n+1:R[X])*(n*lin R^2-2*den R)*denD (R:=R) n

def fact3 {A : Type*} [CommRing A] (x : A) := (2*x+1)*(4*x+1)*(4*x+3)

lemma column (s : R) (hs : s^2=0) (n : ℕ) :
    L3 s (den R^(n+1)) = lin R * den R^n *
      (8*(n+1+C s)^3 - fact3 (n+1+C s)*den R) := by
  have hz : C s ^ 2=0 := by rw [← map_pow,hs,map_zero]
  rw [L3, mul_assoc 8, third]
  unfold fact3
  linear_combination 24*(1+C s)*lin R*second (R:=R) n +
    (8*(1+3*C s)*lin R^2-(22+48*C s)*den R)*first (R:=R) n +
    8*(n+1:R[X])^2*(n+1+3*C s)*lin R*den R^n*lin_sq (R:=R) +
    lin R*den R^n*((48+96*(n+1)+32*C s)*den R-24*(n+1)-8*C s)*hz

end SunH

namespace SunH
variable {R : Type*} [CommRing R]

lemma lead (f q : R[X]) {n : ℕ} (h : ∀ i, i < n → q.coeff i = 0) :
    (f*q).coeff n = f.coeff 0 * q.coeff n := by
  rw [coeff_mul]
  apply sum_eq_single_of_mem (0,n)
  · simp
  intro a ha hn
  rcases a with ⟨i,j⟩
  have hsum : i+j=n := by simpa using ha
  simp only [Ne,Prod.mk.injEq] at hn
  have hj : j < n := by omega
  dsimp only
  rw [h j hj,mul_zero]

noncomputable def E (y : R[X]) := X * derivative y
lemma coeffE (y : R[X]) (n : ℕ) : (E y).coeff n = n*y.coeff n := by
  cases n with
  | zero => simp [E]
  | succ n => rw [E,coeff_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

lemma euler (s : R) (w : R[X]) : X*L3 s w =
    8*(1-X)^2*(E (E (E w))-3*E (E w)+2*E w) +
    24*(1+C s)*(1-X)*lin R*(E (E w)-E w) +
    (8*(1+3*C s)*lin R^2-(22+48*C s)*den R)*E w -
    ((3+22*C s)*lin R*X)*w := by
  simp only [L3,E,den,derivative_mul,derivative_X,map_add,one_mul]
  ring

lemma unique_step (s : R) (hs : s^2=0) (w : R[X]) (hw : L3 s w=0) (n : ℕ)
    (h : ∀ i, i < n → w.coeff i=0) :
    8*(n+s)^3*w.coeff n = 0 := by
  have he (i : ℕ) (hi : i < n) : (E w).coeff i=0 := by rw [coeffE,h i hi,mul_zero]
  let u := E (E w)-E w
  let v := E (E (E w))-3*E (E w)+2*E w
  have hu (i : ℕ) (hi : i < n) : u.coeff i=0 := by simp [u,coeffE,h i hi]
  have hv (i : ℕ) (hi : i < n) : v.coeff i=0 := by
    simp only [v,coeff_add,coeff_sub, coeff_ofNat_mul,coeffE,h i hi,mul_zero,sub_zero,add_zero]
  have hw' := congrArg (fun p : R[X] => p.coeff n) (euler s w)
  rw [hw,mul_zero] at hw'
  simp only [coeff_zero,coeff_sub,coeff_add] at hw'
  rw [lead _ v hv,lead _ u hu,lead _ (E w) he,lead _ w h] at hw'
  simp only [v,u,coeff_add,coeff_sub,coeff_ofNat_mul,coeffE] at hw'
  simp [coeff_zero_eq_eval_zero,lin,den] at hw'
  linear_combination -hw' + (24*(n:R)+8*s)*w.coeff n*hs
end SunH

namespace SunH
variable {R : Type*} [CommRing R]

noncomputable def A (_s : R) (q : ℕ → R) (m : ℕ) : R[X] :=
  ∑ n ∈ range (m+1), C (q n)*den R^n

lemma telescope (s : R) (hs : s^2=0) (q : ℕ → R) (m : ℕ) (hl : q (m+1)=0)
    (hr : ∀ n, n ≤ m → 8*(n+1+s)^3*q (n+1)=fact3 (n+s)*q n) :
    L3 s (A s q m)=0 := by
  let H := fun n : ℕ => lin R*den R^(n-1)*C (8*(n+s)^3*q n)
  have hz : C s ^ 2 = 0 := by rw [← map_pow,hs,map_zero]
  have h (n : ℕ) (hn : n ≤ m) :
      L3 s (C (q n)*den R^n)=H n - H (n+1) := by
    rw [L3_smul]
    unfold H
    rw [Nat.add_sub_cancel,Nat.cast_succ,hr n hn]
    cases n with
    | zero =>
      simp only [L3,pow_zero,derivative_one,map_zero,mul_zero,add_zero,Nat.cast_zero,zero_add,
        zero_sub,fact3,map_mul,map_add,map_pow,map_ofNat,map_one]
      linear_combination (24*C s*C (q 0)*lin R+48*C (q 0)*lin R)*hz
    | succ n =>
      rw [column s hs,Nat.add_sub_cancel]
      simp only [fact3,map_mul,map_add,map_pow,map_ofNat,map_one,map_natCast,Nat.cast_succ]
      ring
  unfold A
  rw [L3_sum]
  trans ∑ n ∈ range (m+1), (H n-H (n+1))
  · exact sum_congr rfl fun n hn => h n (by rw [mem_range] at hn;omega)
  · rw [sum_range_sub']
    simp [H,hl,show C s^3=0 by rw [pow_succ,hz,zero_mul]]

end SunH

namespace SunH
variable {R : Type*} [CommRing R]

def fact2 {A : Type*} [CommRing A] (x : A) := (4*x+1)*(4*x+3)

noncomputable def series (b : ℕ → R) (p : ℕ) : R[X] :=
  ∑ n ∈ range p, C (b n)*X^n

lemma series_coeff (b : ℕ → R) (p n : ℕ) :
    (series b p).coeff n = if n < p then b n else 0 := by
  rw [series,finsetSum_coeff]
  simp [coeff_C_mul,coeff_X_pow,mul_ite]

lemma gauss (s : R) (hs : s^2=0) (b : ℕ → R) (p : ℕ) (hl : b p=0)
    (hr : ∀ n, n < p → 16*(n+1)*(n+1+s)*b (n+1)=fact2 (n+s)*b n) :
    L2 s (series b p)=0 := by
  let H := fun n : ℕ => C (16*n*(n+s)*b n)*X^(n-1)
  have hz : C s ^ 2 = 0 := by rw [← map_pow,hs,map_zero]
  have h (n : ℕ) (hn : n < p) :
      L2 s (C (b n)*X^n)=H n - H (n+1) := by
    unfold H L2
    rw [Nat.add_sub_cancel,Nat.cast_succ,hr n hn]
    cases n with
    | zero =>
      simp only [pow_zero,mul_one,derivative_C,map_zero,mul_zero,zero_mul,add_zero,Nat.cast_zero,
        zero_add,zero_sub,fact2,map_mul,map_add,map_ofNat,map_one]
      linear_combination 16*C (b 0)*hz
    | succ n =>
      rw [derivative_C_mul,derivative_C_mul,derivative_pow X (_+1),derivative_X,mul_one,
        Nat.add_sub_cancel,map_natCast,derivative_mul,derivative_natCast]
      have e : (X:R[X])*derivative (X^n) = (n:R[X])*X^n := by
        cases n with
        | zero => simp
        | succ n =>
          rw [derivative_pow,derivative_X,Nat.add_sub_cancel,map_natCast,pow_succ]; ring
      simp only [den,lin,fact2,map_mul,map_add,map_ofNat,map_one,map_natCast,
        Nat.cast_succ]
      linear_combination 16*(1-X)*C (b (n+1))*((n:R[X])+1)*e+
        16*C (b (n+1))*X^(n+1)*hz
  have hu : L2 s (series b p) = ∑ n ∈ range p, L2 s (C (b n)*X^n) := by
    simp only [series,L2,map_sum,mul_sum,sum_add_distrib,sum_sub_distrib]
  rw [hu]
  trans ∑ n ∈ range p, (H n-H (n+1))
  · exact sum_congr rfl fun n hn => h n (mem_range.mp hn)
  · rw [sum_range_sub']
    simp [H,hl]

end SunH

namespace SunH
variable {R : Type*} [CommRing R]

lemma A_bound (s : R) (q : ℕ → R) (m : ℕ) (n : ℕ) (hn : 2*m < n) :
    (A s q m).coeff n=0 := by
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt ?_ hn
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [mem_range] at hi
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_pow_le.trans
  have he : (den R).natDegree ≤ 2 := by
    unfold den
    apply natDegree_mul_le.trans
    have : (1-X:R[X]).natDegree ≤ 1 := by exact natDegree_sub_le _ _ |>.trans (max_le (by simp) natDegree_X_le)
    have := natDegree_X_le (R:=R)
    omega
  nlinarith

lemma series_bound (p : ℕ) (b : ℕ → R) (hs : ∀ i j : ℕ, p ≤ i+j → b i*b j=0)
    (n : ℕ) (hn : p ≤ n) :
    (series b p ^ 2).coeff n=0 := by
  rw [pow_two,coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have hm : i+j=n := by simpa using hij
  simp only [series_coeff]
  split <;> split <;> first | exact hs i j (by omega) | simp

lemma clausen (s : R) (hs : s^2=0) (q b : ℕ → R) (p m : ℕ) (hm : p=2*m+1)
    (hu : ∀ n : ℕ, 0 < n → n < p → IsUnit (8*(n+s)^3))
    (hq : L3 s (A s q m)=0) (hb : L2 s (series b p)=0) (hb0 : b 0=1)
    (hsup : ∀ i j : ℕ, p ≤ i+j → b i*b j=0) :
    A s q m = C (q 0) * series b p ^2 := by
  let w := A s q m - C (q 0)*series b p ^2
  have hw : L3 s w=0 := by
    unfold w
    rw [L3_sub,hq,L3_smul,square_lift s hs _ hb,mul_zero,sub_zero]
  have h0 : w.coeff 0=0 := by
    have hy : eval 0 (series b p)=1 := by
      rw [← coeff_zero_eq_eval_zero,series_coeff,if_pos (by omega : 0 < p),hb0]
    simp only [w,A,coeff_zero_eq_eval_zero,eval_sub,eval_finsetSum,eval_mul,eval_C,
      eval_pow,hy]
    simp [den,zero_pow_eq]
  have he (n : ℕ) : w.coeff n=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < p
      · by_cases h : n=0
        · rwa [h]
        exact (hu n (by omega) hn).mul_left_cancel
          ((unique_step s hs w hw n ih).trans (mul_zero _).symm)
      · unfold w
        rw [coeff_sub,coeff_C_mul,A_bound _ _ _ _ (by omega),series_bound p b hsup _ (by omega),
          mul_zero,sub_zero]
  apply sub_eq_zero.mp
  exact Polynomial.ext (fun n => (he n).trans (coeff_zero n).symm)
end SunH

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

namespace SunH
noncomputable section
open SunPlus

def s0 (p m : ℕ) : ZMod (p^2) := (p:ZMod (p^2))*m
lemma shift (p m : ℕ) (hm : p=2*m+1) : 2*s0 p m + p = 0 := by
  have e := congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
  push_cast at e
  unfold s0
  linear_combination ZMod.natCast_pow_eq_zero_of_le p (le_refl 2) - (p:ZMod (p^2))*e
lemma nil (p m : ℕ) : s0 p m ^ 2 = 0 := by
  rw [s0,mul_pow,ZMod.natCast_pow_eq_zero_of_le p (le_refl 2),zero_mul]

lemma shift_unit (p m n : ℕ) (hp : p.Prime) (hn : 0 < n) (hi : n < p) :
    IsUnit ((n:ZMod (p^2))+s0 p m) := by
  apply isUnit_of_mul_isUnit_left (y:=(n:ZMod (p^2))-s0 p m)
  rw [← sq_sub_sq,nil,sub_zero]
  exact (unit_p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)) hn hi).pow 2

def ratio (p m n : ℕ) : ZMod (p^2) :=
  fact2 (n+s0 p m)*(16*(n+1)*(n+1+s0 p m))⁻¹
def b (p m k : ℕ) : ZMod (p^2) := ∏ n ∈ range k, ratio p m n

lemma b_step (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n+1 < p) :
    16*((n:ZMod (p^2))+1)*(n+1+s0 p m)*b p m (n+1)=fact2 (n+s0 p m)*b p m n := by
  have h2 := unit_p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
    (show 0 < 2 by decide) (by have := hp.two_le; omega)
  have h16 : IsUnit (16:ZMod (p^2)) := by
    rw [show (16:ZMod (p^2))=2^4 by norm_num]
    simpa using h2.pow 4
  have ha := unit_p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
    (show 0 < n+1 by omega) hn
  have hu := (h16.mul ha).mul (shift_unit p m (n+1) hp (by omega) hn)
  rw [Nat.cast_succ] at hu
  rw [b,b,prod_range_succ,ratio]
  linear_combination (∏ i ∈ range n, ratio p m i)*fact2 (n+s0 p m)*ZMod.mul_inv_of_unit _ hu

lemma ratio_dvd (p m i : ℕ) (h : p ∣ 4*i+1 ∨ p ∣ 4*i+3) :
    (p:ZMod (p^2)) ∣ ratio p m i := by
  have hr : (p:ZMod (p^2)) ∣ s0 p m := dvd_mul_right _ _
  unfold ratio fact2
  apply dvd_mul_of_dvd_left
  rcases h with h|h
  · have hv := Nat.cast_dvd_cast (α:=ZMod (p^2)) h
    push_cast at hv
    apply dvd_mul_of_dvd_left
    rw [show 4*(i+s0 p m)+1=(4*i+1)+4*s0 p m by ring]
    exact dvd_add hv (dvd_mul_of_dvd_right hr _)
  · have hv := Nat.cast_dvd_cast (α:=ZMod (p^2)) h
    push_cast at hv
    apply dvd_mul_of_dvd_right
    rw [show 4*(i+s0 p m)+3=(4*i+3)+4*s0 p m by ring]
    exact dvd_add hv (dvd_mul_of_dvd_right hr _)

lemma b_low (p m i : ℕ) (hm : p=2*m+1) (hi : m/2 < i) :
    (p:ZMod (p^2)) ∣ b p m i := by
  apply dvd_trans (ratio_dvd p m (m/2) ?_) (dvd_prod_of_mem _ (mem_range.mpr hi))
  by_cases h : 4*(m/2)+1=p
  · exact Or.inl (dvd_of_eq h.symm)
  · exact Or.inr (dvd_of_eq (by omega))

lemma b_high (p m i : ℕ) (hm : p=2*m+1) (hm0 : 0 < m) (hi : 2*m-m/2 < i) :
    b p m i=0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [b,prod_range_succ]
    by_cases h : i=2*m-m/2
    · have hd : (p:ZMod (p^2)) ∣ ratio p m i := by
        apply ratio_dvd
        by_cases h1 : 4*i+1=p*3
        · left; rw [h1]; exact dvd_mul_right _ _
        · right; rw [show 4*i+3=p*3 by omega]; exact dvd_mul_right _ _
      obtain ⟨a,ha⟩ := b_low p m i hm (by omega)
      obtain ⟨c,hc⟩ := hd
      unfold b at ha
      rw [ha,hc,mul_mul_mul_comm,← pow_two,ZMod.natCast_pow_eq_zero_of_le p (le_refl 2),zero_mul]
    · rw [show ∏ n ∈ range i, ratio p m n = 0 from ih (by omega),zero_mul]

lemma b_support (p m i j : ℕ) (hm : p=2*m+1) (hm0 : 0 < m) (h : p ≤ i+j) :
    b p m i*b p m j=0 := by
  by_cases hi : 2*m-m/2 < i
  · rw [b_high p m i hm hm0 hi,zero_mul]
  by_cases hj : 2*m-m/2 < j
  · rw [b_high p m j hm hm0 hj,mul_zero]
  obtain ⟨x,hx⟩ := b_low p m i hm (by omega)
  obtain ⟨y,hy⟩ := b_low p m j hm (by omega)
  rw [hx,hy,mul_mul_mul_comm,← pow_two,ZMod.natCast_pow_eq_zero_of_le p (le_refl 2),zero_mul]

end
end SunH

namespace SunH
noncomputable section

lemma gauss_b (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hm0 : 0 < m) :
    L2 (s0 p m) (series (b p m) p) = 0 := by
  apply gauss _ (nil p m) _ p (b_high p m p hm hm0 (by omega))
  intro n hn
  by_cases h : n+1 < p
  · exact b_step p m n hp hm h
  rw [b_high p m (n+1) hm hm0 (by omega),mul_zero]
  by_cases he : 2*m-m/2 < n
  · rw [b_high p m n hm hm0 he,mul_zero]
  · have hl : m=1 := by omega
    subst m
    have hn' : n=2 := by omega
    subst n
    subst p
    decide +kernel

lemma factor (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : 0 < n) (hi : n < p) :
    IsUnit (8*(n+s0 p m)^3) := by
  have h2 := SunPlus.unit_p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
    (show 0 < 2 by decide) (by have := hp.two_le; omega)
  rw [show (8:ZMod (p^2))=2^3 by norm_num]
  push_cast at h2
  exact (h2.pow 3).mul ((shift_unit p m n hp hn hi).pow 3)

end
end SunH

namespace SunH
noncomputable section

def Xc (p k : ℕ) := SunPlus.X (ZMod (p^2)) p k
def q (p m n : ℕ) : ZMod (p^2) :=
  if n ≤ m then (-16:ZMod (p^2))^n * Xc p (m-n) else 0

lemma reverse_step (p m n : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hn : n ≤ m) :
    8*(n+1+s0 p m)^3*q p m (n+1) = fact3 (n+s0 p m)*q p m n := by
  have he := congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
  push_cast at he
  have hs := shift p m hm
  rw [q,q,if_pos hn]
  by_cases h : n+1 ≤ m
  · let k := m-(n+1)
    have hkn : k + n + 1 = m := by unfold k; omega
    have h' := congrArg (Nat.cast : ℕ → ZMod (p^2)) hkn
    push_cast at h'
    have e : 2*(k:ZMod (p^2))+1 = -2*(n+1+s0 p m) := by
      linear_combination 2*h' - he + hs
    have hx : ((k:ZMod (p^2))+1)*(4*k+3)*(4*k+5)*Xc p (k+1)=
        -8*(2*k+1)^3*Xc p k :=
      SunPlus.X_step p k hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)) (by omega)
    have ha : 4*(k:ZMod (p^2))+3 = -(4*(n+s0 p m)+3) := by linear_combination 2*e
    have hb : 4*(k:ZMod (p^2))+5 = -(4*(n+s0 p m)+1) := by linear_combination 2*e
    rw [ha,hb,e] at hx
    rw [if_pos h,show m-n=k+1 by omega,show m-(n+1)=k from rfl,pow_succ (-16:ZMod (p^2)) n]
    unfold fact3
    linear_combination 2*(-16:ZMod (p^2))^n*hx -
      (-16:ZMod (p^2))^n*(4*(n+s0 p m)+1)*(4*(n+s0 p m)+3)*Xc p (k+1)*e
  · have h0 : 2*(n+s0 p m)+1=0 := by
      rw [show n=m by omega]
      linear_combination hs-he
    rw [if_neg h,fact3,h0,zero_mul,zero_mul,zero_mul,mul_zero]

lemma standard (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    A (s0 p m) (q p m) m = C (Xc p m) * series (b p m) p ^2 := by
  have hm0 : 0 < m := by have := hp.two_le; omega
  have ht := telescope (s0 p m) (nil p m) (q p m) m (by simp [q]) (reverse_step p m · hp hm)
  have hb := gauss_b p m hp hm hm0
  have e := clausen _ (nil p m) _ _ p m hm (fun i hi hj => factor p m i hp hm hi hj)
    ht hb (by simp [b]) (fun i j => b_support p m i j hm hm0)
  simpa only [q, Nat.zero_le,if_true,pow_zero,one_mul,Nat.sub_zero] using e

end
end SunH

namespace SunH
noncomputable section
variable {S : Type*} [CommRing S]

lemma total (p m : ℕ) (hm : p=2*m+1) :
    ∑ n ∈ range p, (OeisA179524.a n:ZMod (p^2)) =
      ∑ k ∈ range (m+1), Xc p k := by
  simpa only [Xc,SunPlus.X,SunPlus.T,one_mul] using
    SunPlus.expand_sum p m hm (fun _ => (1:ZMod (p^2)))

lemma value (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (ι : ZMod (p^2) →+* S) (t : S) (ht : 16*t*(1-t) = -1) :
    (∑ n ∈ range p, (OeisA179524.a n:S)) =
      ι (Xc p m) * ((series (b p m) p).eval₂ ι t)^2 := by
  rw [← show ι (∑ n ∈ range p, (OeisA179524.a n:ZMod (p^2))) =
    ∑ n ∈ range p, (OeisA179524.a n:S) by simp only [map_sum,map_intCast],total p m hm]
  trans (A (s0 p m) (q p m) m).eval₂ ι t
  · rw [← sum_range_reflect (Xc p) (m+1),map_sum,A,eval₂_finsetSum]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    have he : (-16:S)*(t*(1-t))=1 := by linear_combination -ht
    simp only [q,if_pos (by omega : i ≤ m),den,eval₂_mul,eval₂_sub,eval₂_X,eval₂_one,
      eval₂_C,eval₂_pow,eval₂_neg,eval₂_ofNat,map_mul,map_pow,map_neg,map_ofNat,Nat.add_sub_cancel]
    rw [mul_right_comm,← mul_pow,he,one_pow,one_mul]
  · rw [standard p m hp hm,eval₂_mul,eval₂_pow,eval₂_C]

end
end SunH

namespace SunH
noncomputable section

def G (R : Type*) [CommRing R] (m : ℕ) (t : R) :=
  ∑ k ∈ Finset.range (m/2+1), (-1:R)^(m-k)*(Nat.centralBinom (m-k):R)*((m-k).choose k:R)*t^k
def Q (R : Type*) [CommRing R] (m : ℕ) (t : R) :=
  (-4:R)^m * G R m t ^ 2

end
end SunH

namespace SunH
def gCoef (m k : ℕ) : ℤ :=
  (-1:ℤ)^(m-k)*(Nat.centralBinom (m-k):ℤ)*((m-k).choose k:ℤ)

lemma g_rec (m k : ℕ) :
    2*(2*(m:ℤ)-2*(k:ℤ)-1)*(k+1)*gCoef m (k+1) =
      -((m:ℤ)-2*k)*(m-2*(k:ℤ)-1)*gCoef m k := by
  unfold gCoef
  by_cases h : m ≤ k
  · rw [Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (show m ≤ k+1 by omega)]
    rcases k with _|k
    · have : m = 0 := by omega
      simp [this]
    · simp
  obtain ⟨n, rfl⟩ : ∃ n, m = n+k+1 := ⟨m-k-1, by omega⟩
  rw [show n+k+1-(k+1) = n by omega, show n+k+1-k=n+1 by omega, pow_succ]
  push_cast
  by_cases hk : k ≤ n
  · have hu := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq n k)
    have hd := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq n k)
    have hc := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ n)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hu
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk] at hd
    push_cast at hu hd hc
    linear_combination
      (-1:ℤ)^n * (2*(2*n+1)*(Nat.centralBinom n:ℤ) * hd -
        ((n:ℤ)-k)*(n.choose k:ℤ) * hc +
        ((n:ℤ)-k)*(Nat.centralBinom (n+1):ℤ) * hu)
  · rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]
    by_cases he : n+1=k
    · subst k
      push_cast
      ring
    · rw [Nat.choose_eq_zero_of_lt (show n+1 < k by omega)]
      simp
end SunH

namespace SunH
noncomputable section
variable {R : Type*} [CommRing R]

def Lg (s : R) (y : R[X]) :=
  16*den R*derivative (derivative y)+
    16*((1+C s)*lin R+C s*X)*derivative y-(3+8*C s)*y

def out (i s : R) := (4*i+1+2*s)*(4*i+3+2*s)
def geom (m : ℕ) (R : Type*) [CommRing R] : R[X] :=
  series (fun k => (gCoef m k:R)) (m/2+1)

lemma Gstep (m k : ℕ) (s : R) (hm : 2*(m:R)+1+2*s=0) :
    16*((k:R)+1)*(k+1+s)*(gCoef m (k+1):R) = out (k:R) s*(gCoef m k:R) := by
  have h := congrArg (Int.cast : ℤ → R) (g_rec m k)
  push_cast at h
  have e1 : 4*(k:R)+1+2*s = -2*(m-2*(k:R)) := by linear_combination hm
  have e2 : 4*(k:R)+3+2*s = -2*(m-2*(k:R)-1) := by linear_combination hm
  have e3 : 2*(m:R)-2*k-1 = -2*((k:R)+1+s) := by linear_combination hm
  rw [e3] at h
  rw [out,e1,e2]
  linear_combination -4*h

lemma gauss2 (s : R) (hs : s^2=0) (b : ℕ → R) (p : ℕ) (hl : b p=0)
    (hr : ∀ n, n < p → 16*(n+1)*(n+1+s)*b (n+1)=out (n:R) s*b n) :
    Lg s (series b p)=0 := by
  let H := fun n : ℕ => C (16*n*(n+s)*b n)*X^(n-1)
  have hz : C s ^ 2 = 0 := by rw [← map_pow,hs,map_zero]
  have h (n : ℕ) (hn : n < p) :
      Lg s (C (b n)*X^n)=H n - H (n+1) := by
    unfold H Lg
    rw [Nat.add_sub_cancel,Nat.cast_succ,hr n hn]
    cases n with
    | zero =>
      simp only [pow_zero,mul_one,derivative_C,map_zero,mul_zero,zero_mul,add_zero,Nat.cast_zero,
        zero_add,zero_sub,out,map_mul,map_add,map_ofNat,map_one]
      linear_combination 4*C (b 0)*hz
    | succ n =>
      rw [derivative_C_mul,derivative_C_mul,derivative_pow X (_+1),derivative_X,mul_one,
        Nat.add_sub_cancel,map_natCast,derivative_mul,derivative_natCast]
      have e : (X:R[X])*derivative (X^n) = (n:R[X])*X^n := by
        cases n with
        | zero => simp
        | succ n =>
          rw [derivative_pow,derivative_X,Nat.add_sub_cancel,map_natCast,pow_succ]; ring
      simp only [den,lin,out,map_mul,map_add,map_ofNat,map_one,map_natCast,
        Nat.cast_succ]
      linear_combination 16*(1-X)*C (b (n+1))*((n:R[X])+1)*e+
        4*C (b (n+1))*X^(n+1)*hz
  have hu : Lg s (series b p) = ∑ n ∈ range p, Lg s (C (b n)*X^n) := by
    simp only [series,Lg,map_sum,mul_sum,sum_add_distrib,sum_sub_distrib]
  rw [hu]
  trans ∑ n ∈ range p, (H n-H (n+1))
  · exact sum_congr rfl fun n hn => h n (mem_range.mp hn)
  · rw [sum_range_sub']
    simp [H,hl]


lemma GODE (m : ℕ) (s : R) (hs : s^2=0) (hm : 2*(m:R)+1+2*s=0) :
    Lg s (geom m R)=0 := by
  unfold geom
  apply gauss2 _ hs _ _ _ (fun k _ => Gstep m k s hm)
  simp [gCoef,Nat.choose_eq_zero_of_lt (show m-(m/2+1) < m/2+1 by omega)]

end
end SunH

namespace SunH
noncomputable section
variable {R : Type*} [CommRing R]

def rem (R : Type*) [CommRing R] (p : ℕ) : R[X] := 1-X^p-(1-X)^p

lemma rem_dvd (p : ℕ) (hp : p.Prime) : (p:R[X]) ∣ rem R p := by
  have h := add_pow (X:R[X]) (1-X) p
  rw [show (X:R[X])+(1-X)=1 by ring,one_pow,sum_range_succ,Nat.choose_self,
    Nat.sub_self,pow_zero,Nat.cast_one,mul_one,mul_one] at h
  unfold rem
  nth_rw 1 [h]
  rw [add_sub_cancel_right]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  rw [sum_range_succ',pow_zero,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,
    mul_one,add_sub_cancel_right]
  apply Finset.dvd_sum
  intro i hi
  apply dvd_mul_of_dvd_right
  exact Nat.cast_dvd_cast (hp.dvd_choose_self (Nat.succ_ne_zero i)
    (by rw [mem_range] at hi;omega))

def U (R : Type*) [CommRing R] (p : ℕ) : R[X] := (1-X)^p
def twist (R : Type*) [CommRing R] (p : ℕ) : R[X] := 3+U R p

lemma Udiff (p : ℕ) (hp : p.Prime) (s : R) (h : (p:R)+2*s=0) :
    (1-X)*derivative (U R p) = 2*C s*U R p := by
  have he := congrArg C h
  simp only [map_add,map_mul,map_natCast,map_ofNat,map_zero] at he
  unfold U
  rw [derivative_pow,map_sub,derivative_one,derivative_X,map_natCast]
  have e : (1-X:R[X])^p=(1-X)*(1-X)^(p-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hp.pos]
  conv => rhs; rw [e]
  linear_combination -((1-X)*(1-X)^(p-1))*he

lemma twist_eq (p : ℕ) (hp : p.Prime) (s : R) (h : (p:R)+2*s=0) (hs : s^2=0)
    (g : R[X]) :
    L2 s (twist R p*g) = twist R p*Lg s g +
      24*C s*(U R p-1)*(2*X*derivative g+g) := by
  have hx := Udiff p hp s h
  have hd := congrArg derivative hx
  simp only [derivative_mul,map_sub,derivative_one,derivative_X,derivative_C,derivative_ofNat,
    zero_mul,zero_add,zero_sub] at hd
  have hz : C s*derivative (U R p)=0 := by
    have hz' : C s ^ 2=0 := by rw [← map_pow,hs,map_zero]
    have he := congrArg C h
    simp only [map_add,map_mul,map_natCast,map_ofNat,map_zero] at he
    unfold U
    rw [derivative_pow,map_natCast,map_sub,derivative_one,derivative_X]
    linear_combination -C s*(1-X)^(p-1)*he + 2*(1-X)^(p-1)*hz'
  simp only [L2,Lg,twist,den,lin,derivative_mul,map_add,derivative_ofNat,zero_add]
  linear_combination 16*X*g*hd +
    (32*X*derivative g+16*g)*hx + 16*g*hz

end
end SunH

namespace SunH
variable {R : Type*} [CommRing R]

lemma L2_sub (s : R) (a b : R[X]) : L2 s (a-b) = L2 s a - L2 s b := by
  simp only [L2,map_sub]
  ring

lemma L2_smul (s c : R) (a : R[X]) : L2 s (C c * a) = C c * L2 s a := by
  simp only [L2,derivative_C_mul]
  ring

lemma euler2 (s : R) (w : R[X]) :
    X*L2 s w = 16*(1-X)*(E (E w)-E w)+
      16*(1+C s)*lin R*E w-((3+16*C s)*X)*w := by
  simp only [L2,E,den,derivative_mul,derivative_X,one_mul]
  ring

lemma base_unique (p : ℕ) (s : R) (w : R[X]) (hw : X^p ∣ L2 s w) (h0 : w.coeff 0 = 0)
    (hu : ∀ n : ℕ, 0 < n → n < p → IsUnit (16*(n:R)*(n+s))) : X^p ∣ w := by
  apply X_pow_dvd_iff.mpr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h : n=0
    · rwa [h]
    have hz (i : ℕ) (hi : i < n) : w.coeff i=0 := ih i hi (by omega)
    have he (i : ℕ) (hi : i < n) : (E w).coeff i=0 := by rw [coeffE,hz i hi,mul_zero]
    have hu' (i : ℕ) (hi : i < n) : (E (E w)-E w).coeff i=0 := by simp [coeffE,hz i hi]
    have hg := X_pow_dvd_iff.mp (dvd_mul_of_dvd_right hw X) n hn
    rw [euler2,coeff_sub,coeff_add,lead _ _ hu',lead _ _ he,lead _ _ hz] at hg
    simp only [coeff_sub,coeffE] at hg
    simp [coeff_zero_eq_eval_zero,lin] at hg
    apply (hu n (by omega) hn).mul_left_cancel
    linear_combination hg
end SunH

namespace SunH
noncomputable section

def g0 (m : ℕ) (R : Type*) [CommRing R] := (gCoef m 0:R)

lemma vanishX (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    (X: (ZMod (p^2))[X])^p ∣
      C (4*g0 m (ZMod (p^2))) * series (b p m) p - twist (ZMod (p^2)) p*geom m (ZMod (p^2)) := by
  let R := ZMod (p^2)
  have hm0 : 0 < m := by have := hp.two_le; omega
  have h := shift p m hm
  rw [add_comm] at h
  have he : 2*(m:ZMod (p^2))+1+2*s0 p m=0 := by
    have e := congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
    push_cast at e
    linear_combination h-e
  apply base_unique p (s0 p m)
  · rw [L2_sub,L2_smul,gauss_b p m hp hm hm0,twist_eq p hp _ h (nil p m),
      GODE m (s0 p m) (nil p m) he,mul_zero,mul_zero,zero_add,zero_sub,dvd_neg]
    have hr : C (s0 p m)*rem R p=0 := by
      obtain ⟨z,hz⟩ := rem_dvd (R:=R) p hp
      have hq := congrArg (C : ZMod (p^2) →+* (ZMod (p^2))[X]) (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
      simp only [map_pow,map_natCast,map_zero] at hq
      rw [hz,s0,map_mul,map_natCast]
      linear_combination C (m:R)*z*hq
    have e : C (s0 p m)*(U R p-1) = X^p * (-C (s0 p m)) := by
      unfold U
      unfold rem at hr
      linear_combination -hr
    rw [mul_assoc 24,e]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _
  · have ha : eval 0 (series (b p m) p)=1 := by
      rw [← coeff_zero_eq_eval_zero,series_coeff,if_pos hp.pos]; simp [b]
    have hg : eval 0 (geom m R)=g0 m R := by
      rw [← coeff_zero_eq_eval_zero,geom,series_coeff,if_pos (by omega)]
      rfl
    rw [coeff_zero_eq_eval_zero,eval_sub,eval_mul,eval_C,ha,eval_mul,hg]
    simp [twist,U]
    ring
  intro n hn hl
  have h2 := SunPlus.unit_p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
    (show 0 < 2 by decide) (by omega)
  have hu := SunPlus.unit_p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)) hn hl
  push_cast at h2
  rw [show (16:R)=2^4 by norm_num]
  exact ((h2.pow 4).mul hu).mul (shift_unit p m n hp hn hl)

end
end SunH

namespace SunH
noncomputable section
variable {R : Type*} [CommRing R]

def qp (R : Type*) [CommRing R] (m : ℕ) : R[X] := (-4:R[X])^m * geom m R ^ 2

lemma rem_sq (p : ℕ) (hp : p.Prime) (hz : (p:R)^2=0) :
    rem R p ^ 2=0 ∧ (p:R[X])*rem R p=0 := by
  have hh : (p:R[X])^2=0 := by
    simpa only [map_pow,map_natCast,map_zero] using congrArg C hz
  obtain ⟨z,hz⟩ := rem_dvd (R:=R) p hp
  rw [hz,mul_pow,← mul_assoc,← pow_two,hh,zero_mul,zero_mul]
  exact ⟨rfl,rfl⟩

lemma mod_twist (p : ℕ) (hp : p.Prime) (hz : (p:R)^2=0) :
    X^p ∣ twist R p ^2-8*(1+U R p) := by
  have h := (rem_sq p hp hz).1
  unfold rem at h
  unfold twist U
  use 2-2*(1-X)^p-X^p
  linear_combination h

lemma to_square (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    (X:(ZMod (p^2))[X])^p ∣
    16*(C (g0 m (ZMod (p^2)))^2*series (b p m) p ^2)-
      8*(1+U (ZMod (p^2)) p)*geom m (ZMod (p^2))^2 := by
  let R := ZMod (p^2)
  let r := C (g0 m R)
  let y := series (b p m) p
  let z := geom m R
  let h := twist R p
  have H : (X:R[X])^p ∣ 4*r*y-h*z := by
    simpa only [map_mul,map_ofNat] using vanishX p m hp hm
  obtain ⟨u,hu⟩ := H
  obtain ⟨v,hv⟩ := mod_twist p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
  use (4*r*y+h*z)*u + v*z^2
  change 16*(r^2*y^2)-8*(1+U R p)*z^2=_
  change h^2-8*(1+U R p)=X^p*v at hv
  linear_combination (4*r*y+h*z)*hu + z^2*hv

lemma g0_sq (m : ℕ) : (g0 m R)^2=(Nat.centralBinom m:R)^2 := by
  rw [g0,gCoef,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,Int.cast_mul,
    Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,mul_pow,
    ← pow_mul (-1:R),mul_comm m 2,pow_mul,neg_sq,one_pow,one_pow,one_mul]

lemma reduce_X (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    (X:(ZMod (p^2))[X])^p ∣
      2*A (s0 p m) (q p m) m - (1+U (ZMod (p^2)) p)*qp (ZMod (p^2)) m := by
  let R := ZMod (p^2)
  have hu := SunPlus.unit_p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
    (show 0 < 2 by decide) (by have := hp.two_le;omega)
  have h8 : IsUnit (8:(ZMod (p^2))[X]) := by
    simpa only [map_pow,map_natCast,Nat.cast_ofNat,map_ofNat,show (2:(ZMod (p^2))[X])^3=8 by norm_num]
      using (hu.pow 3).map C
  have hl : SunPlus.T (ZMod (p^2)) p (2*m) = 1 := by
    rw [SunPlus.T,show range p=range (2*m+1) by rw [hm],sum_range_succ]
    have e (i : ℕ) (hi : i ∈ range (2*m)) : SunPlus.B (ZMod (p^2)) (2*m) i = 0 := by
      simp [SunPlus.B,Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
    rw [sum_eq_zero e]
    simp [SunPlus.B]
  have hx : C (Xc p m) = (-4:R[X])^m*C (g0 m R)^2 := by
    unfold R
    rw [Xc,SunPlus.X,hl,mul_one,← map_pow,g0_sq,map_mul,map_pow,map_neg,map_ofNat]
  apply h8.dvd_mul_left.mp
  rw [standard p m hp hm,hx,qp]
  obtain ⟨z,hz⟩ := to_square p m hp hm
  use (-4:R[X])^m*z
  linear_combination (-4:R[X])^m * hz

end
end SunH

namespace SunH
noncomputable section
variable {R : Type*} [CommRing R]

lemma spec_deg (P : R[X]) : (P.comp (1-X)).natDegree ≤ P.natDegree := by
  apply natDegree_comp_le.trans
  have h : (1-X:R[X]).natDegree ≤ 1 := natDegree_sub_le _ _ |>.trans
    (max_le (by simp) natDegree_X_le)
  exact (Nat.mul_le_mul_left P.natDegree h).trans_eq (Nat.mul_one P.natDegree)

lemma spec_spec (P : R[X]) : (P.comp (1-X)).comp (1-X) = P := by
  rw [comp_assoc,sub_comp,one_comp,X_comp,sub_sub_cancel,comp_X]

lemma spec_dvd {P Q : R[X]} (h : P ∣ Q) : P.comp (1-X) ∣ Q.comp (1-X) := by
  obtain ⟨z,rfl⟩ := h
  rw [mul_comp]
  exact dvd_mul_right _ _

lemma small_zero (P : R[X]) (p : ℕ) (hp : P.natDegree < p) (hd : X^p ∣ P) :
    P=0 := by
  ext i
  rw [coeff_zero]
  by_cases hi : i < p
  · exact X_pow_dvd_iff.mp hd i hi
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma symmetric_zero (P : R[X]) (p : ℕ) (hp : P.natDegree < 2*p) (hd : X^p ∣ P)
    (hs : P.comp (1-X) = P) : P=0 := by
  nontriviality R
  have hc : IsCoprime (1-X:R[X]) X := ⟨1,1,by ring⟩
  have h := spec_dvd hd
  rw [hs,pow_comp,X_comp] at h
  obtain ⟨z,rfl⟩ := hd
  by_cases hz : z=0
  · rw [hz,mul_zero]
  rw [natDegree_X_pow_mul p hz] at hp
  have he := spec_dvd (hc.pow.dvd_of_dvd_mul_left h : (1-X)^p ∣ z)
  rw [pow_comp,sub_comp,one_comp,X_comp,sub_sub_cancel] at he
  have hh := small_zero _ p ((spec_deg z).trans_lt (by omega)) he
  have h' := congrArg (fun q : R[X] => q.comp (1-X)) hh
  rw [spec_spec,zero_comp] at h'
  rw [h',mul_zero]

lemma deg_lit (c : ℕ) (P : R[X]) : ((c:R[X])*P).natDegree ≤ P.natDegree := by
  rw [← C_eq_natCast]
  exact natDegree_C_mul_le _ _

lemma degU (p : ℕ) : (U R p).natDegree ≤ p := by
  apply natDegree_pow_le.trans
  have h : (1-X:R[X]).natDegree ≤ 1 := natDegree_sub_le _ _ |>.trans
    (max_le (by simp) natDegree_X_le)
  exact (Nat.mul_le_mul_left p h).trans_eq (Nat.mul_one _)

lemma bound (P Q : R[X]) (p : ℕ) (hP : P.natDegree < p) (hQ : Q.natDegree < p) :
    (2*P - ((1+U R p-X^p)*Q+2*X^p*Q.comp (1-X))).natDegree < 2*p := by
  have h1 : (1+U R p-X^p).natDegree ≤ p :=
    natDegree_sub_le _ _ |>.trans (max_le (natDegree_add_le _ _ |>.trans
      (max_le (by simp) (degU p))) (natDegree_X_pow_le p))
  have h2 : (2*X^p:R[X]).natDegree ≤ p := by
    simpa only [Nat.cast_ofNat] using (deg_lit 2 (X^p:R[X])).trans (natDegree_X_pow_le p)
  have h3 : (2*P).natDegree ≤ P.natDegree := by simpa using deg_lit 2 P
  apply (natDegree_sub_le _ _).trans_lt
  apply max_lt (by omega)
  apply (natDegree_add_le _ _).trans_lt
  apply max_lt <;> apply natDegree_mul_le.trans_lt
  · omega
  · have := spec_deg Q; omega

end
end SunH

namespace SunH
noncomputable section
variable {R : Type*} [CommRing R]

lemma lower (P Q : R[X]) (p : ℕ) (hp : p.Prime) (hz : (p:R)^2=0)
    (hu : IsUnit (2:R)) (hP : P.natDegree < p) (hQ : Q.natDegree < p)
    (hd : X^p ∣ 2*P-(1+U R p)*Q) : (p:R[X])*(P-Q)=0 := by
  apply small_zero _ p
  · apply (deg_lit _ _).trans_lt
    exact (natDegree_sub_le _ _).trans_lt (max_lt hP hQ)
  have hu' : IsUnit (2:R[X]) := by simpa only [map_ofNat] using hu.map C
  apply hu'.dvd_mul_left.mp
  obtain ⟨z,hz'⟩ := hd
  have h := (rem_sq p hp hz).2
  unfold rem at h
  unfold U at hz'
  use (p:R[X])*(z-Q)
  linear_combination (p:R[X])*hz' - Q*h

lemma reflect (P Q : R[X]) (p : ℕ) (hp : p.Prime) (hz : (p:R)^2=0)
    (hu : IsUnit (2:R)) (hP : P.natDegree < p) (hQ : Q.natDegree < p)
    (hd : X^p ∣ 2*P-(1+U R p)*Q) (he : P.comp (1-X) = P) :
    2*P = (1+U R p-X^p)*Q+2*X^p*Q.comp (1-X) := by
  have hl := lower P Q p hp hz hu hP hQ hd
  have hj := congrArg (fun q : R[X] => q.comp (1-X)) hl
  change ((p:R[X])*(P-Q)).comp (1-X) = (0:R[X]).comp (1-X) at hj
  rw [mul_comp,natCast_comp,sub_comp,he,zero_comp] at hj
  obtain ⟨z,hz⟩ := rem_dvd (R:=R) p hp
  have hk : rem R p * (Q-Q.comp (1-X))=0 := by
    rw [hz]
    linear_combination z*hj - z*hl
  apply sub_eq_zero.mp
  apply symmetric_zero _ p (bound _ _ _ hP hQ)
  · obtain ⟨v,hv⟩ := hd
    use v+Q-2*Q.comp (1-X)
    linear_combination hv
  rw [sub_comp,mul_comp,ofNat_comp,he,add_comp,mul_comp,sub_comp,add_comp,one_comp,
      mul_comp,mul_comp,ofNat_comp,pow_comp,X_comp,spec_spec]
  unfold U
  rw [pow_comp,sub_comp,one_comp,X_comp,sub_sub_cancel]
  unfold rem at hk
  linear_combination hk

lemma degreeQ (m : ℕ) : (qp R m).natDegree ≤ 2*m := by
  have h : (geom m R).natDegree ≤ m/2 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [geom,series_coeff,if_neg (by omega)]
  rw [qp,show (-4:R[X])^m=C ((-4:R)^m) by rw [map_pow,map_neg,map_ofNat]]
  apply (natDegree_C_mul_le _ _).trans
  apply natDegree_pow_le.trans
  omega

lemma symmetryA (s : R) (q : ℕ → R) (m : ℕ) :
    (A s q m).comp (1-X)=A s q m := by
  let H : R[X] →+* R[X] := compRingHom (1-X)
  change H (A s q m) = _
  rw [A,map_sum]
  apply sum_congr rfl
  intro i _
  change (C (q i)*den R^i).comp (1-X)=_
  rw [mul_comp,C_comp,pow_comp,den,mul_comp,sub_comp,one_comp,X_comp,sub_sub_cancel,
    mul_comm (1-X)]

end
end SunH

namespace SunH
noncomputable section

lemma evalQ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : S) (m : ℕ) :
    (qp R m).eval₂ f t = Q S m t := by
  simp only [qp,Q,G,geom,series,eval₂_mul,eval₂_pow,eval₂_neg,eval₂_ofNat,eval₂_finsetSum,
    eval₂_X,eval₂_C]
  simp only [map_intCast]
  simp only [gCoef,Int.cast_mul,Int.cast_pow,Int.cast_neg,
    Int.cast_one,Int.cast_natCast]

lemma eq_P (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    {S : Type*} [CommRing S] (ι : ZMod (p^2) →+* S) (t : S) (ht : 16*t*(1-t) = -1) :
    (A (s0 p m) (q p m) m).eval₂ ι t = ∑ n ∈ range p, (OeisA179524.a n:S) := by
  rw [value p m hp hm ι t ht,standard p m hp hm,eval₂_mul,eval₂_C,eval₂_pow]

theorem to_quartic (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    {S : Type*} [CommRing S] (h0 : (p:S)^2=0) (t : S) (ht : 16*t*(1-t) = -1) :
    2*(∑ n ∈ Finset.range p, (OeisA179524.a n:S)) =
      (1+(1-t)^p-t^p)*Q S m t + 2*t^p*Q S m (1-t) := by
  let ι := ZMod.castHom (m:=ringChar S)
    (ringChar.dvd (show ((p^2:ℕ):S)=0 by rw [Nat.cast_pow,h0])) S
  have hu := SunPlus.unit_p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
    (show 0 < 2 by decide) (by have := hp.two_le;omega)
  push_cast at hu
  have hQ := degreeQ (R:=ZMod (p^2)) m
  have hP : (A (s0 p m) (q p m) m).natDegree ≤ 2*m :=
    natDegree_le_iff_coeff_eq_zero.mpr (A_bound _ _ _)
  have e := reflect _ _ p hp (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)) hu
    (hP.trans_lt (by omega)) (hQ.trans_lt (by omega)) (reduce_X p m hp hm) (symmetryA _ _ _)
  have h := congrArg (fun P : (ZMod (p^2))[X] => P.eval₂ ι t) e
  simpa only [eval₂_mul,eval₂_ofNat,eq_P p m hp hm ι t ht,eval₂_add,eval₂_sub,
    eval₂_one, U, eval₂_pow,eval₂_X,eval₂_comp,evalQ] using h

end
end SunH

end

noncomputable section
open PowerSeries

namespace JacCM
variable {K : Type} [Field K] [CharZero K]

def f (b : K) (x : PowerSeries K) : PowerSeries K :=
  1 + 4 * x^2 + C b * x^4

structure JacLog (b : K) where
  L : PowerSeries K
  zero : L.constantCoeff = 0
  one : L.coeff 1 = 1
  eqn : (derivative K L)^2 * f b X = 1

variable {b c : K}

def R (l : JacLog b) (g : JacLog c) (u : K) : PowerSeries K :=
  (g.L.substInvOfIsUnit (by rw [g.one]; exact isUnit_one)).subst (C u * l.L)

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

noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] {b c : K}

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

private theorem sc_zero (l : JacLog b) (u : K) :
    (C u * l.L).constantCoeff = 0 := by simp [l.zero]

theorem R_zero (l : JacLog b) (g : JacLog c) (u : K) : (R l g u).constantCoeff = 0 := by
  unfold R
  rw [cc_sub (sc_zero l u), constantCoeff_substInvOfIsUnit]

theorem R_eq (l : JacLog b) (g : JacLog c) (u : K) : g.L.subst (R l g u) = C u * l.L := by
  have hg := HasSubst.of_constantCoeff_zero' (sc_zero l u)
  have hu : IsUnit (g.L.coeff 1) := by rw [g.one]; exact isUnit_one
  unfold R
  rw [← subst_comp_subst_apply (HasSubst.substInvOfIsUnit g.L hu) hg,
      subst_substInvOfIsUnit_right _ g.zero, subst_X hg]

private theorem R_of_eq (l : JacLog b) (g : JacLog c) (u : K) (w : PowerSeries K)
    (hw : w.constantCoeff = 0) (h : g.L.subst w = C u * l.L) : w = R l g u := by
  have hu : IsUnit (g.L.coeff 1) := by rw [g.one]; exact isUnit_one
  have hg := HasSubst.of_constantCoeff_zero' hw
  unfold R
  rw [← h, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' g.zero) hg,
      subst_substInvOfIsUnit_left _ g.zero hu, subst_X hg]

private theorem sub_diffeq (g : JacLog c) (w : PowerSeries K) (hw : w.constantCoeff = 0) :
    ((derivative K g.L).subst w : PowerSeries K)^2 * f c w = 1 := by
  have ha := HasSubst.of_constantCoeff_zero' hw
  let hom : PowerSeries K →ₐ[K] PowerSeries K := substAlgHom ha
  have hh (g : PowerSeries K) : hom g = g.subst w := congrFun (coe_substAlgHom ha) g
  have hx : hom X = w := (hh X).trans (subst_X ha)
  have hc : hom (C c) = C c := (hh (C c)).trans (subst_C c)
  have he := congrArg hom g.eqn
  simp only [f, map_mul, map_add, map_one, map_pow, map_ofNat, hx, hc] at he
  rw [hh] at he
  exact he

def Y (l : JacLog b) (g : JacLog c) (u : K) : PowerSeries K :=
  ((derivative K g.L).subst (R l g u) : PowerSeries K)⁻¹

theorem Y_cc (l : JacLog b) (g : JacLog c) (u : K) : (Y l g u).constantCoeff = 1 := by
  rw [Y, constantCoeff_inv, cc_sub (R_zero l g u), cc_diff, g.one, inv_one]

private theorem Y_mul (l : JacLog b) (g : JacLog c) (u : K) :
    (derivative K g.L).subst (R l g u) * Y l g u = (1 : PowerSeries K) := by
  apply PowerSeries.mul_inv_cancel
  rw [cc_sub (R_zero l g u), cc_diff, g.one]
  exact one_ne_zero

theorem Y_sq (l : JacLog b) (g : JacLog c) (u : K) : Y l g u ^ 2 = f c (R l g u) := by
  calc
    _ = (((derivative K g.L).subst (R l g u) : PowerSeries K)^2 *
          f c (R l g u)) * Y l g u ^ 2 := by rw [sub_diffeq g _ (R_zero l g u), one_mul]
    _ = ((derivative K g.L).subst (R l g u) * Y l g u : PowerSeries K)^2 *
          f c (R l g u) := by ring
    _ = _ := by rw [Y_mul, one_pow, one_mul]

theorem R_diff (l : JacLog b) (g : JacLog c) (u : K) :
    derivative K (R l g u) = C u * derivative K l.L * Y l g u := by
  have he := congrArg (derivative K) (R_eq l g u)
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' (R_zero l g u)),
      Derivation.leibniz, derivative_C, smul_eq_mul, smul_zero, add_zero] at he
  rw [← he, mul_right_comm, Y_mul, one_mul]

theorem R_one (l : JacLog b) (g : JacLog c) (u : K) : (R l g u).coeff 1 = u := by
  rw [← cc_diff, R_diff]
  simp [Y_cc, cc_diff, l.one]

theorem R_target (l : JacLog b) (g : JacLog c) (u : K) :
    (derivative K (R l g u))^2 * f b X = C u ^ 2 * f c (R l g u) := by
  rw [R_diff, mul_pow, mul_pow, Y_sq]
  linear_combination C u^2 * f c (R l g u) * l.eqn

variable [CharZero K]

theorem R_uniq (l : JacLog b) (g : JacLog c) (u : K) (w : PowerSeries K)
    (hw : w.constantCoeff = 0) (h1 : w.coeff 1 = u)
    (he : (derivative K w)^2 * f b X = C u ^ 2 * f c w) : w = R l g u := by
  have ha := HasSubst.of_constantCoeff_zero' hw
  apply R_of_eq l g u w hw
  apply derivative.ext
  · rw [derivative_subst ha, Derivation.leibniz, derivative_C, smul_eq_mul, smul_zero, add_zero]
    have hs : ((derivative K g.L).subst w * derivative K w : PowerSeries K)^2 =
        (C u * derivative K l.L)^2 := by
      calc
        _ = ((derivative K g.L).subst w : PowerSeries K)^2 *
              ((derivative K w)^2 * f b X) * (derivative K l.L)^2 := by
              rw [mul_pow]
              linear_combination -(((derivative K g.L).subst w : PowerSeries K)^2 *
                (derivative K w)^2) * l.eqn
        _ = _ := by
          rw [he, mul_pow]
          linear_combination C u^2 * (derivative K l.L)^2 * sub_diffeq g w hw
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h
    · exact h
    · have hn := congrArg (constantCoeff (R := K)) h
      simp only [map_mul, map_neg, constantCoeff_C, cc_sub hw, cc_diff, h1, g.one, l.one,
        one_mul, mul_one] at hn
      have hu : u = 0 := by
        apply (mul_eq_zero.mp (show (2 : K) * u = 0 from by linear_combination hn)).resolve_left
        norm_num
      rw [h, hu, map_zero, zero_mul, neg_zero]
  · rw [cc_sub hw, g.zero, sc_zero]
end JacCM
end
noncomputable section
open PowerSeries
namespace JacCM
variable {S : Type} [CommRing S]

private def addPoly (c x y A B : S) : S :=
  (A*B+4*x*y)*(1+c*x^2*y^2) + 2*c*x*y*(x^2+y^2)

private theorem addPoly_sq (c x y A B : S)
    (hA : A^2 = 1 + 4*x^2 + c*x^4) (hB : B^2 = 1 + 4*y^2 + c*y^4) :
    addPoly c x y A B ^ 2 =
      (1-c*x^2*y^2)^4 + 4*(x*B+y*A)^2*(1-c*x^2*y^2)^2 + c*(x*B+y*A)^4 := by
  have hN : (x*B+y*A)^2 =
      (x^2+y^2)*(1+c*x^2*y^2)+2*x*y*(A*B+4*x*y) := by
    linear_combination y^2 * hA + x^2 * hB
  have hU : (A*B+4*x*y)^2 - c*(x^2+y^2)^2 =
      (1-c*x^2*y^2)^2 + 4*(x*B+y*A)^2 := by
    linear_combination (B^2-4*y^2) * hA + (1+c*x^4) * hB
  calc
    _ = ((A*B+4*x*y)^2 - c*(x^2+y^2)^2)*(1-c*x^2*y^2)^2 + c*(x*B+y*A)^4 := by
      rw [show (x*B+y*A)^4 = ((x*B+y*A)^2)^2 from by ring, hN]
      unfold addPoly
      ring
    _ = _ := by rw [hU]; ring

private theorem addPoly_diff (c x y A B a b : S)
    (hA : A^2 = 1 + 4*x^2 + c*x^4) (hB : B^2 = 1 + 4*y^2 + c*y^4) :
    (x * b * (4*y+2*c*y^3) + B * (a*A) + (y * a * (4*x+2*c*x^3) + A * (b*B))) *
      (1-c*x^2*y^2) - (x*B+y*A)*(-(c*x^2 * (2*y*(b*B)) + y^2 * (c * (2*x*(a*A))))) =
      (a+b) * addPoly c x y A B := by
  unfold addPoly
  linear_combination 2*a*c*x*y^3 * hA + 2*b*c*x^3*y * hB

end JacCM
end
noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] [CharZero K] {b c : K}

theorem Y_diff (l : JacLog b) (g : JacLog c) (u : K) :
    derivative K (Y l g u) =
      C u * derivative K l.L * (4*R l g u + 2*C c*(R l g u)^3) := by
  have hY : Y l g u ≠ 0 := by
    intro hz
    have h := Y_cc l g u
    rw [hz, map_zero] at h
    exact zero_ne_one h
  have hc : derivative K (4 : PowerSeries K) = 0 := by
    rw [← map_ofNat (C (R := K)) 4, derivative_C]
  have h := congrArg (derivative K) (Y_sq l g u)
  simp only [f, derivative_pow, map_add, derivative_one, Derivation.leibniz, hc,
      derivative_C, smul_zero, add_zero, smul_eq_mul, R_diff] at h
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

private theorem add_diff (l : JacLog b) (g : JacLog c) (u v : K) (Z : PowerSeries K)
    (he : Z * (1 - C c * R l g u^2 * R l g v^2) = R l g u * Y l g v + R l g v * Y l g u) :
    derivative K Z * (1 - C c * R l g u^2 * R l g v^2)^2 =
      C (u+v) * derivative K l.L *
        addPoly (C c) (R l g u) (R l g v) (Y l g u) (Y l g v) := by
  rw [quotient_diff _ _ _ he, map_add, map_sub, derivative_one, zero_sub]
  simp only [Derivation.leibniz, smul_eq_mul, derivative_pow, R_diff, Y_diff, derivative_C, mul_zero, add_zero]
  norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [map_add, add_mul _ _ (derivative K l.L), ← mul_assoc (R l g u) (C v * _),
      ← mul_assoc (R l g v) (C u * _)]
  exact addPoly_diff _ _ _ _ _ _ _ (Y_sq l g u) (Y_sq l g v)
end JacCM
end
noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] [CharZero K] {b c : K}

private theorem add_uniq (l : JacLog b) (g : JacLog c) (u : K) (Z D Q : PowerSeries K)
    (hz : Z.constantCoeff = 0) (hd : D.constantCoeff = 1) (hq : Q.constantCoeff = 1)
    (hdiff : derivative K Z * D^2 = C u * derivative K l.L * Q)
    (hsq : Q^2 = f c Z * D^4) : Z = R l g u := by
  have hD : D ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact zero_ne_one hd
  apply R_uniq l g u Z hz
  · have h := congrArg (constantCoeff (R := K)) hdiff
    simpa only [map_mul, cc_diff, map_pow, hd, hq, l.one, constantCoeff_C, one_pow, mul_one] using h
  · apply mul_right_cancel₀ (pow_ne_zero 4 hD)
    calc
      _ = (derivative K Z * D^2)^2 * f b X := by ring
      _ = _ := by
        rw [hdiff, mul_pow, mul_pow, hsq]
        linear_combination C u^2 * (f c Z * D^4) * l.eqn

omit [CharZero K] in
private theorem add_cc (l : JacLog b) (g : JacLog c) (u v : K) :
    (1 - C c * R l g u^2 * R l g v^2).constantCoeff = 1 := by
  simp [R_zero]

theorem R_add (l : JacLog b) (g : JacLog c) (u v : K) :
    R l g (u+v) * (1 - C c * R l g u^2 * R l g v^2) = R l g u * Y l g v + R l g v * Y l g u := by
  let D := 1 - C c * R l g u^2 * R l g v^2
  let N := R l g u * Y l g v + R l g v * Y l g u
  let Z := N * D⁻¹
  let Q := addPoly (C c) (R l g u) (R l g v) (Y l g u) (Y l g v)
  have hd : D.constantCoeff = 1 := add_cc l g u v
  have he : Z * D = N := by
    rw [show Z = N * D⁻¹ from rfl, mul_assoc, PowerSeries.inv_mul_cancel D (by rw [hd]; exact one_ne_zero), mul_one]
  have hz : Z.constantCoeff = 0 := by simp [Z, N, R_zero]
  have hq : Q.constantCoeff = 1 := by simp [Q, addPoly, R_zero, Y_cc]
  have hsq : Q^2 = f c Z * D^4 := by
    have h : Q^2 = D^4 + 4*N^2*D^2 + C c*N^4 :=
      addPoly_sq _ _ _ _ _ (Y_sq l g u) (Y_sq l g v)
    rw [h, ← he, f]
    ring
  have hr := add_uniq l g (u+v) Z D Q hz hd hq (add_diff l g u v Z he) hsq
  rw [← hr]
  exact he

theorem R_neg (l : JacLog b) (g : JacLog c) (u : K) : R l g (-u) = -R l g u := by
  symm
  apply R_uniq l g (-u) (-R l g u)
  · rw [map_neg, R_zero, neg_zero]
  · rw [map_neg, R_one]
  · rw [map_neg, neg_sq, map_neg, neg_sq, R_target]
    unfold f; ring

theorem Y_neg (l : JacLog b) (g : JacLog c) (u : K) : Y l g (-u) = Y l g u := by
  have h : Y l g (-u)^2 = Y l g u^2 := by rw [Y_sq, Y_sq, R_neg]; unfold f; ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
  · exact h
  · have hh := congrArg (constantCoeff (R := K)) h
    rw [map_neg, Y_cc, Y_cc] at hh
    have hh' : (2 : K) = 0 := by linear_combination hh
    norm_num at hh'

theorem R_sub (l : JacLog b) (g : JacLog c) (u v : K) :
    R l g (u-v) * (1 - C c * R l g u^2 * R l g v^2) = R l g u * Y l g v - R l g v * Y l g u := by
  simpa only [R_neg, Y_neg, neg_sq, neg_mul, sub_eq_add_neg] using R_add l g u (-v)

theorem R_prod (l : JacLog b) (g : JacLog c) (u v : K) :
    R l g (u+v) * R l g (u-v) * (1 - C c * R l g u^2 * R l g v^2) = R l g u^2 - R l g v^2 := by
  have hn : 1 - C c * R l g u^2 * R l g v^2 ≠ 0 := by
    intro h
    have hh := add_cc l g u v
    rw [h, map_zero] at hh
    exact zero_ne_one hh
  apply mul_right_cancel₀ hn
  rw [mul_right_comm (R l g (u+v)) (R l g (u-v)), mul_assoc (R l g (u+v) * _), R_add, R_sub]
  have hu := Y_sq l g u
  have hv := Y_sq l g v
  unfold f at hu hv
  linear_combination R l g u^2 * hv - R l g v^2 * hu

theorem R_sum (l : JacLog b) (g : JacLog c) (u v : K) :
    (R l g (u+v)^2 + R l g (u-v)^2) * (1 - C c * R l g u^2 * R l g v^2)^2 =
      2 * (R l g u^2 * f c (R l g v) + R l g v^2 * f c (R l g u)) := by
  rw [add_mul, ← mul_pow (R l g (u+v)), ← mul_pow (R l g (u-v)), R_add, R_sub, ← Y_sq l g u, ← Y_sq l g v]
  ring
end JacCM
end

noncomputable section
open Finset
namespace JacCM

private def gentry (K : Type) [Field K] (m k : ℕ) : K :=
  (-1:K)^(m-k) * (Nat.centralBinom (m-k) : K) * ((m-k).choose k : K)

variable {K : Type} [Field K] [CharZero K]

private theorem gentry_rec (m k : ℕ) :
    ((m:K)+2)*gentry K (m+2) (k+1) + (4*(m:K)+6)*gentry K (m+1) (k+1) +
      4*((m:K)+1)*gentry K m k = 0 := by
  unfold gentry
  by_cases hk : m < k
  · rw [Nat.choose_eq_zero_of_lt (show m+2-(k+1) < k+1 by omega),
        Nat.choose_eq_zero_of_lt (show m+1-(k+1) < k+1 by omega),
        Nat.choose_eq_zero_of_lt (show m-k < k by omega)]
    simp
  obtain ⟨n, rfl⟩ : ∃ n, m=n+k := ⟨m-k, by omega⟩
  have hc := congrArg (Nat.cast : ℕ → K) (Nat.succ_mul_centralBinom_succ n)
  have hd := congrArg (Nat.cast : ℕ → K) (Nat.add_one_mul_choose_eq n k)
  rw [Nat.choose_succ_succ'] at hd
  rw [show n+k+2-(k+1)=n+1 by omega, show n+k+1-(k+1)=n by omega,
      show n+k-k=n by omega, pow_succ, Nat.choose_succ_succ']
  push_cast at hc hd ⊢
  have hn : (n:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  apply mul_left_cancel₀ hn
  linear_combination
    (-1:K)^n * (-((n:K)+k+2) * ((n.choose k:K)+(n.choose (k+1):K)) * hc -
      2*(Nat.centralBinom n:K)*hd)

omit [CharZero K] in
private theorem gentry_init (m : ℕ) :
    ((m:K)+2)*gentry K (m+2) 0 + (4*(m:K)+6)*gentry K (m+1) 0 = 0 := by
  have hc := congrArg (Nat.cast : ℕ → K) (Nat.succ_mul_centralBinom_succ (m+1))
  push_cast at hc
  simp only [gentry, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    show m+2=m+1+1 from rfl, pow_succ]
  linear_combination (-1:K)^m * hc

omit [CharZero K] in
private theorem g_pad (m M : ℕ) (h : m/2 < M) (t : K) :
    SunH.G K m t = ∑ k ∈ range M, gentry K m k * t^k := by
  unfold SunH.G
  change (∑ k ∈ range (m/2+1), gentry K m k * t^k) = _
  refine sum_subset (range_mono h) ?_
  intro k _ hk
  rw [mem_range] at hk
  rw [gentry, Nat.choose_eq_zero_of_lt (show m-k < k by omega)]
  simp

omit [CharZero K] in
private theorem g_peel (m M : ℕ) (h : m/2 ≤ M) (t : K) :
    SunH.G K m t =
      (∑ k ∈ range M, gentry K m (k+1) * t^(k+1)) + gentry K m 0 := by
  rw [g_pad m (M+1) (by omega), sum_range_succ', pow_zero, mul_one]

private theorem g_recur (m : ℕ) (t : K) :
    ((m:K)+2)*SunH.G K (m+2) t + (4*(m:K)+6)*SunH.G K (m+1) t +
      4*((m:K)+1)*t*SunH.G K m t = 0 := by
  have h : ∑ k ∈ range (m+2),
      (((m:K)+2)*(gentry K (m+2) (k+1)*t^(k+1)) +
       (4*(m:K)+6)*(gentry K (m+1) (k+1)*t^(k+1)) +
       4*((m:K)+1)*t*(gentry K m k*t^k)) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    rw [pow_succ]
    linear_combination (t^k*t)*gentry_rec (K:=K) m k
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [g_peel (m+2) (m+2) (by omega), g_peel (m+1) (m+2) (by omega),
      g_pad m (m+2) (by omega)]
  linear_combination h + gentry_init (K:=K) m

end JacCM
end
noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] [CharZero K]

private def leglog (b : K) : PowerSeries K :=
  PowerSeries.mk fun n => if n % 2 = 1 then
    SunH.G K (n/2) (b/4) / n else 0

private theorem leglog_odd (b : K) (m : ℕ) :
    ((2*m+1:ℕ):K) * (leglog b).coeff (2*m+1) =
      SunH.G K m (b/4) := by
  rw [leglog, coeff_mk, if_pos (by omega), show (2*m+1)/2 = m by omega, mul_comm]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))

omit [CharZero K] in
private theorem leglog_even (b : K) (m : ℕ) : (leglog b).coeff (2*m) = 0 := by
  rw [leglog, coeff_mk, if_neg (by omega)]

private theorem legdiff_even (b : K) (m : ℕ) :
    (derivative K (leglog b)).coeff (2*m) = SunH.G K m (b/4) := by
  rw [coeff_derivative, ← leglog_odd, Nat.cast_add, Nat.cast_one, mul_comm]

omit [CharZero K] in
private theorem legdiff_odd (b : K) (m : ℕ) :
    (derivative K (leglog b)).coeff (2*m+1) = 0 := by
  rw [coeff_derivative, show 2*m+1+1 = 2*(m+1) by omega, leglog_even, zero_mul]

private theorem legdiff_initial (b : K) :
    (derivative K (leglog b)).coeff 0 = 1 ∧
    (derivative K (leglog b)).coeff 1 = 0 ∧
    (derivative K (leglog b)).coeff 2 = -2 ∧
    (derivative K (leglog b)).coeff 3 = 0 := by
  refine ⟨?_, legdiff_odd b 0, ?_, legdiff_odd b 1⟩
  · rw [show 0 = 2 * (0:ℕ) by rfl, legdiff_even]
    simp [SunH.G]
  · change (derivative K (leglog b)).coeff (2*1) = -2
    rw [legdiff_even]
    norm_num [SunH.G, Nat.centralBinom, Nat.choose]

private theorem coeff_euler (g : PowerSeries K) (n : ℕ) :
    (derivative K g * X).coeff n = (n:K) * g.coeff n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_mul_X, coeff_derivative, Nat.cast_succ, mul_comm]

/-- The quartic coefficient recurrence in differential form for the even series. -/
private theorem legdiff_ode (b : K) :
    let g := derivative K (leglog b)
    let e := derivative K g * X
    e + (C (4:K) * (e+g)) * X^2 + (C b * (e+g+g)) * X^4 = 0 := by
  intro g e
  obtain ⟨h0,h1,h2,h3⟩ := legdiff_initial b
  ext n
  rw [map_add, map_add, map_zero, coeff_mul_X_pow', coeff_mul_X_pow']
  by_cases hn : n < 4
  · interval_cases n <;>
      norm_num only [e, g, coeff_euler, coeff_C_mul, map_add, if_true, if_false, h0, h1, h2, h3] <;> ring
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m+4 := ⟨n-4, by omega⟩
  rw [if_pos (by omega), if_pos (by omega), show m+4-4 = m by omega,
    show m+4-2 = m+2 by omega]
  simp only [coeff_C_mul, map_add]
  dsimp only [e, g]
  simp only [coeff_euler]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = 2*k ∨ m = 2*k+1 := ⟨m/2, by omega⟩
  rcases hk with rfl|rfl
  · rw [show 2*k+4 = 2*(k+2) by omega, show 2*k+2 = 2*(k+1) by omega]
    simp only [legdiff_even]
    push_cast
    linear_combination 2 * g_recur k (b/4)
  · rw [show 2*k+1+4 = 2*(k+2)+1 by omega, show 2*k+1+2 = 2*(k+1)+1 by omega]
    simp [legdiff_odd]

private theorem legdiff_eqn (b : K) :
    (derivative K (leglog b))^2 * f b X = 1 := by
  let g := derivative K (leglog b)
  have h := legdiff_ode b
  change derivative K g * X + (C (4:K) * (derivative K g * X + g)) * X^2 +
    (C b * (derivative K g * X + g + g)) * X^4 = 0 at h
  rw [map_ofNat] at h
  have hc : derivative K (4 : PowerSeries K) = 0 := by
    rw [← map_ofNat (C (R := K)) 4, derivative_C]
  apply derivative.ext
  · change derivative K (g^2 * f b X) = derivative K 1
    apply mul_right_cancel₀ (X_ne_zero (R:=K))
    simp only [f, Derivation.leibniz, map_add, derivative_one, hc, derivative_C, smul_eq_mul,
      derivative_pow, derivative_X]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linear_combination 2 * g * h
  · have hc0 := (legdiff_initial b).1
    rw [coeff_zero_eq_constantCoeff] at hc0
    simp [f, hc0]

theorem mk_log (b : K) : ∃ l : JacLog b,
    (∀ m : ℕ, ((2*m+1:ℕ):K)*l.L.coeff (2*m+1) = SunH.G K m (b/4)) ∧
    ∀ m : ℕ, l.L.coeff (2*m) = 0 := by
  have h0 : (leglog b).constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    exact leglog_even b 0
  have h1 : (leglog b).coeff 1 = 1 := by
    simpa only [coeff_derivative, Nat.cast_zero, zero_add, mul_one] using
      (legdiff_initial b).1
  exact ⟨⟨leglog b, h0, h1, legdiff_eqn b⟩, leglog_odd b, leglog_even b⟩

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

private def quad (r s t : K) (a b : K[X]) : K[X] :=
  Polynomial.C r * b^2 + Polynomial.C s * (a*b) + Polynomial.C t * a^2

private lemma quad_deg {a b : K[X]} {m : ℕ} (r s t : K)
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) :
    (quad r s t a b).natDegree ≤ 2*m := by
  unfold quad
  refine (natDegree_add_le _ _).trans (max_le ?_
    ((natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le _ ha)))
  refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le _ hb)) ?_)
  rw [two_mul]
  exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le ha hb)

private lemma quad_coe {u : PowerSeries K} (r s t : K) (f : Frac u) :
    (quad r s t f.P f.Q : PowerSeries K) =
      (PowerSeries.C r + PowerSeries.C s * u + PowerSeries.C t * u^2) *
        (f.Q : PowerSeries K)^2 := by
  simp only [quad, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, ← f.heq]
  ring

private lemma sub_sq_deg {a b : K[X]} {m n : ℕ}
    (ha : a.natDegree ≤ m+n) (hb : b.natDegree ≤ m+n) :
    ((a-b)^2).natDegree ≤ 2*m + 2*n := by
  rw [← mul_add]
  exact natDegree_pow_le_of_le _ ((natDegree_sub_le _ _).trans (max_le ha hb))

private lemma mixed_deg {a b c d : K[X]} {m n : ℕ} (j : K)
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m)
    (hc : c.natDegree ≤ n) (hd : d.natDegree ≤ n) :
    (a*b*quad 1 4 j c d).natDegree ≤ 2*m + 2*n := by
  apply natDegree_mul_le_of_le _ (quad_deg 1 4 j hc hd)
  rw [two_mul]
  exact natDegree_mul_le_of_le ha hb

end HeightTools

theorem ht_add {x y u v : PowerSeries K} (j : K)
    (hx : IsRat x) (hy : IsRat y) (hu : IsRat u) (hv : IsRat v) (hn : 1 - C j*u*v ≠ 0)
    (hprod : x*y*(1-C j*u*v)^2=(u-v)^2)
    (hsum : (x+y)*(1-C j*u*v)^2 = 2*(u*(1+4*v+C j*v^2)+v*(1+4*u+C j*u^2))) :
    ht x + ht y ≤ 2 * ht u + 2 * ht v := by
  obtain ⟨l⟩ := hu.frac
  obtain ⟨r⟩ := hv.frac
  let z := (l.Q*r.Q-Polynomial.C j*(l.P*r.P))^2
  let A := (l.P*r.Q-l.Q*r.P)^2
  let B := Polynomial.C (2:K) * (l.P*l.Q*quad 1 4 j r.P r.Q + r.P*r.Q*quad 1 4 j l.P l.Q)
  let t := (l.Q : PowerSeries K)^2 * (r.Q : PowerSeries K)^2
  have hz : (z : PowerSeries K) = (1-C j*u*v)^2*t := by
    simp only [z, t, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_mul,
      ← l.heq, ← r.heq]
    ring
  have hA : (A : PowerSeries K) = (u-v)^2*t := by
    simp only [A, t, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_mul,
      ← l.heq, ← r.heq]
    ring
  have hB : (B : PowerSeries K) =
      2*(u*(1+4*v+C j*v^2)+v*(1+4*u+C j*u^2))*t := by
    simp only [B, t, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_C,
      quad_coe 1 4 j l, quad_coe 1 4 j r, ← l.heq, ← r.heq]
    simp only [map_one, map_ofNat]
    ring
  have ht0 : t ≠ 0 := mul_ne_zero
    (pow_ne_zero 2 (mt Polynomial.coe_eq_zero_iff.mp l.hQ))
    (pow_ne_zero 2 (mt Polynomial.coe_eq_zero_iff.mp r.hQ))
  have hlp : l.P.natDegree ≤ ht u := by rw [ht_eq l]; exact le_max_left _ _
  have hlq : l.Q.natDegree ≤ ht u := by rw [ht_eq l]; exact le_max_right _ _
  have hrp : r.P.natDegree ≤ ht v := by rw [ht_eq r]; exact le_max_left _ _
  have hrq : r.Q.natDegree ≤ ht v := by rw [ht_eq r]; exact le_max_right _ _
  refine pair_height hx.frac.some hy.frac.some A B z ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hz]
    exact mul_ne_zero (pow_ne_zero 2 hn) ht0
  · rw [hA, hz, ← mul_assoc, hprod]
  · rw [hB, hz, ← mul_assoc, hsum]
  · exact sub_sq_deg (Polynomial.natDegree_mul_le_of_le hlp hrq)
      (Polynomial.natDegree_mul_le_of_le hlq hrp)
  · refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_add_le _ _).trans (max_le (mixed_deg j hlp hlq hrp hrq) ?_))
    rw [add_comm]
    exact mixed_deg j hrp hrq hlp hlq

  · exact sub_sq_deg (Polynomial.natDegree_mul_le_of_le hlq hrq)
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_mul_le_of_le hlp hrp))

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

private lemma degree_five {a b : K[X]} {m : ℕ} (r s t : K)
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) (e : K[X]) (he : e.natDegree ≤ m) :
    (e * quad r s t a b ^ 2).natDegree ≤ 5*m :=
  (natDegree_mul_le_of_le he (natDegree_pow_le_of_le 2 (quad_deg r s t ha hb))).trans (by omega)

end HeightTools

theorem ht_cm {u v : PowerSeries K} (hu : IsRat u) (hv : IsRat v)
    (a₀ a₁ a₂ d₁ d₂ : K)
    (hn : 1 + C d₁*u + C d₂*u^2 ≠ 0)
    (he : v * (1 + C d₁*u + C d₂*u^2)^2 =
      u * (C a₀ + C a₁*u + C a₂*u^2)^2) :
    ht v ≤ 5 * ht u := by
  obtain ⟨f⟩ := hu.frac
  let A := f.P * quad a₀ a₁ a₂ f.P f.Q ^ 2
  let B := f.Q * quad 1 d₁ d₂ f.P f.Q ^ 2
  have hB : B ≠ 0 := by
    refine mul_ne_zero f.hQ (pow_ne_zero _ ?_)
    apply mt Polynomial.coe_eq_zero_iff.mpr
    rw [quad_coe 1 d₁ d₂ f, map_one]
    exact mul_ne_zero hn (pow_ne_zero _ (mt Polynomial.coe_eq_zero_iff.mp f.hQ))
  have hv' : v * (B : PowerSeries K) = A := by
    simp only [A, B, Polynomial.coe_mul, Polynomial.coe_pow, quad_coe a₀ a₁ a₂ f,
      quad_coe 1 d₁ d₂ f, map_one, ← f.heq]
    linear_combination (f.Q : PowerSeries K)^5 * he
  have hp : f.P.natDegree ≤ ht u := by rw [ht_eq f]; exact le_max_left _ _
  have hq : f.Q.natDegree ≤ ht u := by rw [ht_eq f]; exact le_max_right _ _
  exact (ht_rep_le hv hB hv').trans (max_le
    (degree_five a₀ a₁ a₂ hp hq f.P hp) (degree_five 1 d₁ d₂ hp hq f.Q hq))

variable {j : K}
namespace HeightTools
open Polynomial

/- The product of the two quadratic forms controls both coprimality
   and possible cancellation at the highest degree. -/
private lemma form_norm (j : K) (a b : K[X]) :
    quad 1 4 j a b * quad 1 (-4) j a b =
      Polynomial.C (4*(j-4))*(a*b)^2 + (b^2-Polynomial.C j*a^2)^2 := by
  simp only [quad, map_one, map_mul, map_sub, map_neg, map_ofNat]
  ring

variable [CharZero K]

private lemma dup_coprime {a b : K[X]} (hj : j ≠ 0) (h4j : j ≠ 4)
    (hab : IsCoprime a b) :
    IsCoprime (Polynomial.C (4:K)*(a*b*quad 1 4 j a b)) ((b^2-Polynomial.C j*a^2)^2) := by
  have hju := (isUnit_iff_ne_zero.mpr hj).map Polynomial.C
  have hc : IsCoprime (a*b) (b^2-Polynomial.C j*a^2) := by
    apply IsCoprime.mul_left
    · rw [sq a, ← mul_assoc, IsCoprime.sub_mul_right_right_iff]
      exact hab.pow_right
    · rw [sq b, IsCoprime.mul_sub_left_right_iff, isCoprime_mul_unit_left_right hju]
      exact hab.symm.pow_right
  have h4 := (isUnit_iff_ne_zero.mpr (by norm_num : (4:K) ≠ 0)).map Polynomial.C
  have hk : 4*(j-4) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr h4j)
  have hku := (isUnit_iff_ne_zero.mpr hk).map Polynomial.C
  rw [isCoprime_mul_unit_left_left h4]
  refine hc.pow_right.mul_left ?_
  have hu : IsCoprime (Polynomial.C (4*(j-4))*(a*b)^2) ((b^2-Polynomial.C j*a^2)^2) := by
    rw [isCoprime_mul_unit_left_left hku]
    exact hc.pow
  have hq : IsCoprime (quad 1 4 j a b * quad 1 (-4) j a b) ((b^2-Polynomial.C j*a^2)^2) := by
    rw [form_norm]
    simpa only [mul_one] using hu.add_mul_left_left 1
  exact hq.of_mul_left_left

private lemma dup_degree (hj : j ≠ 0) (h4j : j ≠ 4) (a b : K[X]) :
    4 * max a.natDegree b.natDegree ≤
      max (Polynomial.C (4:K)*(a*b*quad 1 4 j a b)).natDegree
        ((b^2-Polynomial.C j*a^2)^2).natDegree := by
  let m := max a.natDegree b.natDegree
  by_cases h : 4*m ≤ ((b^2-Polynomial.C j*a^2)^2).natDegree
  · exact le_max_of_le_right h
  apply le_max_of_le_left
  have hdeg : a.natDegree = b.natDegree := by
    rw [natDegree_pow] at h
    rcases lt_trichotomy a.natDegree b.natDegree with hlt|he|hgt
    · have hlt' : (Polynomial.C j*a^2).natDegree < (b^2).natDegree := by
        rw [natDegree_C_mul hj, natDegree_pow, natDegree_pow]; omega
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt', natDegree_pow] at h
      omega
    · exact he
    · have hgt' : (b^2).natDegree < (Polynomial.C j*a^2).natDegree := by
        rw [natDegree_C_mul hj, natDegree_pow, natDegree_pow]; omega
      rw [natDegree_sub_eq_right_of_natDegree_lt hgt', natDegree_C_mul hj, natDegree_pow] at h
      omega
  have ha : a ≠ 0 := by intro he; rw [he,natDegree_zero] at hdeg; subst a; simp [m,hdeg.symm] at h
  have hb : b ≠ 0 := by intro he; rw [he,natDegree_zero] at hdeg; subst b; simp [m,hdeg] at h
  have hab : (a*b).natDegree = 2*m := by rw [natDegree_mul ha hb]; omega
  have hk : 4*(j-4) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr h4j)
  have ht : (Polynomial.C (4*(j-4))*(a*b)^2).natDegree = 4*m := by
    rw [natDegree_C_mul hk, natDegree_pow, hab]; omega
  have hf : 2*m ≤ (quad 1 4 j a b).natDegree := by
    have hn : (quad 1 4 j a b * quad 1 (-4) j a b).natDegree = 4*m := by
      rw [form_norm, natDegree_add_eq_left_of_natDegree_lt (by omega), ht]
    have hf' : (quad 1 (-4) j a b).natDegree ≤ 2*m :=
      quad_deg 1 (-4) j (le_max_left _ _) (le_max_right _ _)
    have hle := natDegree_mul_le (p := quad 1 4 j a b) (q := quad 1 (-4) j a b)
    omega
  have hq : quad 1 4 j a b ≠ 0 := by intro he; rw [he, natDegree_zero] at hf; omega
  rw [natDegree_C_mul (by norm_num : (4:K) ≠ 0),
    natDegree_mul (mul_ne_zero ha hb) hq, hab]
  omega

end HeightTools

variable [CharZero K]

theorem ht_dup {x u : PowerSeries K} (hj : j^2 = 4*j+1) (hx : IsRat x) (hu : IsRat u)
    (hn : 1 - C j*u*u ≠ 0) (he : x*(1-C j*u*u)^2 = 4*u*(1+4*u+C j*u^2)) :
    ht x = 4 * ht u := by
  apply le_antisymm
  · have hz : IsRat (0 : PowerSeries K) := ⟨0,1,one_ne_zero,by simp⟩
    have h := ht_add j hx hz hu hu hn
      (by simp) (by rw [add_zero, he]; ring)
    omega
  · have hj0 : j ≠ 0 := by intro h; rw [h] at hj; norm_num at hj
    have hj4 : j ≠ 4 := by intro h; rw [h] at hj; norm_num at hj
    obtain ⟨r⟩ := hu.frac
    let z := (r.Q^2-Polynomial.C j*r.P^2)^2
    let A := Polynomial.C (4:K)*(r.P*r.Q*quad 1 4 j r.P r.Q)
    have hz : (z : PowerSeries K) = (1-C j*u*u)^2*(r.Q : PowerSeries K)^4 := by
      simp only [z, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_mul,
        Polynomial.coe_C, ← r.heq]
      ring
    have hz0 : z ≠ 0 := by
      have h : (z : PowerSeries K) ≠ 0 := by
        rw [hz]
        exact mul_ne_zero (pow_ne_zero 2 hn)
          (pow_ne_zero 4 (mt Polynomial.coe_eq_zero_iff.mp r.hQ))
      exact mt Polynomial.coe_eq_zero_iff.mpr h
    have hA : x * (z : PowerSeries K) = A := by
      rw [hz, ← mul_assoc, he]
      simp only [A, Polynomial.coe_mul, Polynomial.coe_C, quad_coe 1 4 j r, ← r.heq]
      simp only [map_ofNat, map_one]
      ring
    let g : Frac x := ⟨A,z,hz0,dup_coprime hj0 hj4 r.hcop,hA⟩
    rw [ht_eq g, ht_eq r]
    exact dup_degree hj0 hj4 r.P r.Q


end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] [CharZero K] {b c : K}

private lemma ht_R_zero (l : JacLog b) (g : JacLog c) : R l g 0 = 0 := by
  symm
  exact R_uniq l g 0 0 (by simp) (by simp) (by simp)

private lemma ht_R_denom (l : JacLog b) (g : JacLog c) (u v : K) :
    1 - C c * R l g u^2 * R l g v^2 ≠ 0 := by
  intro h
  simpa [R_zero] using congrArg constantCoeff h

private lemma ht_R_upper (l : JacLog b) (g : JacLog c) (u v : K)
    (hu : IsRat (R l g u^2)) (hv : IsRat (R l g v^2))
    (hp : IsRat (R l g (u+v)^2)) (hm : IsRat (R l g (u-v)^2)) :
    ht (R l g (u+v)^2) + ht (R l g (u-v)^2) ≤ 2*ht (R l g u^2) + 2*ht (R l g v^2) := by
  apply ht_add c hp hm hu hv (ht_R_denom l g u v)
  · rw [← mul_pow, ← mul_pow, R_prod]
  · have h := R_sum l g u v
    unfold f at h
    linear_combination h

private lemma ht_R_double (l : JacLog b) (g : JacLog c) (hc : c^2 = 4*c+1) (u : K)
    (hu : IsRat (R l g u^2)) (hd : IsRat (R l g (u+u)^2)) :
    ht (R l g (u+u)^2) = 4*ht (R l g u^2) := by
  apply ht_dup hc hd hu
  · exact ht_R_denom l g u u
  · have h := R_sum l g u u
    rw [sub_self, ht_R_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    unfold f at h
    linear_combination h

private lemma ht_R_par (l : JacLog b) (g : JacLog c) (hc : c^2 = 4*c+1) (u v : K)
    (hu : IsRat (R l g u^2)) (hv : IsRat (R l g v^2))
    (hp : IsRat (R l g (u+v)^2)) (hm : IsRat (R l g (u-v)^2))
    (huu : IsRat (R l g (u+u)^2)) (hvv : IsRat (R l g (v+v)^2)) :
    ht (R l g (u+v)^2) + ht (R l g (u-v)^2) = 2*ht (R l g u^2) + 2*ht (R l g v^2) := by
  apply le_antisymm (ht_R_upper l g u v hu hv hp hm)
  have e₁ : (u+v)+(u-v) = u+u := by ring
  have e₂ : (u+v)-(u-v) = v+v := by ring
  have h := ht_R_upper l g (u+v) (u-v) hp hm (by rw [e₁]; exact huu) (by rw [e₂]; exact hvv)
  rw [e₁, e₂, ht_R_double l g hc u hu huu, ht_R_double l g hc v hv hvv] at h
  omega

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
    (hpar : ∀ x y z w, H (x+z) (y+w) + H (x-z) (y-w) = 2*H x y + 2*H z w)
    (x y : ℤ) :
    H x y = x^2*H 1 0 + y^2*H 0 1 + x*y*(H 1 1 - H 1 0 - H 0 1) := by
  have h0 : H 0 0 = 0 := by
    have hh := hpar 0 0 0 0
    rw [add_zero, sub_zero] at hh
    omega
  have row (a b : ℤ) :
      H a b = H 0 b + a*(H 1 b - H 0 b - H 1 0) + a^2*H 1 0 := by
    refine second_diff (fun n => H n b) (H 1 0) ?_ a
    intro n
    simpa only [add_zero, sub_zero] using hpar n b 1 0
  have col (a b : ℤ) :
      H a b = H a 0 + b*(H a 1 - H a 0 - H 0 1) + b^2*H 0 1 := by
    refine second_diff (H a) (H 0 1) ?_ b
    intro n
    simpa only [add_zero, sub_zero] using hpar a n 0 1
  rw [row, col 0 y, col 1 y, h0]
  ring


theorem CM_height (l : JacLog b) (g : JacLog c) (hc : c^2 = 4*c+1) (u v : K)
    (hr : ∀ x y : ℤ, IsRat (R l g ((x:K)*u+y*v)^2)) (x y : ℤ) :
    (ht (R l g ((x:K)*u+y*v)^2) : ℤ) =
      x^2 * ht (R l g u ^ 2) + y^2 * ht (R l g v ^ 2) +
      x*y * ((ht (R l g (u+v)^2):ℤ) - ht (R l g u^2) - ht (R l g v^2)) := by
  let L := fun s t : ℤ => (s:K)*u+t*v
  let H := fun s t : ℤ => (ht (R l g (L s t)^2) : ℤ)
  have e₁ (s t p q : ℤ) : L s t + L p q = L (s+p) (t+q) := by
    unfold L
    push_cast
    ring
  have e₂ (s t p q : ℤ) : L s t - L p q = L (s-p) (t-q) := by
    unfold L
    push_cast
    ring
  have hp (s t p q : ℤ) :
      H (s+p) (t+q) + H (s-p) (t-q) = 2*H s t + 2*H p q := by
    unfold H
    rw [← e₁, ← e₂]
    have h := ht_R_par l g hc (L s t) (L p q) (hr s t) (hr p q)
      (by rw [e₁]; exact hr _ _) (by rw [e₂]; exact hr _ _)
      (by rw [e₁]; exact hr _ _) (by rw [e₁]; exact hr _ _)
    exact_mod_cast h
  simpa only [H,L,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero,zero_add]
    using quadratic_lattice H hp x y

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
abbrev Mer (K : Type) [Field K] := FractionRing (PowerSeries K)
variable {K : Type} [Field K]

abbrev emb : PowerSeries K →+* Mer K := algebraMap _ _

def rev (a : Kˣ) : Polynomial K →+* Mer K :=
  Polynomial.eval₂RingHom (emb.comp C) (emb (C (a:K)) * (emb X)⁻¹)

lemma emb_inj : Function.Injective (emb (K:=K)) := IsFractionRing.injective _ _

@[simp] lemma emb_zero {x : PowerSeries K} : emb x = 0 ↔ x = 0 :=
  map_eq_zero_iff emb emb_inj

lemma emb_ne {x : PowerSeries K} (h : x ≠ 0) : emb x ≠ 0 := mt emb_zero.mp h

@[simp] lemma rev_X (a : Kˣ) : rev a (Polynomial.X : Polynomial K) = emb (C (a:K)) * (emb X)⁻¹ := by
  simp [rev]

@[simp] lemma rev_C (a : Kˣ) (x : K) : rev a (Polynomial.C x) = emb (C x) := by
  simp [rev]

lemma emb_poly (P : Polynomial K) :
    P.eval₂ (emb.comp C) (emb X) = emb (P : PowerSeries K) := by
  induction P using Polynomial.induction_on' with
  | add a b ha hb => simp [ha,hb]
  | monomial n a => simp [← Polynomial.C_mul_X_pow_eq_monomial]

def flip (a : Kˣ) (n : ℕ) (P : Polynomial K) :=
  (P.comp (Polynomial.C (a:K) * Polynomial.X)).reflect n

lemma flip_le (a : Kˣ) (P : Polynomial K) {n : ℕ} (hn : P.natDegree ≤ n) :
    (flip a n P).natDegree ≤ n := by
  apply Polynomial.natDegree_reflect_le.trans
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul (Units.ne_zero a),
    Polynomial.natDegree_X, mul_one, max_eq_left hn]

lemma flip_coeff (a : Kˣ) (P : Polynomial K) {n i : ℕ} (hi : i ≤ n) :
    (flip a n P).coeff i = P.coeff (n-i) * (a:K)^(n-i) := by
  rw [flip,Polynomial.coeff_reflect,Polynomial.revAt_le hi,Polynomial.comp_C_mul_X_coeff]

lemma rev_mul_pow (a : Kˣ) (P : Polynomial K) {n : ℕ} (hn : P.natDegree ≤ n) :
    rev a P * (emb X)^n = emb ((flip a n P) : PowerSeries K) := by
  let := invertibleOfNonzero (emb_ne (X_ne_zero (R:=K)))
  have h := Polynomial.eval₂_reflect_mul_pow (emb.comp C) (emb X) n (flip a n P)
    (flip_le a P hn)
  rw [invOf_eq_inv, emb_poly] at h
  unfold flip at h
  rw [Polynomial.reflect_reflect,Polynomial.eval₂_comp,Polynomial.eval₂_mul,
    Polynomial.eval₂_X,Polynomial.eval₂_C] at h
  exact h

lemma rev_ne {a : Kˣ} {P : Polynomial K} (h : P ≠ 0) : rev a P ≠ 0 := by
  intro he
  have H := rev_mul_pow a P le_rfl
  rw [he, zero_mul, eq_comm, emb_zero, Polynomial.coe_eq_zero_iff] at H
  have h' := flip_coeff a P (Nat.zero_le P.natDegree)
  rw [H,Polynomial.coeff_zero,Nat.sub_zero,← Polynomial.leadingCoeff] at h'
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr h)
    (pow_ne_zero _ (Units.ne_zero a)) h'.symm

/-- A rational series and its value after replacing the variable by its reciprocal. -/
def Seen (a : Kˣ) (x : PowerSeries K) (v : Mer K) : Prop :=
  ∃ P Q : Polynomial K, Q ≠ 0 ∧ x*(Q:PowerSeries K)=(P:PowerSeries K) ∧ v*rev a Q=rev a P

variable {a : Kˣ} {x y z : PowerSeries K} {u v : Mer K}

lemma Seen.rat (h : Seen a x u) : IsRat x := by
  obtain ⟨P,Q,hQ,h,_⟩ := h
  exact ⟨P,Q,hQ,h⟩

lemma Seen.ne (h : Seen a x u) (hx : x ≠ 0) : u ≠ 0 := by
  obtain ⟨P,Q,hQ,h,h'⟩ := h
  have hp : P ≠ 0 := by
    intro he
    rw [he, Polynomial.coe_zero] at h
    exact mul_ne_zero hx (mt Polynomial.coe_eq_zero_iff.mp hQ) h
  intro hu
  rw [hu,zero_mul] at h'
  exact rev_ne (a:=a) hp h'.symm

lemma Seen.ext (h : Seen a x u) {P Q : Polynomial K}
    (hp : x*(Q:PowerSeries K)=(P:PowerSeries K)) : u*rev a Q=rev a P := by
  obtain ⟨A,B,hB,he,hr⟩ := h
  have hh : P*B=Q*A := by
    apply Polynomial.coe_injective K
    rw [Polynomial.coe_mul,Polynomial.coe_mul,← hp,← he]
    ring
  apply mul_right_cancel₀ (rev_ne (a:=a) hB)
  rw [← map_mul,hh,map_mul,← hr]
  ring

lemma Seen.poly (a : Kˣ) (P : Polynomial K) : Seen a (P:PowerSeries K) (rev a P) := by
  exact ⟨P,1,one_ne_zero,by simp,by simp⟩

lemma Seen.X : Seen a (PowerSeries.X:PowerSeries K) (emb (C (a:K)) * (emb PowerSeries.X)⁻¹) := by
  simpa using Seen.poly a (Polynomial.X : Polynomial K)

lemma Seen.C (k : K) : Seen a (PowerSeries.C k) (emb (PowerSeries.C k)) := by
  simpa using Seen.poly a (Polynomial.C k)

lemma Seen.nat (n : ℕ) : Seen a (n:PowerSeries K) (n:Mer K) := by
  simpa using Seen.C (a:=a) (n:K)

lemma Seen.one : Seen a (1:PowerSeries K) 1 := by simpa using Seen.nat (a:=a) (K:=K) 1

lemma Seen.zero : Seen a (0:PowerSeries K) 0 := by simpa using Seen.nat (a:=a) (K:=K) 0

lemma Seen.mul (h : Seen a x u) (k : Seen a y v) : Seen a (x*y) (u*v) := by
  obtain ⟨A,B,hB,hx,hu⟩ := h
  obtain ⟨P,Q,hQ,hy,hv⟩ := k
  refine ⟨A*P,B*Q,mul_ne_zero hB hQ,?_,?_⟩
  · rw [Polynomial.coe_mul,Polynomial.coe_mul,mul_mul_mul_comm,hx,hy]
  · rw [map_mul,map_mul,mul_mul_mul_comm,hu,hv]

lemma Seen.pow (h : Seen a x u) (n : ℕ) : Seen a (x^n) (u^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Seen.one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Seen.sub (h : Seen a x u) (k : Seen a y v) : Seen a (x-y) (u-v) := by
  obtain ⟨A,B,hB,hx,hu⟩ := h
  obtain ⟨P,Q,hQ,hy,hv⟩ := k
  refine ⟨A*Q-P*B,B*Q,mul_ne_zero hB hQ,?_,?_⟩
  · simp only [Polynomial.coe_sub,Polynomial.coe_mul,← hx,← hy]
    ring
  · simp only [map_sub,map_mul,← hu,← hv]
    ring

lemma Seen.add (h : Seen a x u) (k : Seen a y v) : Seen a (x+y) (u+v) := by
  simpa only [zero_sub,sub_neg_eq_add] using h.sub (Seen.zero.sub k)

lemma Seen.solve (h : Seen a x u) (k : Seen a y v) (hy : y ≠ 0) (hz : z*y=x) :
    Seen a z (u/v) := by
  have hv0 := k.ne hy
  obtain ⟨A,B,hB,hx,hu⟩ := h
  obtain ⟨P,Q,hQ,hy,hv⟩ := k
  have hp : P ≠ 0 := by
    intro he
    rw [he,map_zero] at hv
    exact mul_ne_zero hv0 (rev_ne (a:=a) hQ) hv
  refine ⟨A*Q,P*B,mul_ne_zero hp hB,?_,?_⟩
  · rw [Polynomial.coe_mul,Polynomial.coe_mul,← hx,← hy,← hz]
    ring
  · rw [map_mul,map_mul,← hu,← hv]
    field_simp

lemma Seen.solve' {w : Mer K}
    (h : Seen a x u) (k : Seen a y v) (hy : y ≠ 0) (hz : z*y=x)
    (hw : w*v=u) : Seen a z w := by
  rw [(eq_div_iff (k.ne hy)).mpr hw]
  exact h.solve k hy hz

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] {a : Kˣ} {b c : K}

def Shape (a : Kˣ) (c : K) (r : PowerSeries K) (o : Bool) : Prop :=
  if o then ∃ e : K, c*e^2 = 1 ∧ Seen a r (emb (C e) * (emb r)⁻¹)
  else Seen a (r^2) ((emb r)^2)

lemma Shape.rat {r : PowerSeries K} {o : Bool} (h : Shape a c r o) : IsRat (r^2) := by
  unfold Shape at h
  split at h
  · obtain ⟨e,_,he⟩ := h
    exact (he.pow 2).rat
  · exact h.rat

lemma Shape.neg {r : PowerSeries K} (h : Shape a c r true) : Shape a c (-r) true := by
  simp only [Shape,if_true] at h ⊢
  obtain ⟨e,hc,hr⟩ := h
  exact ⟨e,hc,by simpa using Seen.zero.sub hr⟩

lemma const_ne {d : K} (hd : d ≠ 0) : emb (C d) ≠ 0 := by
  apply emb_ne
  intro h
  exact hd (by simpa using congrArg constantCoeff h)

lemma Shape.inv_sq {r : PowerSeries K} (h : Shape a c r true) (hr : r ≠ 0) :
    Seen a (r^2) (1/(emb (C c)*(emb r)^2)) := by
  simp only [Shape,if_true] at h
  obtain ⟨e,hc,h⟩ := h
  have hc0 : c ≠ 0 := by intro hh; rw [hh,zero_mul] at hc; exact zero_ne_one hc
  have hu : emb (C c) * emb (C e)^2 = 1 := by
    rw [← map_pow,← map_mul,← map_pow,← map_mul,hc,map_one,map_one]
  have hv : (emb (C e)*(emb r)⁻¹)^2 = 1/(emb (C c)*(emb r)^2) := by
    have h1 := const_ne hc0
    have h2 := emb_ne hr
    field_simp
    rwa [mul_comm]
  exact hv ▸ h.pow 2

private lemma even_step_field {A : Type} [Field A] (c x y z : A)
    (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (he : z * (1-c*x^2*y^2)^2 =
      2 * (x^2 * (1+4*y^2+c*y^4) + y^2 * (1+4*x^2+c*x^4))) :
    z * (1-c*(1/(c*x^2))*(1/(c*y^2)))^2 =
      2 * (1/(c*x^2) * (1+4*(1/(c*y^2))+c*(1/(c*y^2))^2)
        + 1/(c*y^2) * (1+4*(1/(c*x^2))+c*(1/(c*x^2))^2)) := by
  field_simp
  linear_combination he

private lemma odd_step_field {A : Type} [Field A] (c e x y z w : A)
    (hc : c ≠ 0) (hec : c*e^2 = 1) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0)
    (he : w * z * (1-c*x^2*y^2) = x^2-y^2) :
    e*w⁻¹ * (e*z⁻¹ * (1-c*x^2*(1/(c*y^2)))) = x^2-1/(c*y^2) := by
  field_simp
  linear_combination he + (y^2-x^2)*hec

lemma even_step {x y z w : PowerSeries K} (hc : c ≠ 0)
    (hsx : Shape a c x true) (hsy : Shape a c y true) (hsz : Shape a c z false)
    (hx : x ≠ 0) (hy : y ≠ 0) (hd : 1-C c*x^2*y^2 ≠ 0)
    (he : (w^2+z^2)*(1-C c*x^2*y^2)^2 = 2*(x^2 * f c y + y^2 * f c x)) :
    Shape a c w false := by
  have h1 := hsx.inv_sq hx
  have h2 := hsy.inv_sq hy
  change Seen a (z^2) ((emb z)^2) at hsz
  have hc' := Seen.C (a:=a) c
  let hF {r : PowerSeries K} {u : Mer K} (h : Seen a (r^2) u) :=
    (Seen.one.add ((Seen.nat 4).mul h)).add (hc'.mul (h.pow 2))
  have hsum : Seen a (w^2+z^2) ((emb w)^2+(emb z)^2) := by
    have ha := (Seen.nat 2).mul ((h1.mul (hF h2)).add (h2.mul (hF h1)))
    have hb := (Seen.one.sub ((hc'.mul h1).mul h2)).pow 2
    refine ha.solve' hb (pow_ne_zero 2 hd) ?_ ?_
    · simpa [f,← pow_mul] using he
    · have h := congrArg emb he
      simp only [f,map_mul,map_add,map_sub,map_one,map_ofNat,map_pow] at h
      simpa using even_step_field _ _ _ _ (const_ne hc) (emb_ne hx) (emb_ne hy) h
  change Seen a (w^2) ((emb w)^2)
  simpa using hsum.sub hsz

lemma odd_step {x y z w : PowerSeries K} (hc : c ≠ 0)
    (hsx : Shape a c x false) (hsy : Shape a c y true) (hsz : Shape a c z true)
    (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) (hd : 1-C c*x^2*y^2 ≠ 0)
    (he : w*z*(1-C c*x^2*y^2) = x^2-y^2) : Shape a c w true := by
  change Seen a (x^2) ((emb x)^2) at hsx
  simp only [Shape,if_true] at hsz ⊢
  obtain ⟨e,hec,hsz⟩ := hsz
  have h1 := hsy.inv_sq hy
  have ha := hsx.sub h1
  have hb := hsz.mul (Seen.one.sub (((Seen.C c).mul hsx).mul h1))
  refine ⟨e,hec,ha.solve' hb (mul_ne_zero hz hd) (by rwa [← mul_assoc]) ?_⟩
  have h := congrArg emb he
  simp only [map_mul,map_pow,map_sub,map_one] at h
  apply odd_step_field _ _ _ _ _ _ (const_ne hc) _ (emb_ne hy) (emb_ne hz) (emb_ne hw) h
  rw [← map_pow, ← map_mul, ← map_pow, ← map_mul, hec, map_one, map_one]

variable [CharZero K]

omit [CharZero K] in
lemma R_denom (l : JacLog b) (g : JacLog c) (u v : K) :
    1 - C c * R l g u^2 * R l g v^2 ≠ 0 := by
  intro h
  simpa [R_zero] using congrArg constantCoeff h

omit [CharZero K] in
lemma R_ne {u : K} (l : JacLog b) (g : JacLog c) (hu : u ≠ 0) : R l g u ≠ 0 := by
  intro h
  exact hu (by rw [← R_one l g u,h,map_zero])

lemma shape_shift (l : JacLog b) (g : JacLog c) (hc : c ≠ 0) (u v : K) (o : Bool)
    (ha : Shape a c (R l g u) o) (hb : Shape a c (R l g v) true)
    (hd : Shape a c (R l g (u-v)) (!o)) (hvn : v ≠ 0)
    (hu : o = true → u ≠ 0)
    (hup : o = false → u+v ≠ 0) (hdn : o = false → u-v ≠ 0) :
    Shape a c (R l g (u+v)) (!o) := by
  cases o
  · exact odd_step hc ha hb hd (R_ne l g hvn) (R_ne l g (hdn rfl))
      (R_ne l g (hup rfl)) (R_denom l g u v) (R_prod l g u v)
  · exact even_step hc ha hb hd (R_ne l g (hu rfl)) (R_ne l g hvn)
      (R_denom l g u v) (R_sum l g u v)

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] [CharZero K] {a : Kˣ} {b c : K}

/-- Along an integer line on which the two shapes alternate, any two successive
shapes propagate both ways. Only odd lattice points have to avoid zero. -/
private theorem shape_line (l : JacLog b) (g : JacLog c) (hc : c ≠ 0) (F : ℤ → K) (b : ℤ → Bool)
    (v : K) (hv : v ≠ 0) (hv' : Shape a c (R l g v) true)
    (hf : ∀ n, F (n+1) = F n + v) (hb : ∀ n, b (n+1) = !(b n))
    (hne : ∀ n, b n = true → F n ≠ 0)
    (h0 : Shape a c (R l g (F 0)) (b 0)) (h1 : Shape a c (R l g (F 1)) (b 1)) (z : ℤ) :
    Shape a c (R l g (F z)) (b z) := by
  let P (n : ℤ) := Shape a c (R l g (F n)) (b n)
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
    · exact fun hm => shape_shift l g hc _ _ _ h hv' hm hv (hne n) hu hd
    · intro hp
      have hm : Shape a c (R l g (-v)) true := by rw [R_neg]; exact hv'.neg
      have hs := shape_shift l g hc (F n) (-v) (b n) h hm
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


private theorem shape_origin (l : JacLog b) (g : JacLog c) : Shape a c (R l g 0) false := by
  have hz : (0 : PowerSeries K) = R l g 0 := R_uniq l g _ _ (by simp) (by simp) (by simp)
  rw [← hz]
  change Seen a ((0:PowerSeries K)^2) ((emb 0)^2)
  simpa only [map_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using Seen.zero (a:=a)

theorem shape_all (l : JacLog b) (g : JacLog c) (hc : c ≠ 0)
    (u v : K) (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : ∀ x y : ℤ, decide ((x+y)%2=1) = true → (x:K)*u+y*v ≠ 0)
    (h1 : Shape a c (R l g u) true) (h2 : Shape a c (R l g v) true)
    (hm : Shape a c (R l g (u+v)) false) (x y : ℤ) :
    Shape a c (R l g ((x:K)*u+y*v)) (decide ((x+y)%2=1)) := by
  have horizontal (n : ℤ)
      (ha : Shape a c (R l g (n*v)) (decide ((0+n)%2=1)))
      (hb : Shape a c (R l g (u+n*v)) (decide ((1+n)%2=1))) :
      Shape a c (R l g ((x:K)*u+n*v)) (decide ((x+n)%2=1)) := by
    apply shape_line l g hc (fun z => (z:K)*u+n*v) (fun z => decide ((z+n)%2=1)) u
      hu h1 _ _ (fun z => hne z n) _ _ x
    · intro z; push_cast; ring
    · intro z; rw [Bool.eq_iff_iff]; simp; omega
    · simpa only [Int.cast_zero, zero_mul, zero_add] using ha
    · simpa only [Int.cast_one,one_mul] using hb
  apply shape_line l g hc (fun z => (x:K)*u+z*v) (fun z => decide ((x+z)%2=1)) v
    hv h2 _ _ (fun z => hne x z) _ _ y
  · intro z; push_cast; ring
  · intro z; rw [Bool.eq_iff_iff]; simp; omega
  · exact horizontal 0 (by simpa using shape_origin (a:=a) l g) (by simpa using h1)
  · exact horizontal 1 (by simpa using h2) (by simpa using hm)

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {p : ℕ}
variable {K : Type} [NormedField K] [IsUltrametricDist K]

private theorem subbound {u v : K} {c : ℝ} (hu : ‖u‖ ≤ c) (hv : ‖v‖ ≤ c) :
    ‖u-v‖ ≤ c := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu (by rwa [norm_neg]))

private theorem addbound {u v : K} {c : ℝ} (hu : ‖u‖ ≤ c) (hv : ‖v‖ ≤ c) :
    ‖u+v‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)

section
variable [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

omit [IsUltrametricDist K] in
private theorem norm_nat_padic (n : ℕ) : ‖(n:K)‖ = ‖(n:ℚ_[p])‖ := by
  simpa only [map_natCast] using norm_algebraMap' K (n:ℚ_[p])

omit [IsUltrametricDist K] in
private theorem small_prime : ‖(p:K)‖ < 1 := by
  rw [norm_nat_padic (p := p)]
  exact Padic.norm_p_lt_one

omit [IsUltrametricDist K] in
private theorem four_unit (hp2 : p ≠ 2) : ‖(4:K)‖ = 1 := by
  have hp : p.Prime := Fact.out
  have h2 : ‖((2:ℕ):K)‖ = 1 := by
    rw [norm_nat_padic (p := p)]
    exact Padic.norm_natCast_eq_one_iff.mpr
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide)
        (lt_of_le_of_ne hp.two_le hp2.symm)))
  rw [show (4:K) = ((2:ℕ):K)^2 by norm_num, norm_pow, h2, one_pow]

section
variable {b : K}
theorem log_integral (hp2 : p ≠ 2) (hb : ‖b‖ = 1) (l : JacLog b)
    (ho : ∀ m : ℕ, ((2*m+1:ℕ):K)*l.L.coeff (2*m+1) = SunH.G K m (b/4))
    (he : ∀ m : ℕ, l.L.coeff (2*m) = 0) : ∀ i : ℕ, ‖(i:K)*l.L.coeff i‖ ≤ 1 := by
  have ht : ‖b/4‖ = 1 := by rw [norm_div, hb, four_unit hp2, div_one]
  intro i
  obtain ⟨m, hmi⟩ : ∃ m, i = 2*m ∨ i = 2*m+1 := ⟨i/2, by omega⟩
  rcases hmi with h | h
  · rw [h, he, mul_zero, norm_zero]
    exact zero_le_one
  rw [h, ho, SunH.G]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_
  intro k _
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, ht, one_mul, mul_one]
  exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one _ _)
    (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
end
end

/-- In a product of at least two series with zero constant term, every
contributing index is strictly below the requested degree. -/
private theorem pow_small {w : PowerSeries K} (hw : w.constantCoeff = 0)
    {k n : ℕ} (hk : 2 ≤ k) (h : ∀ i < n, ‖w.coeff i‖ ≤ ‖(p:K)‖) :
    ‖(w^k).coeff n‖ ≤ ‖(p:K)‖^k := by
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
  have hc : ‖(p:K)‖^k = ∏ _i ∈ Finset.range k, ‖(p:K)‖ := by simp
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

section
variable [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

omit [IsUltrametricDist K] in
private theorem log_small {L : PowerSeries K}
    (hint : ∀ i : ℕ, ‖(i:K) * L.coeff i‖ ≤ 1)
    {i : ℕ} (h0 : 0 < i) (h : i < p) : ‖L.coeff i‖ ≤ 1 := by
  have hu : ‖(i:K)‖ = 1 := by
    rw [norm_nat_padic (p := p)]
    exact Padic.norm_natCast_eq_one_iff.mpr
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h0 h))
  simpa only [norm_mul, hu, one_mul] using hint i

/-- All terms except the linear term of L(w) contribute at most p⁻².
At k = p one factor of p is lost to the logarithm's denominator. -/
private theorem log_tail {w L : PowerSeries K} (hw : w.constantCoeff = 0)
    (hl : L.coeff 1 = 1) (hp : 3 ≤ p)
    (hint : ∀ i : ℕ, ‖(i:K) * L.coeff i‖ ≤ 1)
    {n : ℕ} (hn : 0 < n) (hnp : n ≤ p)
    (h : ∀ i < n, ‖w.coeff i‖ ≤ ‖(p:K)‖) :
    ‖PowerSeries.coeff n (L.subst w) - w.coeff n‖ ≤ ‖(p:K)‖^2 := by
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
    have hnrm : ‖(p:K)‖ ≤ 1 := (small_prime (p := p) (K := K)).le
    rw [smul_eq_mul, norm_mul]
    by_cases hkp : k = p
    · subst k
      have h3 := hpow.trans (pow_le_pow_of_le_one (norm_nonneg _) hnrm hp)
      calc
        _ ≤ ‖L.coeff p‖ * ‖(p:K)‖^3 :=
          mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ = ‖(p:K) * L.coeff p‖ * ‖(p:K)‖^2 := by rw [norm_mul]; ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) (hint p)
    · exact (mul_le_of_le_one_left (norm_nonneg _)
        (log_small (p := p) hint (by omega : 0 < k) (by omega))).trans
          (hpow.trans (pow_le_pow_of_le_one (norm_nonneg _) hnrm hk))
  · intro k hsupport
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! hlt
    have ho : (n : ENat) < (w^k).order :=
      lt_of_lt_of_le (by exact_mod_cast (by omega : n < k))
        (le_order_pow_of_constantCoeff_eq_zero k hw)
    exact hsupport (by simp only [coeff_of_lt_order n ho, smul_zero])

private theorem low_coeff {w L M : PowerSeries K} {a : K}
    (hw : w.constantCoeff = 0) (hl : M.coeff 1 = 1) (hp : 3 ≤ p)
    (hint : ∀ i : ℕ, ‖(i:K) * L.coeff i‖ ≤ 1)
    (hint' : ∀ i : ℕ, ‖(i:K) * M.coeff i‖ ≤ 1)
    (hsub : M.subst w = C a * L) (ha : ‖a‖ = ‖(p:K)‖) :
    ∀ i < p, ‖w.coeff i‖ ≤ ‖(p:K)‖ := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hip
    rcases eq_zero_or_pos i with rfl | hi
    · rw [coeff_zero_eq_constantCoeff, hw, norm_zero]
      exact norm_nonneg _
    have he := log_tail hw hl hp hint' hi hip.le (fun d hd => ih d hd (hd.trans hip))
    rw [hsub, coeff_C_mul] at he
    have hu : ‖a * L.coeff i‖ ≤ ‖(p:K)‖ := by
      rw [norm_mul, ha]
      exact mul_le_of_le_one_right (norm_nonneg _) (log_small hint hi hip)
    have hl' : ‖(p:K)‖^2 ≤ ‖(p:K)‖ := by
      rw [sq]
      exact mul_le_of_le_one_right (norm_nonneg _) (small_prime (p := p) (K := K)).le
    simpa only [sub_sub_cancel] using subbound hu (he.trans hl')

/-- The reciprocal symmetry forces every nonconstant coefficient of the
denominator through degree p to be small compared with its constant term. -/
private theorem reciprocal_estimate {w : PowerSeries K}
    (P Q : Polynomial K) (d : K) (hd : d * Q.coeff 0 = P.coeff p)
    (hQ : Q.coeff 0 ≠ 0) (hrev : ∀ i ≤ p, ‖Q.coeff i‖ = ‖P.coeff (p-i)‖)
    (hr : w * (Q : PowerSeries K) = (P : PowerSeries K))
    (hw : ∀ i < p, ‖w.coeff i‖ ≤ ‖(p:K)‖) :
    ‖w.coeff p - d‖ ≤ ‖(p:K)‖^2 ∧
    ∀ i, 0 < i → i ≤ p → ‖Q.coeff i‖ ≤ ‖(p:K)‖ * ‖Q.coeff 0‖ := by
  have hc (n : ℕ) : P.coeff n =
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal n, w.coeff z.1 * Q.coeff z.2 := by
    rw [← Polynomial.coeff_coe P, ← hr, coeff_mul]
    simp only [Polynomial.coeff_coe]
  have h0 : 0 ∈ Finset.range (p+1) := Finset.mem_range.mpr (by omega)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ (fun i => ‖Q.coeff i‖) ⟨0, h0⟩
  have hpos : 0 < ‖Q.coeff 0‖ := norm_pos_iff.mpr hQ
  have hsmall (i : ℕ) (hi : 0 < i) (hip : i ≤ p) :
      ‖Q.coeff i‖ ≤ ‖(p:K)‖ * ‖Q.coeff m‖ := by
    rw [hrev i hip, hc]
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
    exact (not_lt_of_ge hs) (mul_lt_of_lt_one_left hpos' small_prime)
  subst m
  refine ⟨?_, hsmall⟩
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [← norm_mul, sub_mul, hd, norm_sub_rev, hc]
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

end

/-- Congruence modulo p of two elements of the closed unit ball.
Using the closed ball of radius ‖p‖ works in ramified extensions too. -/
private structure Near (p : ℕ) (x y : K) : Prop where
  left : ‖x‖ ≤ 1
  right : ‖y‖ ≤ 1
  diff : ‖x-y‖ ≤ ‖(p:K)‖

namespace Near
variable {x y z w : K}

private theorem of_diff (hy : ‖y‖ ≤ 1) (hd : ‖x-y‖ ≤ ‖(p:K)‖) : Near p x y := by
  refine ⟨?_, hy, hd⟩
  simpa only [sub_add_cancel] using
    addbound (hd.trans (IsUltrametricDist.norm_natCast_le_one K p)) hy

omit [IsUltrametricDist K] in
private theorem refl (p : ℕ) (hx : ‖x‖ ≤ 1) : Near p x x :=
  ⟨hx, hx, by rw [sub_self, norm_zero]; exact norm_nonneg _⟩

private theorem trans (h : Near p x y) (k : Near p y z) : Near p x z :=
  ⟨h.left, k.right, by simpa only [sub_add_sub_cancel] using addbound h.diff k.diff⟩

private theorem add (h : Near p x y) (k : Near p z w) : Near p (x+z) (y+w) := by
  refine ⟨addbound h.left k.left, addbound h.right k.right, ?_⟩
  rw [show x+z-(y+w) = (x-y)+(z-w) by ring]
  exact addbound h.diff k.diff

private theorem mul (h : Near p x y) (k : Near p z w) : Near p (x*z) (y*w) := by
  refine of_diff ?_ ?_
  · rw [norm_mul]
    exact mul_le_one₀ h.right (norm_nonneg _) k.right
  rw [show x*z - y*w = x * (z-w) + (x-y)*w by ring]
  apply addbound
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.left).trans k.diff
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) k.right).trans h.diff

private theorem pow (h : Near p x y) (n : ℕ) : Near p (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact refl p (norm_one.le)
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

/-- The prime binomial expansion gives Frobenius on the unit ball modulo p. -/
private theorem frob [Fact p.Prime] (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    Near p ((x+y)^p) (x^p+y^p) := by
  apply of_diff
  · apply addbound
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
  rw [add_pow_prime_eq' (Fact.out : p.Prime), add_sub_cancel_left, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one ?_
  intro i _
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (by positivity)
    (pow_le_one₀ (norm_nonneg _) hy)) (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one K _)

end Near

private theorem frob_branch [Fact p.Prime] {t b : K} (hb : ‖b‖ = 1) (ht : ‖t‖ = 1)
    (hft : 1+4*t^2+b*t^4 = 0) :
    ‖1 + 4*(t^p)^2 + b^p*(t^p)^4‖ ≤ ‖(p:K)‖ := by
  have h1 : ‖(1:K)‖ ≤ 1 := norm_one.le
  have h2 : Near p ((2:K)^p) 2 := by
    simpa only [one_pow, one_add_one_eq_two] using (Near.frob (p := p) h1 h1)
  have h4 : Near p ((4:K)^p) 4 := by
    have h22 := (Near.frob h2.right h2.right).trans (h2.add h2)
    rwa [show (2:K)+2 = 4 by norm_num] at h22
  have hA : ‖4*t^2‖ ≤ 1 := by rw [norm_mul, norm_pow, ht, one_pow, mul_one]; exact h4.right
  have hB : ‖b*t^4‖ ≤ 1 := by rw [norm_mul, norm_pow, ht, hb, one_pow, one_mul]
  have ha : Near p ((4*t^2)^p) (4*(t^p)^2) := by
    rw [mul_pow, pow_right_comm]
    exact h4.mul (Near.refl p (by rw [norm_pow, norm_pow, ht, one_pow, one_pow]))
  have hb' : Near p ((b*t^4)^p) (b^p*(t^p)^4) := by
    rw [mul_pow, pow_right_comm]
    exact Near.refl p (by rw [norm_mul, norm_pow, norm_pow, norm_pow, ht, hb,
      one_pow, one_pow, one_mul])
  have hA' := (Near.frob h1 hA).trans ((Near.refl p (by simpa only [one_pow] using h1)).add ha)
  have hfinal := ((Near.frob (addbound h1 hA) hB).trans (hA'.add hb')).diff
  rw [hft, zero_pow (Fact.out : p.Prime).ne_zero, zero_sub, norm_neg, one_pow] at hfinal
  exact hfinal

/-- If all but one coefficient are small on the unit circle, evaluation
agrees modulo p with the remaining term after normalizing. -/
private theorem eval_near (F : Polynomial K) (hF : F.natDegree ≤ p) {i : ℕ} (hi : i ≤ p)
    {t q d : K} (ht : ‖t‖ = 1) (hq : q ≠ 0) (hd : ‖d‖ = 1)
    (hcoeff : d * q = F.coeff i)
    (hsmall : ∀ k ≤ p, k ≠ i → ‖F.coeff k‖ ≤ ‖(p:K)‖ * ‖q‖) :
    Near p (F.eval t / q) (d*t^i) := by
  apply Near.of_diff
  · rw [norm_mul, norm_pow, hd, ht, one_pow, mul_one]
  have he : F.eval t / q - d*t^i = (F.eval t - F.coeff i*t^i) / q := by
    rw [← hcoeff]
    field_simp
  rw [he, norm_div, div_le_iff₀ (norm_pos_iff.mpr hq),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hF),
    ← Finset.sum_erase_eq_sub (f := fun k => F.coeff k * t^k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) ?_
  intro k hk
  obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
  rw [norm_mul, norm_pow, ht, one_pow, mul_one]
  exact hsmall k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hne

section
variable [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {b c : K}

/-- The branch point equation fixes the sign of the square of the
leading scalar. The degree-four term cancels by reciprocity. -/
private theorem branch_sign (hp2 : p ≠ 2) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (P Q : Polynomial K) (d : K) (hd : d * Q.coeff 0 = P.coeff p)
    (hd4 : c*d^4 = b^p) (hQ : Q.coeff 0 ≠ 0)
    (hPp : P.natDegree ≤ p) (hQp : Q.natDegree ≤ p)
    (hrev : ∀ i ≤ p, ‖Q.coeff i‖ = ‖P.coeff (p-i)‖)
    (hsmall : ∀ i, 0 < i → i ≤ p → ‖Q.coeff i‖ ≤ ‖(p:K)‖ * ‖Q.coeff 0‖)
    (t : K) (ht : ‖t‖ = 1) (hft : 1+4*t^2+b*t^4 = 0)
    (hbr : Q.eval t ^4 + 4*P.eval t ^2*Q.eval t ^2 + c*P.eval t ^4 = 0) :
    ‖d^2 - 1‖ ≤ ‖(p:K)‖ := by
  have hd1 : ‖d‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hQ)
    rw [one_mul, ← norm_mul, hd]
    simpa only [Nat.sub_zero] using (hrev 0 (Nat.zero_le _)).symm
  have hQ' : Near p (Q.eval t / Q.coeff 0) 1 := by
    have h := eval_near Q hQp (Nat.zero_le p) ht hQ norm_one (one_mul _)
      (fun k hk hne => hsmall k (Nat.pos_of_ne_zero hne) hk)
    simpa only [pow_zero, one_mul] using h
  have hP' : Near p (P.eval t / Q.coeff 0) (d*t^p) := by
    apply eval_near P hPp le_rfl ht hQ hd1 hd
    intro k hk hne
    have h := hsmall (p-k) (by omega) (by omega)
    rwa [hrev (p-k) (by omega), Nat.sub_sub_self hk] at h
  have h4 : ‖(4:K)‖ = 1 := four_unit hp2
  have hdiff := (((hQ'.pow 4).add
    (((Near.refl p h4.le).mul (hP'.pow 2)).mul (hQ'.pow 2))).add
    ((Near.refl p hc.le).mul (hP'.pow 4))).diff
  have hbr' : (Q.eval t / Q.coeff 0)^4 +
      4*(P.eval t / Q.coeff 0)^2*(Q.eval t / Q.coeff 0)^2 +
      c*(P.eval t / Q.coeff 0)^4 = 0 := by
    field_simp
    linear_combination hbr
  rw [hbr', zero_sub, norm_neg, one_pow, one_pow, mul_one, mul_pow d,
    mul_pow d, ← mul_assoc c, hd4] at hdiff
  have h := subbound hdiff (frob_branch (p := p) hb ht hft)
  rw [show 1 + 4*(d^2*(t^p)^2) + b^p*(t^p)^4 - (1+4*(t^p)^2+b^p*(t^p)^4) =
    4*(d^2-1)*(t^p)^2 by ring, norm_mul, norm_mul, norm_pow (t^p),
    norm_pow t, ht, h4, one_pow, one_pow, mul_one, one_mul] at h
  exact h

theorem local_estimate (l : JacLog b) (g : JacLog c) (hp2 : p ≠ 2)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (u v : K) (hu : ‖u‖ = ‖(p:K)‖) (hv : ‖v‖ = 1) (huv : u*v = (p:K))
    (hl : ∀ i : ℕ, ‖(i:K) * l.L.coeff i‖ ≤ 1)
    (hg : ∀ i : ℕ, ‖(i:K) * g.L.coeff i‖ ≤ 1)
    (P Q : Polynomial K) (d : K) (hd : d * Q.coeff 0 = P.coeff p)
    (hd4 : c*d^4 = b^p) (hQ : Q.coeff 0 ≠ 0)
    (hPp : P.natDegree ≤ p) (hQp : Q.natDegree ≤ p)
    (hrev : ∀ i ≤ p, ‖Q.coeff i‖ = ‖P.coeff (p-i)‖)
    (hr : R l g u * (Q : PowerSeries K) = (P : PowerSeries K))
    (hrl : g.L.subst (R l g u) = C u * l.L)
    (hr0 : (R l g u).constantCoeff = 0)
    (t : K) (ht : ‖t‖ = 1) (hft : 1+4*t^2+b*t^4 = 0)
    (hbr : Q.eval t ^4 + 4*P.eval t ^2*Q.eval t ^2 + c*P.eval t ^4 = 0) :
    ‖(p:K)*l.L.coeff p - v*d‖ ≤ ‖(p:K)‖^2 ∧ ‖d^2 - 1‖ ≤ ‖(p:K)‖ := by
  have hp : 3 ≤ p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp2.symm
  have hlow := low_coeff hr0 g.one hp hl hg hrl hu
  have hlog := log_tail hr0 g.one hp hg (by omega : 0 < p) le_rfl hlow
  rw [hrl, coeff_C_mul] at hlog
  obtain ⟨hcoeff, hsmall⟩ := reciprocal_estimate P Q d hd hQ hrev hr hlow
  refine ⟨?_, branch_sign hp2 hb hc P Q d hd hd4 hQ hPp hQp hrev hsmall t ht hft hbr⟩
  have hnear : ‖u*l.L.coeff p - d‖ ≤ ‖(p:K)‖^2 := by
    simpa only [sub_add_sub_cancel] using addbound hlog hcoeff
  rw [show (p:K)*l.L.coeff p - v*d = v*(u*l.L.coeff p-d) by rw [← huv]; ring,
    norm_mul, hv, one_mul]
  exact hnear

end
end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [NormedField K] {b c : K} {a : Kˣ}

private theorem norm_of_inv_sq {x y : K} (hx : ‖x‖ = 1) (h : x*y^2 = 1) : ‖y‖ = 1 := by
  have hh := congrArg norm h
  rw [norm_mul, norm_pow, hx, one_mul, norm_one] at hh
  nlinarith [norm_nonneg y]

/-- Twisted reciprocal symmetry determines the top coefficient and the
norms of all coefficients of a reduced fraction. -/
theorem extract {w : PowerSeries K} (D : Frac w) (p : ℕ)
    (h : max D.P.natDegree D.Q.natDegree = p) (hw : w.constantCoeff = 0) (hn : w ≠ 0)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (ha : b*(a:K)^2 = 1) (hm : Shape a c w true) :
    D.Q.coeff 0 ≠ 0 ∧ ∃ d : K, d * D.Q.coeff 0 = D.P.coeff p ∧ c*d^4 = b^p ∧
      ∀ i ≤ p, ‖D.Q.coeff i‖ = ‖D.P.coeff (p-i)‖ := by
  have hq0 : D.Q.coeff 0 ≠ 0 := by
    have hp : D.P.coeff 0 = 0 := by
      rw [← Polynomial.coeff_coe, coeff_zero_eq_constantCoeff, ← D.heq, map_mul, hw, zero_mul]
    intro hq
    rw [Polynomial.coeff_zero_eq_eval_zero] at hp hq
    obtain ⟨u,v,hcop⟩ := D.hcop
    have hc' := congrArg (Polynomial.eval 0) hcop
    simp [hp,hq] at hc'
  have hP : D.P ≠ 0 := by
    intro he
    have hz := D.heq
    rw [he, Polynomial.coe_zero] at hz
    exact mul_ne_zero hn (mt Polynomial.coe_eq_zero_iff.mp D.hQ) hz
  change ∃ e : K, c*e^2 = 1 ∧ Seen a w (emb (C e) * (emb w)⁻¹) at hm
  obtain ⟨e, he, hm⟩ := hm
  have hen : e ≠ 0 := by intro h0; simp [h0] at he
  have hrev : emb w * rev a D.P = emb (C e) * rev a D.Q := by
    rw [← hm.ext D.heq]
    calc
      _ = emb (C e) * (emb w * ((emb w)⁻¹ * rev a D.Q)) := by ring
      _ = _ := by rw [mul_inv_cancel_left₀ (emb_ne hn)]
  have hp : D.P.natDegree ≤ p := (le_max_left _ _).trans h.le
  have hq : D.Q.natDegree ≤ p := (le_max_right _ _).trans h.le
  have hprod : D.P * flip a p D.P = D.Q * (Polynomial.C e * flip a p D.Q) := by
    apply Polynomial.coe_injective K
    apply emb_inj
    simp only [Polynomial.coe_mul, Polynomial.coe_C, map_mul]
    rw [← rev_mul_pow a D.P hp, ← rev_mul_pow a D.Q hq, ← D.heq, map_mul]
    calc
      _ = emb (D.Q : PowerSeries K) * ((emb w * rev a D.P) * (emb X)^p) := by ring
      _ = _ := by rw [hrev]; ring
  obtain ⟨A, hA⟩ : D.Q ∣ flip a p D.P :=
    D.hcop.symm.dvd_of_dvd_mul_left ⟨_, hprod⟩
  have hB : D.P * A = Polynomial.C e * flip a p D.Q := by
    apply mul_left_cancel₀ D.hQ
    rw [← hprod, hA]
    ring
  have hAn : A ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hB
    have hh := congrArg (fun F : Polynomial K => F.coeff p) hB
    simp only [Polynomial.coeff_zero, Polynomial.coeff_C_mul,
      flip_coeff a D.Q (le_refl p), Nat.sub_self, pow_zero, mul_one] at hh
    exact mul_ne_zero hen hq0 hh.symm
  have hdeg : A.natDegree = 0 := by
    have hp' := flip_le a D.P hp
    have hq' := flip_le a D.Q hq
    rw [hA, Polynomial.natDegree_mul D.hQ hAn] at hp'
    rw [← Polynomial.natDegree_C_mul hen, ← hB, Polynomial.natDegree_mul hP hAn] at hq'
    omega
  let k : K := A.coeff 0
  have hak : A = Polynomial.C k := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  rw [hak, mul_comm] at hA hB
  have ht (i : ℕ) (hi : i ≤ p) :
      D.P.coeff (p-i) * (a:K)^(p-i) = k * D.Q.coeff i := by
    rw [← flip_coeff a D.P hi, hA, Polynomial.coeff_C_mul]
  have he' : k * D.P.coeff p = e * D.Q.coeff 0 := by
    have hh := congrArg (fun F : Polynomial K => F.coeff p) hB
    simpa only [Polynomial.coeff_C_mul, flip_coeff a D.Q (le_refl p), Nat.sub_self,
      pow_zero, mul_one] using hh
  let d := D.P.coeff p / D.Q.coeff 0
  have hd : d * D.Q.coeff 0 = D.P.coeff p := div_mul_cancel₀ _ hq0
  have hk : k = d*(a:K)^p := by
    apply mul_right_cancel₀ hq0
    rw [mul_right_comm d, hd]
    simpa only [Nat.sub_zero] using (ht 0 (Nat.zero_le p)).symm
  have hd2 : d^2 * (a:K)^p = e := by
    rw [hk, ← hd] at he'
    apply mul_right_cancel₀ hq0
    rw [← he']
    ring
  have hd4 : c*d^4 = b^p := by
    apply mul_right_cancel₀ (pow_ne_zero 2 (pow_ne_zero p (Units.ne_zero a)))
    calc
      _ = c*(d^2*(a:K)^p)^2 := by ring
      _ = 1 := by rw [hd2, he]
      _ = (b*(a:K)^2)^p := by rw [ha, one_pow]
      _ = _ := by rw [mul_pow, pow_right_comm]
  refine ⟨hq0, d, hd, hd4, ?_⟩
  have ha1 := norm_of_inv_sq hb ha
  have he1 := norm_of_inv_sq hc he
  have hd1 : ‖d‖ = 1 := by
    have hh := congrArg norm hd2
    rw [norm_mul, norm_pow, norm_pow, ha1, one_pow, mul_one, he1] at hh
    nlinarith [norm_nonneg d]
  have hk1 : ‖k‖ = 1 := by rw [hk, norm_mul, norm_pow, hd1, ha1, one_pow, one_mul]
  intro i hi
  have hh := congrArg norm (ht i hi).symm
  simpa only [norm_mul, norm_pow, hk1, ha1, one_pow, one_mul, mul_one] using hh

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM

private theorem branch_mapped {K : Type} [Field K] {b c u : K}
    (l : JacLog b) (g : JacLog c) (hu : u ≠ 0)
    (D : Frac (R l g u)) {t : K} (ht : 1+4*t^2+b*t^4 = 0) :
    D.Q.eval t ^4 + 4*D.P.eval t ^2*D.Q.eval t ^2 + c*D.P.eval t ^4 = 0 := by
  have hdr : derivative K (R l g u) * (D.Q:PowerSeries K)^2 =
      derivative K (D.P:PowerSeries K) * (D.Q:PowerSeries K) -
      (D.P:PowerSeries K) * derivative K (D.Q:PowerSeries K) := by
    rw [← D.heq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have heq :
      (Polynomial.derivative D.P*D.Q - D.P*Polynomial.derivative D.Q)^2 *
      (1 + Polynomial.C 4*Polynomial.X^2 + Polynomial.C b*Polynomial.X^4) =
      Polynomial.C u^2 * (D.Q^4 + Polynomial.C 4*D.P^2*D.Q^2 + Polynomial.C c*D.P^4) := by
    apply Polynomial.coe_injective K
    simp only [Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_add,
      Polynomial.coe_one,Polynomial.coe_C,Polynomial.coe_X, ← derivative_coe]
    rw [map_ofNat]
    rw [← hdr, ← D.heq]
    have h := R_target l g u
    unfold f at h
    linear_combination (D.Q:PowerSeries K)^4*h
  have h := congrArg (Polynomial.eval t) heq
  simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_C,Polynomial.eval_X,ht,mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hu)

variable {K : Type} [NormedField K] [IsUltrametricDist K] {b c : K}

private theorem branch_unit {t : K} (hb : ‖b‖ = 1) (ht : 1+4*t^2+b*t^4 = 0) :
    ‖t‖ = 1 := by
  have h4 : ‖(4:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 4
  have h : ‖4*t^2‖ ≤ ‖t‖^2 := by
    rw [norm_mul,norm_pow]; exact mul_le_of_le_one_left (sq_nonneg _) h4
  have h' : ‖b*t^4‖ = (‖t‖^2)^2 := by rw [norm_mul,norm_pow,hb,one_mul,← pow_mul]
  have hu : ‖t‖^2 ≤ 1 := by
    have he : b*t^4 = -(1+4*t^2) := by linear_combination ht
    have hh : (‖t‖^2)^2 ≤ max 1 (‖t‖^2) := by
      rw [← h',he,norm_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max norm_one.le h)
    by_contra! hg
    rw [max_eq_right hg.le] at hh
    nlinarith
  have hl : 1 ≤ ‖t‖^2 := by
    have he : (1:K) = -(4*t^2+b*t^4) := by linear_combination ht
    have hh : ‖(1:K)‖ ≤ ‖t‖^2 := by
      rw [he,norm_neg]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      exact max_le h (h'.le.trans (by nlinarith [sq_nonneg ‖t‖]))
    simpa using hh
  nlinarith [norm_nonneg t]

variable [IsAlgClosed K]
private theorem branch_exists (hb : ‖b‖ = 1) :
    ∃ t : K, ‖t‖ = 1 ∧ 1+4*t^2+b*t^4 = 0 := by
  have hn : b ≠ 0 := by intro hz; simp [hz] at hb
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (4-b) (n:=2) (by decide)
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq ((r-2)/b) (n:=2) (by decide)
  have he : 1+4*t^2+b*t^4 = 0 := by
    apply mul_left_cancel₀ hn
    have ht' := (eq_div_iff hn).mp ht
    linear_combination hr + (b*t^2+2+r)*ht'
  exact ⟨t,branch_unit hb he,he⟩

variable {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K] [CharZero K]
theorem first_estimate {m : ℕ} (hp2 : p ≠ 2) (hm : p=2*m+1)
    (l : JacLog b) (g : JacLog c)
    (ho : ∀ n : ℕ, ((2*n+1:ℕ):K)*l.L.coeff (2*n+1) = SunH.G K n (b/4))
    (he : ∀ n : ℕ, l.L.coeff (2*n) = 0)
    (hgo : ∀ n : ℕ, ((2*n+1:ℕ):K)*g.L.coeff (2*n+1) = SunH.G K n (c/4))
    (hge : ∀ n : ℕ, g.L.coeff (2*n) = 0)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (u v : K) (hu : ‖u‖ = ‖(p:K)‖) (hv : ‖v‖ = 1) (huv : u*v = (p:K))
    (a : Kˣ) (ha : b*(a:K)^2 = 1)
    (hshape : Shape a c (R l g u) true) (hht : ht (R l g u ^2) = 2*p) :
    ∃ d : K, c*d^4 = b^p ∧
      ‖SunH.G K m (b/4) - v*d‖ ≤ ‖(p:K)‖^2 ∧ ‖d^2 - 1‖ ≤ ‖(p:K)‖ := by
  have hn : u ≠ 0 := left_ne_zero_of_mul (huv ▸ Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have hr : IsRat (R l g u) := by
    change ∃ e : K, c*e^2 = 1 ∧ Seen a (R l g u) _ at hshape
    obtain ⟨_,_,hs⟩ := hshape
    exact hs.rat
  obtain ⟨D⟩ := hr.frac
  rw [ht_sq hr, ht_eq D] at hht
  have hmax : max D.P.natDegree D.Q.natDegree = p := by omega
  obtain ⟨hQ,d,hd,hd4,hrev⟩ := extract D p hmax (R_zero l g u) (R_ne l g hn) hb hc ha hshape
  obtain ⟨t,ht,hft⟩ := branch_exists hb
  refine ⟨d,hd4,?_⟩
  have hh := local_estimate l g hp2 hb hc u v hu hv huv (log_integral hp2 hb l ho he)
    (log_integral hp2 hc g hgo hge) D.P D.Q d hd hd4 hQ
    ((le_max_left _ _).trans hmax.le) ((le_max_right _ _).trans hmax.le) hrev
    D.heq (R_eq l g u) (R_zero l g u) t ht hft (branch_mapped l g hn D hft)
  have hx := ho m
  rw [← hm] at hx
  rwa [hx] at hh

end JacCM
end

noncomputable section
open Finset
namespace JacCM

variable {p m : ℕ} {S : Type} [CommRing S]

private lemma two_unit' (hp : p.Prime) (hm : p = 2*m+1) (hz : (p:S)^2=0) : IsUnit (2:S) := by
  have hp2 := hp.two_le
  have h := ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2)
    (by omega))).symm.pow_right 2).cast (R:=S)
  simpa only [Nat.cast_pow,hz,isCoprime_zero_right,Nat.cast_ofNat] using h

private lemma frob_dvd (hp : p.Prime) (x y : S) : (p:S) ∣ (x+y)^p - (x^p + y^p) := by
  rw [add_pow_prime_eq' hp,add_sub_cancel_left]
  exact dvd_mul_right _ _

private lemma fermat_two (hp : p.Prime) (hm : p=2*m+1) (hz : (p:S)^2=0) :
    (p:S) ∣ (4:S)^m-1 := by
  have hu := two_unit' hp hm hz
  apply hu.dvd_mul_left.mp
  have h := frob_dvd hp (1:S) 1
  rw [one_pow,one_add_one_eq_two,hm,pow_succ,pow_mul] at h
  rw [show (4:S)=2^2 by norm_num,hm,mul_sub,mul_one,mul_comm (2:S)]
  exact h

/-- Local information sufficient to recover the original sum. -/
def EvalPair (p m : ℕ) (t T w₀ : S) : Prop :=
    (p:S) ∣ SunH.Q S m t - T ∧
    2*(1-t)^p * SunH.Q S m t = T * (w₀+(1-t)^p)

theorem base_eval (hp : p.Prime) (hm : p=2*m+1) (hz : (p:S)^2=0)
    {t c d v T w₀ : S} (ht : 16*t*(1-t) = -1) (ht' : 4*c*w₀ = -1)
    (hG : SunH.G S m t = v*d) (hd : c*d^4 = (4*t)^p) (hv : v^2 = (-1)^m*T)
    (h1 : (p:S) ∣ d^2-1) : EvalPair p m t T w₀ := by
  let e := (4:S)^m*d^2
  have he : (p:S) ∣ e-1 := by
    rw [show e-1 = (4:S)^m*(d^2-1) + (4^m-1) by dsimp [e]; ring]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (fermat_two hp hm hz)
  have hQ : SunH.Q S m t = T*e := by
    rw [SunH.Q,hG,mul_pow,hv,neg_pow]
    have hs : (-1:S)^m*(-1)^m = 1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
    unfold e
    linear_combination 4^m*T*d^2*hs
  have h2 : (e-1)^2=0 := by
    obtain ⟨a,h⟩ := he
    rw [h,mul_pow,hz,zero_mul]
  have h3 : 4*c*((1-t)^p*e^2) = -1 := by
    calc
      _ = 4^p*(1-t)^p*(c*d^4) := by
        dsimp [e]
        rw [hm,pow_succ (4:S),mul_comm 2 m,pow_mul (4:S)]
        ring
      _ = (16*t*(1-t))^p := by
        rw [hd, ← mul_pow, ← mul_pow, show (4:S)*(1-t)*(4*t) = 16*t*(1-t) by ring]
      _ = -1 := by rw [ht]; exact Odd.neg_one_pow ⟨m,hm⟩
  have ha : (1-t)^p*e^2 = w₀ := by
    linear_combination ((1-t)^p*e^2)*ht' - w₀*h3
  unfold EvalPair
  rw [hQ]
  constructor
  · rw [← mul_sub_one]
    exact dvd_mul_of_dvd_right he _
  · linear_combination T*ha - T*(1-t)^p*h2

theorem average_eval (hp : p.Prime) (hm : p=2*m+1) (hz : (p:S)^2=0)
    {t T w₀ : S} (h : EvalPair p m t T w₀) (h' : EvalPair p m (1-t) T (1-w₀))
    (ha : 2*(∑ n ∈ range p, (OeisA179524.a n:S)) =
      (1+(1-t)^p-t^p)*SunH.Q S m t + 2*t^p*SunH.Q S m (1-t)) :
    ∑ n ∈ range p, (OeisA179524.a n:S) = T := by
  have h₂ := h'.2
  rw [sub_sub_cancel] at h₂
  have hf := frob_dvd hp (1-t) t
  rw [sub_add_cancel,one_pow] at hf
  obtain ⟨a,h₁⟩ := hf
  obtain ⟨b,hb⟩ := h.1
  have h3 : (1-((1-t)^p+t^p)) * (SunH.Q S m t-T) = 0 := by
    rw [h₁,hb,mul_mul_mul_comm,← pow_two,hz,zero_mul]
  apply (two_unit' hp hm hz).mul_left_cancel
  linear_combination ha + h.2 + h₂ + h3

end JacCM
end

noncomputable section
open Finset
namespace JacCM

def ints (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := norm_zero.trans_le zero_le_one
  one_mem' := norm_one.le
  neg_mem' := fun {x} h => (norm_neg x).le.trans h
  add_mem' := fun {x y} h k => (IsUltrametricDist.norm_add_le_max x y).trans (max_le h k)
  mul_mem' := fun {x y} h k => (norm_mul x y).le.trans (mul_le_one₀ h (norm_nonneg _) k)

variable {p m : ℕ} {K : Type} [NormedField K] [IsUltrametricDist K]

theorem int_le (x : ints K) : ‖(x:K)‖ ≤ 1 := x.property

theorem int_dvd (x y : ints K) : x ∣ y ↔ ‖(y:K)‖ ≤ ‖(x:K)‖ := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [Subring.coe_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (int_le _)
  · intro h
    by_cases he : (x:K) = 0
    · rw [he,norm_zero,norm_le_zero_iff] at h
      rw [show y = 0 by apply Subtype.ext; exact h]
      exact dvd_zero _
    have hn := norm_pos_iff.mpr he
    refine ⟨⟨(y:K)/x, show ‖(y:K)/x‖ ≤ 1 by rw [norm_div]; exact (div_le_one hn).mpr h⟩,?_⟩
    apply Subtype.ext
    exact (mul_div_cancel₀ _ he).symm

abbrev Red (p : ℕ) (K : Type) [NormedField K] [IsUltrametricDist K] :=
  (ints K) ⧸ Ideal.span ({(p : ints K)^2} : Set (ints K))

abbrev red (p : ℕ) : ints K →+* Red p K := Ideal.Quotient.mk _

theorem red_eq {x y : ints K} : red p x = red p y ↔ ‖(x:K)-y‖ ≤ ‖(p:K)‖^2 := by
  rw [red, Ideal.Quotient.eq, Ideal.mem_span_singleton,int_dvd]
  simp

theorem red_zero (p : ℕ) : (p : Red p K)^2 = 0 := by
  rw [← map_natCast (red p), ← map_pow, ← map_zero (red p), red_eq]
  simp

theorem red_self {x : ints K} (h : ‖(x:K)‖ ≤ ‖(p:K)‖) :
    (p:Red p K) ∣ red p x := by
  rw [← map_natCast (red p)]
  apply map_dvd
  rw [int_dvd,Subring.coe_natCast]
  exact h

theorem red_mod [Fact p.Prime] [NormedAlgebra ℚ_[p] K] {a b : ℤ}
    (h : (a:Red p K) = (b:Red p K)) : a ≡ b [ZMOD (p:ℤ)^2] := by
  rw [← map_intCast (red p), ← map_intCast (red p) b, red_eq] at h
  simp only [Subring.coe_intCast] at h
  rw [Int.modEq_iff_dvd, ← Padic.norm_int_le_pow_iff_dvd, ← Padic.norm_p_pow,
    norm_pow,Int.cast_sub,norm_sub_rev,← norm_algebraMap' K,← norm_algebraMap' K (p:ℚ_[p])]
  simpa using h

theorem map_G {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : ℕ) (t : R) :
    φ (SunH.G R m t) = SunH.G S m (φ t) := by simp [SunH.G]

end JacCM
end

noncomputable section
open Finset PowerSeries
namespace JacCM

variable {p m : ℕ} {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K]
    {b c : K}

omit [CharZero K] in
theorem coe_num (n : ℕ) [n.AtLeastTwo] : ((ofNat(n):ints K):K) = ofNat(n) :=
  map_ofNat (ints K).subtype n

omit [CharZero K] [IsUltrametricDist K] in
private theorem norm_d {d : K} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : c*d^4 = b^p) : ‖d‖ ≤ 1 := by
  have h := congrArg norm hd
  rw [norm_mul,hc,one_mul,norm_pow,norm_pow,hb,one_pow,show (4:ℕ) = 2*2 by decide,
    pow_mul] at h
  have h' : ‖d‖^2 = 1 := by nlinarith [sq_nonneg ‖d‖]
  nlinarith

omit [CharZero K] in
theorem lift_eval (hp : p.Prime) (hm : p=2*m+1) (t w₀ : ints K) (T : ℤ)
    (ht : 16*(t:K)*(1-t) = -1) (htb : 4*(t:K)=b) (ht' : 4*c*(w₀:K) = -1)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (u v : K) (hu : ‖u‖ = ‖(p:K)‖) (hv : ‖v‖ = 1) (hv2 : v^2+u^2 = (-1:K)^m*T)
    (h : ∃ d : K, c*d^4 = b^p ∧
      ‖SunH.G K m (b/4) - v*d‖ ≤ ‖(p:K)‖^2 ∧ ‖d^2 - 1‖ ≤ ‖(p:K)‖)
    (hb4 : b/4 = (t:K)) :
    EvalPair p m (red p t) (T:Red p K) (red p w₀) := by
  obtain ⟨d,hd,hG,h1⟩ := h
  let d' : ints K := ⟨d,norm_d hb hc hd⟩
  let v' : ints K := ⟨v,hv.le⟩
  let c' : ints K := ⟨c,hc.le⟩
  apply base_eval hp hm (red_zero p) (c:=red p c') (d:=red p d') (v:=red p v')
  · have h' : 16*t*(1-t) = -1 := by
      apply Subtype.ext; simpa [coe_num] using ht
    simpa [map_ofNat] using congrArg (red p) h'
  · have h' : 4*c'*w₀ = -1 := by
      apply Subtype.ext; simpa [coe_num,c'] using ht'
    simpa [map_ofNat] using congrArg (red p) h'
  · rw [← map_G,← map_mul,red_eq]
    have hx := map_G (ints K).subtype m t
    change ((SunH.G (ints K) m t : ints K):K) = SunH.G K m t at hx
    rw [hx, Subring.coe_mul]
    rwa [hb4] at hG
  · have h' : c'*d'^4 = (4*t)^p := by
      apply Subtype.ext
      simpa [coe_num,c',d',htb] using hd
    simpa [map_ofNat] using congrArg (red p) h'
  · rw [← map_pow, ← map_intCast (red p) T, ← map_one (red p), ← map_neg, ← map_pow, ← map_mul,
      red_eq]
    have h' : v^2-(-1:K)^m*T = -u^2 := by linear_combination hv2
    simp [v',h',hu]
  · rw [← map_pow, ← map_one (red p), ← map_sub]
    apply red_self
    simpa [d'] using h1

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM

def CM {K : Type} [Field K] (p : ℕ) (b c u : K) : Prop :=
  ∀ (l : JacLog b) (g : JacLog c) (a : Kˣ), b*(a:K)^2 = 1 →
    Shape a c (R l g u) true ∧ ht (R l g u ^2) = 2*p

end JacCM
end

noncomputable section
open Finset PowerSeries
namespace JacCM
variable {p m : ℕ} {K : Type} [NormedField K] [IsUltrametricDist K]
    {b c : K}

private theorem root_le (hb : b^2=4*b+1) : ‖b‖ ≤ 1 := by
  have h4 : ‖(4:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 4
  have h : ‖b‖^2 ≤ max ‖b‖ 1 := by
    rw [← norm_pow,hb]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul,norm_one]
    exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) h4) le_rfl
  by_contra! h'
  rw [max_eq_left h'.le] at h
  nlinarith

private theorem root_unit (hb : b^2=4*b+1) : ‖b‖ = 1 := by
  have hb' : (4-b)^2=4*(4-b)+1 := by linear_combination hb
  have h : b*(4-b) = -1 := by linear_combination -hb
  apply le_antisymm (root_le hb)
  have h' := mul_le_of_le_one_right (norm_nonneg b) (root_le hb')
  rwa [← norm_mul,h,norm_neg,norm_one] at h'

variable [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

omit [IsUltrametricDist K] in
theorem norm_two (hp2 : p ≠ 2) : ‖(2:K)‖ = 1 := by
  have hp : p.Prime := Fact.out
  have h : ‖((2:ℕ):ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide)
      (lt_of_le_of_ne hp.two_le hp2.symm)))
  simpa only [map_natCast,Nat.cast_ofNat,map_ofNat] using (norm_algebraMap' K _).trans h

variable [CharZero K] [IsAlgClosed K]

private theorem quartic_param (hp2 : p ≠ 2) :
    ∃ t : ints K, 16*(t:K)*(1-(t:K)) = -1 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (5:K) (n:=2) (by decide)
  have h4 : ‖(4:K)‖ = 1 := by rw [show (4:K)=2^2 by norm_num, norm_pow,norm_two hp2,one_pow]
  have hr' : (2+r)^2 = 4*(2+r)+1 := by linear_combination hr
  refine ⟨⟨(2+r)/4, show ‖(2+r)/4‖ ≤ 1 by rw [norm_div,h4,div_one]; exact root_le hr'⟩,?_⟩
  change 16*((2+r)/4)*(1-(2+r)/4) = -1
  linear_combination -hr

private theorem single_pair (hm : p=2*m+1)
    (u v : K) (hu : ‖u‖ = ‖(p:K)‖) (hv : ‖v‖ = 1) (huv : u*v = p)
    (T : ℤ) (hv2 : v^2+u^2 = (-1:K)^m*T)
    (e : Bool) (hmaps : ∀ b : K, b^2 = 4*b+1 → CM p b (if e then 4-b else b) u)
    (t : ints K) (ht : 16*(t:K)*(1-(t:K)) = -1) :
    EvalPair p m (red p t) (T:Red p K) (red p (if e then t else 1-t)) := by
  have hp2 : p ≠ 2 := by omega
  let b := 4*(t:K)
  let c := if e then 4-b else b
  have hb : b^2 = 4*b+1 := by dsimp [b]; linear_combination -ht
  have hc : c^2 = 4*c+1 := by
    unfold c
    split
    · linear_combination hb
    · exact hb
  have hbn := root_unit hb
  have hcn := root_unit hc
  have hb' : b ≠ 0 := by intro h; simp [h] at hbn
  have ht' : 4*c*((if e then t else 1-t : ints K):K) = -1 := by
    cases e
    · change 4*(4*(t:K))*(1-(t:K)) = -1
      linear_combination ht
    · change 4*(4-4*(t:K))*(t:K) = -1
      linear_combination ht
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq b⁻¹ (n:=2) (by decide)
  have han : a ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at ha; exact inv_ne_zero hb' ha.symm
  let a' : Kˣ := Units.mk0 a han
  have ha' : b*(a':K)^2 = 1 := by change b*a^2 = 1; rw [ha,mul_inv_cancel₀ hb']
  obtain ⟨l,ho,he⟩ := mk_log b
  obtain ⟨g,hgo,hge⟩ := mk_log c
  obtain ⟨hs,hh⟩ := hmaps b hb l g a' ha'
  have ht0 : b/4 = (t:K) := by unfold b; ring
  exact lift_eval (Fact.out : p.Prime) hm _ _ T ht rfl ht' hbn hcn u v hu hv hv2
    (first_estimate hp2 hm l g ho he hgo hge hbn hcn u v hu hv huv a' ha' hs hh) ht0

theorem split_eval (hm : p=2*m+1)
    (u v : K) (hu : ‖u‖ = ‖(p:K)‖) (hv : ‖v‖ = 1) (huv : u*v = p)
    (T : ℤ) (hv2 : v^2+u^2 = (-1:K)^m*T)
    (e : Bool) (hmaps : ∀ b : K, b^2 = 4*b+1 → CM p b (if e then 4-b else b) u)
    (bridge : ∀ (t : Red p K), 16*t*(1-t) = -1 →
      2*(∑ n ∈ range p, (OeisA179524.a n:Red p K)) =
        (1+(1-t)^p-t^p)*SunH.Q (Red p K) m t + 2*t^p*SunH.Q (Red p K) m (1-t)) :
    ∑ n ∈ range p, OeisA179524.a n ≡ T [ZMOD (p:ℤ)^2] := by
  obtain ⟨t,ht⟩ := quartic_param (K:=K) (p:=p) (by omega)
  have ht' : 16*((1-t : ints K):K)*(1-((1-t : ints K):K)) = -1 := by
    change 16*(1-(t:K))*(1-(1-(t:K))) = -1
    linear_combination ht
  have hred : 16*red p t*(1-red p t) = -1 := by
    have h' : 16*t*(1-t) = -1 := by apply Subtype.ext; simpa [coe_num] using ht
    simpa [map_ofNat] using congrArg (red p) h'
  have h := single_pair hm u v hu hv huv T hv2 e hmaps t ht
  have h' := single_pair hm u v hu hv huv T hv2 e hmaps (1-t) ht'
  rw [show (if e then 1-t else 1-(1-t)) = 1-(if e then t else 1-t) by cases e <;> simp,
    map_sub,map_sub,map_one] at h'
  apply red_mod (K:=K)
  rw [Int.cast_sum]
  exact average_eval Fact.out hm (red_zero p) h h' (bridge _ hred)

end JacCM
end

noncomputable section
namespace JacCM
variable {p : ℕ} [Fact p.Prime]
    {K : Type} [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] [CharZero K] [IsAlgClosed K]

omit [IsUltrametricDist K] [CharZero K] [IsAlgClosed K] in
private theorem nonzero_x (hp2 : p ≠ 2) (hp5 : p ≠ 5) (x y : ℤ)
    (h : (p:ℤ)=x^2+5*y^2 ∨ 2*(p:ℤ)=x^2+5*y^2) : ‖(x:K)‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have h5 : ¬ 5 ∣ p := by
    intro hd
    rcases hp.eq_one_or_self_of_dvd _ hd with h'|h' <;> omega
  have hx : x ≠ 0 := by
    intro hx
    rw [hx,zero_pow (by decide),zero_add] at h
    omega
  have hnx : ¬ (p:ℤ) ∣ x := by
    intro hd
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.natCast_dvd.mp hd)
    have hsq : x.natAbs^2 ≤ 2*p := by
      have : (x.natAbs:ℤ)^2 ≤ 2*(p:ℤ) := by
        rw [Int.natCast_natAbs, sq_abs]
        rcases h with h|h <;> nlinarith [sq_nonneg y]
      exact_mod_cast this
    nlinarith
  have hxu : ‖(x : ℚ_[p])‖ = 1 :=
    le_antisymm (Padic.norm_int_le_one x)
      (le_of_not_gt (fun hlt => hnx (Padic.norm_intCast_lt_one_iff.mp hlt)))
  simpa only [map_intCast] using (norm_algebraMap' K _).trans hxu

/-- Choose the sign of √(-5) so that the first factor has norm |p|. -/
theorem choose_j (hp2 : p ≠ 2) (hp5 : p ≠ 5) (x y : ℤ)
    (h : (p:ℤ)=x^2+5*y^2 ∨ 2*(p:ℤ)=x^2+5*y^2) :
    ∃ j : K, j^2 = -5 ∧ ‖(x:K)+y*j‖ = ‖(p:K)‖ ∧ ‖(x:K)-y*j‖ = 1 := by
  obtain ⟨j,hj⟩ := IsAlgClosed.exists_pow_nat_eq (-5:K) (n:=2) (by decide)
  have h2 : ‖(2:K)‖ = 1 := norm_two hp2
  have hx : ‖(x:K)‖ = 1 := nonzero_x hp2 hp5 x y h
  have hprod : ‖(x:K)+y*j‖ * ‖(x:K)-y*j‖ = ‖(p:K)‖ := by
    rw [← norm_mul,← sq_sub_sq,mul_pow,hj,show (x:K)^2-(y:K)^2*(-5)=x^2+5*(y:K)^2 by ring]
    rcases h with h|h
    · rw [← show (p:K)=(x:K)^2+5*(y:K)^2 by exact_mod_cast h]
    · rw [← show 2*(p:K)=(x:K)^2+5*(y:K)^2 by exact_mod_cast h,norm_mul,h2,one_mul]
  have hj1 : ‖j‖ ≤ 1 := by
    have h5 : ‖(5:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 5
    have h' : ‖j‖^2 ≤ 1 := by rw [← norm_pow,hj,norm_neg]; exact h5
    nlinarith
  have hy : ‖(y:K)*j‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one _ _) (norm_nonneg _) hj1
  have hmax : max ‖(x:K)+y*j‖ ‖(x:K)-y*j‖ = 1 := by
    apply le_antisymm
    · apply max_le
      · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.le hy)
      · rw [sub_eq_add_neg]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.le (by rwa [norm_neg]))
    · have h' := IsUltrametricDist.norm_add_le_max ((x:K)+y*j) ((x:K)-y*j)
      rwa [show (x:K)+y*j+(x-y*j)=2*x by ring,norm_mul,hx,h2,one_mul] at h'
  rcases max_choice ‖(x:K)+y*j‖ ‖(x:K)-y*j‖ with h' | h'
  · rw [h'] at hmax
    rw [hmax,one_mul] at hprod
    exact ⟨-j,by rw [neg_sq,hj],by rw [mul_neg,← sub_eq_add_neg,hprod],
      by rw [mul_neg,sub_neg_eq_add,hmax]⟩
  · rw [h'] at hmax
    rw [hmax,mul_one] at hprod
    exact ⟨j,hj,hprod,hmax⟩

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] [CharZero K] {b j k : K}

lemma R_id (l g : JacLog b) : R l g 1 = X := by
  symm
  refine R_uniq l g 1 X (by simp) (by simp) ?_
  simp

lemma j_ne (hj : j^2 = -5) : j ≠ 0 := by
  intro h
  rw [h] at hj
  norm_num at hj

lemma k_ne (hk : k^2 = -2) : k ≠ 0 := by
  intro h
  rw [h] at hk
  norm_num at hk

lemma b_ne (hb : b^2 = 4*b+1) : b ≠ 0 := by
  intro h
  rw [h] at hb
  norm_num at hb

lemma basis_ne (hj : j^2 = -5) (x y : ℤ) (hxy : x ≠ 0 ∨ y ≠ 0) : (x:K)+y*j ≠ 0 := by
  intro he
  have h' : (x:K)^2+5*(y:K)^2 = 0 := by
    linear_combination ((x:K)-y*j)*he + (y:K)^2*hj
  have h : x^2+5*y^2 = 0 := by exact_mod_cast h'
  rcases hxy with hxy|hxy
  · nlinarith [sq_pos_of_ne_zero hxy,sq_nonneg y]
  · nlinarith [sq_pos_of_ne_zero hxy,sq_nonneg x]

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {K : Type} [Field K] [CharZero K] {b k : K} {a : Kˣ}

private theorem R_k (l : JacLog b) (g : JacLog (4-b)) (hk : k^2 = -2) :
    R l g (-k)^2 * f b X = -2*X^2 := by
  let y := Y l l 1
  let w := C (-k)*X*derivative K l.L
  have hy : y^2 = f b X := by unfold y; rw [Y_sq,R_id]
  have nyn : y ≠ 0 := by
    intro h
    have h1 : constantCoeff y = 1 := Y_cc _ _ _
    rw [h,map_zero] at h1
    exact zero_ne_one h1
  have he : derivative K l.L * y = 1 := by
    have h := R_diff l l 1
    rw [R_id,derivative_X,map_one,one_mul] at h
    exact h.symm
  have hw : w*y = C (-k)*X := by unfold w; rw [mul_assoc,he,mul_one]
  have hw' : derivative K y * y = 4*X+2*C b*X^3 := by
    have h := Y_diff l l 1
    rw [R_id,map_one,one_mul] at h
    change derivative K y = _ at h
    rw [h,mul_right_comm,he,one_mul]
  have hd : derivative K w * y^3 = C (-k)*(1-C b*X^4) := by
    have h := congrArg (derivative K) hw
    have he' : derivative K (C (-k)*X) = C (-k) := by
      rw [Derivation.leibniz,derivative_X,derivative_C,smul_zero,add_zero,smul_eq_mul,mul_one]
    rw [he',Derivation.leibniz,smul_eq_mul,smul_eq_mul] at h
    have h' : derivative K w*y^3 = C (-k)*y^2 - (w*y)*(derivative K y*y) := by
      linear_combination y^2*h
    rw [h',hw,hw',hy,f]
    ring
  have hkk : C (-k)^2 = -2 := by rw [← map_pow,neg_sq,hk,map_neg,map_ofNat]
  have hw2 : w^2*y^2 = -2*X^2 := by rw [← mul_pow, hw,mul_pow,hkk]
  have hw4 : f (4-b) w*y^4 = (1-C b*X^4)^2 := by
    calc
      _ = (y^2)^2+4*(w^2*y^2)*y^2+C (4-b)*(w^2*y^2)^2 := by unfold f; ring
      _ = _ := by rw [hw2,hy,f,map_sub,map_ofNat]; ring
  have hwr : w = R l g (-k) := by
    apply R_uniq
    · simp [w]
    · have hc : constantCoeff y = 1 := Y_cc _ _ _
      simpa [hc,cc_diff] using congrArg constantCoeff hd
    · apply mul_right_cancel₀ (pow_ne_zero 4 nyn)
      rw [← hy,mul_assoc (C (-k)^2),hw4,← mul_pow (C (-k)),← hd]
      ring
  rw [← hwr,← hy,hw2]

private theorem ht_second {w : PowerSeries K} (hb : b ≠ 0) (hw : w * f b X = -2*X^2) :
    ht w = 4 := by
  let P : Polynomial K := Polynomial.C (-2)*Polynomial.X^2
  let Q : Polynomial K := 1+Polynomial.C 4*Polynomial.X^2+Polynomial.C b*Polynomial.X^4
  have hP : P.natDegree = 2 := by
    rw [show P = _ from rfl,Polynomial.natDegree_C_mul (by norm_num : (-2:K) ≠ 0),
      Polynomial.natDegree_X_pow]
  have hQ : Q.natDegree = 4 := by
    have h1 : (1+Polynomial.C (4:K)*Polynomial.X^2).natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    unfold Q
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt,Polynomial.natDegree_C_mul hb,
      Polynomial.natDegree_X_pow]
    rw [Polynomial.natDegree_C_mul hb,Polynomial.natDegree_X_pow]
    exact h1.trans_lt (by decide)
  have hn : Q ≠ 0 := by intro h; rw [h] at hQ; simp at hQ
  have hc : IsCoprime P Q := by
    refine ⟨Polynomial.C (1/2)*(Polynomial.C 4+Polynomial.C b*Polynomial.X^2),1,?_⟩
    have h2 : Polynomial.C (1/2:K)*Polynomial.C (-2) = -1 := by
      rw [← map_mul,show (1/2:K)*(-2) = -1 by norm_num,map_neg,map_one]
    unfold P Q
    linear_combination (Polynomial.C 4+Polynomial.C b*Polynomial.X^2)*Polynomial.X^2*h2
  have he : w*(Q:PowerSeries K) = P := by
    simp only [Q,P,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_one,
      Polynomial.coe_pow,Polynomial.coe_X]
    rw [map_neg,map_ofNat,map_ofNat]
    exact hw
  rw [ht_eq (⟨P,Q,hn,hc,he⟩ : Frac w)]
  change max P.natDegree Q.natDegree = 4
  rw [hP,hQ]
  decide

private theorem second_inv {A : Type} [Field A] {b t w a : A}
    (ha : b*a^2 = 1) (ht : t ≠ 0) (h : w*(1+4*t^2+b*t^4) = -2*t^2) :
    w*(1+4*(a*t⁻¹)^2+b*(a*t⁻¹)^4) = -2*(a*t⁻¹)^2 := by
  have hna : a ≠ 0 := by intro h; simp [h] at ha
  rw [show b = 1/a^2 from (eq_div_iff (pow_ne_zero _ hna)).mpr ha] at h ⊢
  field_simp at h ⊢
  linear_combination h

theorem second_seeds (l : JacLog b) (g : JacLog (4-b)) (hb : b^2=4*b+1)
    (hk : k^2 = -2) (ha : b*(a:K)^2 = 1) :
    Shape a (4-b) (R l g (-k)) false ∧ ht (R l g (-k)^2) = 4 := by
  have hr := R_k l g hk
  refine ⟨?_,ht_second (b_ne hb) hr⟩
  have hx := Seen.X (a:=a)
  have hq := (Seen.one.add ((Seen.nat 4).mul (hx.pow 2))).add ((Seen.C b).mul (hx.pow 4))
  have hp := (Seen.C (-2:K)).mul (hx.pow 2)
  have hn : f b X ≠ 0 := by intro h; simpa [f] using congrArg constantCoeff h
  change Seen a (R l g (-k)^2) (emb (R l g (-k))^2)
  refine hp.solve' hq (by simpa [f] using hn) ?_ ?_
  · simpa [f,map_ofNat] using hr
  · have h := congrArg emb hr
    simp only [f,map_mul,map_add,map_neg,map_one,map_ofNat,map_pow] at h
    have h' : emb (C b)*emb (C (a:K))^2 = 1 := by
      rw [← map_pow,← map_mul,← map_pow,← map_mul,ha,map_one,map_one]
    simpa [map_ofNat] using second_inv h' (emb_ne X_ne_zero) h

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM

section
variable {S : Type} [CommRing S]

def tP (A t : S) := t*(1+A*t^2)
def tQ (D t : S) := 1+D*t^2
def tN (A D t : S) := 1+(3*A-D)*t^2+A*D*t^4

set_option maxHeartbeats 700000 in
private theorem tN_sq {A D b c u : S} (hb : A*D = b) (hc : A*c*(u^2)^2 = D^3)
    (hu : 3*(A-D)=2*(u^2-1)) (hA : 3*A^2+6*A*D-16*A-D^2 = 0) (t : S) :
    2*A*(tN A D t ^2*(1+4*t^2+b*t^4) -
      (tQ D t^4+4*u^2*tP A t^2*tQ D t^2+c*(u^2)^2*tP A t^4)) = 0 := by
  unfold tP tQ tN
  linear_combination
    -2*A*t^4*(A*D*t^4+3*A*t^2-D*t^2+1)^2*hb -
    2*t^4*(A*t^2+1)^4*hc +
    4*A*t^2*(A*t^2+1)^2*(D*t^2+1)^2*hu -
    2*t^4*(A-D)*(A*D*t^4+2*A*t^2+1)*hA
end

variable {K : Type} [Field K] [CharZero K] {b c u j k A D : K} {a : Kˣ}

private theorem triple_params (hb : b^2 = 4*b+1) (hj : j^2 = -5) (hk : k^2 = -2) :
    ∃ A D : K, A*D=b ∧ A*(4-b)*(((1+j)/k)^2)^2 = D^3 ∧
      3*(A-D)=2*(((1+j)/k)^2-1) ∧ 3*A^2+6*A*D-16*A-D^2 = 0 ∧
      A ≠ D ∧ (1+j)/k ≠ 0 := by
  let A := (5+15*b+j-3*j*b)/30
  let D := (-5+5*b+7*j-j*b)/10
  have hu : ((1+j)/k)^2 = 2-j := by
    rw [div_pow,hk,div_eq_iff (by norm_num : (-2:K) ≠ 0)]
    linear_combination hj
  refine ⟨A,D,?_,?_,?_,?_,?_,?_⟩
  · unfold A D
    linear_combination (b-7)*(3*b-1)/300*hj - (j-2)/10*hb
  · rw [hu]
    unfold A D
    linear_combination
      (3*b^3*j - 45*b^3 + 237*b^2*j - 2025*b^2 - 859*b*j + 7865*b - 629*j + 2605)/3000*hj +
      (7*b*j - 5*b + 161*j + 155)/100*hb
  · rw [hu]; unfold A D; ring
  · unfold A D
    linear_combination 2*(3*b^2-12*b-13)/75*hj - 4*(j-2)/5*hb
  · intro h
    have hj' : j = 1 := by unfold A D at h; linear_combination (-3/2)*h
    rw [hj'] at hj
    norm_num at hj
  · apply div_ne_zero _ (k_ne hk)
    simpa using basis_ne hj 1 1 (.inl one_ne_zero)

omit [CharZero K] in
private theorem tDiff {r : PowerSeries K} (h : r*tQ (C D) X=C u*tP (C A) X) :
    derivative K r*tQ (C D) X^2 = C u*tN (C A) (C D) X := by
  have hd : derivative K (tP (C A) X) = 1+3*C A*X^2 := by
    simp [tP,Derivation.leibniz,smul_eq_mul]
    ring
  have he : derivative K (tQ (C D) X) = 2*C D*X := by
    simp [tQ,Derivation.leibniz,smul_eq_mul]
    ring
  have h' := congrArg (derivative K) h
  rw [Derivation.leibniz,Derivation.leibniz,derivative_C,smul_zero,add_zero,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,hd,he] at h'
  unfold tP tQ tN at *
  linear_combination (1+C D*X^2)*h' - 2*C D*X*h

omit [CharZero K] in
private theorem tQ_ne (D : K) : tQ (C D) X ≠ 0 := by
  intro h
  simpa [tQ] using congrArg constantCoeff h

private theorem R_third (l : JacLog b) (g : JacLog c)
    (hb : A*D=b) (hc : A*c*(u^2)^2=D^3) (hu : 3*(A-D)=2*(u^2-1))
    (hA : 3*A^2+6*A*D-16*A-D^2 = 0) (ha : A ≠ 0) :
    R l g u * tQ (C D) X = C u * tP (C A) X := by
  let r := C u * tP (C A) X * (tQ (C D) X)⁻¹
  have he : r * tQ (C D) X = C u * tP (C A) X := by
    rw [show r = _ from rfl, mul_assoc, mul_comm (_:PowerSeries K)⁻¹,
      PowerSeries.mul_inv_cancel _ (by simp [tQ]),mul_one]
  have h : r = R l g u := by
    apply R_uniq
    · simpa [tP,tQ] using congrArg constantCoeff he
    · simpa [tN,tQ,cc_diff] using congrArg constantCoeff (tDiff he)
    · have hb' : C A * C D = C b := by rw [← map_mul,hb]
      have hc' : C A*C c*(C u^2)^2 = C D^3 := by
        rw [← map_mul,← map_pow,← map_pow,← map_mul,hc,map_pow]
      have hu' : 3*(C A-C D)=2*(C u^2-1) := by
        simpa [map_ofNat] using congrArg C hu
      have hA' : 3*C A^2+6*C A*C D-16*C A-C D^2 = 0 := by
        simpa [map_ofNat] using congrArg C hA
      have hn : 2*C A ≠ 0 := by
        intro hz
        have hz' := congrArg constantCoeff hz
        simp [map_ofNat,ha] at hz'
      have hN := sub_eq_zero.mp ((mul_eq_zero.mp (tN_sq hb' hc' hu' hA' X)).resolve_left hn)
      apply mul_right_cancel₀ (pow_ne_zero 4 (tQ_ne D))
      have hd := tDiff he
      calc
        _ = (derivative K r*tQ (C D) X^2)^2*f b X := by ring
        _ = C u^2*(tN (C A) (C D) X ^2*f b X) := by rw [hd]; ring
        _ = _ := by
          unfold f
          rw [hN]
          have h2 := congrArg (fun z => z^2) he
          simp only [mul_pow] at h2
          linear_combination -(C u)^2*(4*tQ (C D) X^2 +
            C c*(r^2*tQ (C D) X^2+C u^2*tP (C A) X^2))*h2
  rwa [← h]

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM

private theorem triple_rev {S : Type} [Field S] {A D a u t w : S}
    (ha : A*D*a^2=1) (ht : t ≠ 0) (hw : w ≠ 0) (h : w*tQ D t = u*tP A t) :
    (u^2*a*A/D)*w⁻¹ * tQ D (a*t⁻¹) = u*tP A (a*t⁻¹) := by
  have hnA : A ≠ 0 := by intro hz; simp [hz] at ha
  have hnD : D ≠ 0 := by intro hz; simp [hz] at ha
  have hQ : A*t^3*tQ D (a*t⁻¹) = tP A t := by
    unfold tP tQ
    field_simp
    linear_combination ha
  have hP : D*t^3*tP A (a*t⁻¹) = a*tQ D t := by
    unfold tP tQ
    field_simp
    linear_combination a*ha
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hnD (pow_ne_zero 3 ht)) hw)
  calc
    _ = a*u*(u*(A*t^3*tQ D (a*t⁻¹))) := by field_simp
    _ = a*u*(w*tQ D t) := by rw [hQ,h]
    _ = u*w*(D*t^3*tP A (a*t⁻¹)) := by rw [hP]; ring
    _ = _ := by ring

variable {K : Type} [Field K] [CharZero K] {b c u j k A D : K} {a : Kˣ}

omit [CharZero K] in
private theorem ht_third {w : PowerSeries K} (hA : A ≠ 0) (hu : u ≠ 0) (hne : A ≠ D)
    (h : w*tQ (C D) X = C u*tP (C A) X) : ht (w^2) = 6 := by
  let P : Polynomial K := Polynomial.C u * tP (Polynomial.C A) Polynomial.X
  let Q : Polynomial K := tQ (Polynomial.C D) Polynomial.X
  have hP : P.natDegree = 3 := by
    unfold P tP
    have hA' : (1+Polynomial.C A*Polynomial.X^2).natDegree = 2 := by
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt,Polynomial.natDegree_C_mul hA,
        Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_C_mul hA,Polynomial.natDegree_X_pow]
      simp
    have hA'' : 1+Polynomial.C A*Polynomial.X^2 ≠ 0 := by intro h; simp [h] at hA'
    rw [Polynomial.natDegree_C_mul hu,Polynomial.natDegree_mul Polynomial.X_ne_zero hA'',
      hA',Polynomial.natDegree_X]
  have hQ : Q.natDegree ≤ 2 := by
    unfold Q tQ
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hn : Q ≠ 0 := by
    intro hz
    have he := congrArg (Polynomial.eval 0) hz
    simp [Q,tQ] at he
  have hc : IsCoprime P Q := by
    unfold P tP Q tQ
    apply IsCoprime.mul_left
    · refine ⟨Polynomial.C u⁻¹,0,?_⟩
      rw [zero_mul,add_zero,← map_mul,inv_mul_cancel₀ hu,map_one]
    apply IsCoprime.mul_left
    · exact ⟨-Polynomial.C D*Polynomial.X,1,by ring⟩
    · have hD : D-A ≠ 0 := sub_ne_zero.mpr hne.symm
      refine ⟨Polynomial.C (D-A)⁻¹ * Polynomial.C D,-(Polynomial.C (D-A)⁻¹ * Polynomial.C A),?_⟩
      have h' : Polynomial.C (D-A)⁻¹ * (Polynomial.C D-Polynomial.C A)=1 := by
        rw [← map_sub,← map_mul,inv_mul_cancel₀ hD,map_one]
      linear_combination h'
  have he : w*(Q:PowerSeries K) = P := by
    simpa only [Q,P,tP,tQ,Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X] using h
  rw [ht_sq (show IsRat w from ⟨P,Q,hn,he⟩),ht_eq (⟨P,Q,hn,hc,he⟩ : Frac w)]
  change 2*max P.natDegree Q.natDegree = 6
  omega

theorem third_seeds (l : JacLog b) (g : JacLog (4-b)) (hb : b^2=4*b+1) (hj : j^2 = -5)
    (hk : k^2 = -2) (ha : b*(a:K)^2 = 1) :
    Shape a (4-b) (R l g ((1+j)/k)) true ∧ ht (R l g ((1+j)/k)^2) = 6 := by
  obtain ⟨A,D,hb',hc,hu,hA,hne,hu'⟩ := triple_params hb hj hk
  have hnA : A ≠ 0 := by intro hz; rw [hz,zero_mul] at hb'; exact b_ne hb hb'.symm
  have hnD : D ≠ 0 := by intro hz; rw [hz,mul_zero] at hb'; exact b_ne hb hb'.symm
  let u := (1+j)/k
  have hr := R_third l g hb' hc hu hA hnA
  have hzero := R_ne l g hu'
  refine ⟨?_,ht_third hnA hu' hne hr⟩
  let e := u^2*(a:K)*A/D
  have he : (4-b)*e^2=1 := by
    have hh : A*(4-b)*(u^2)^2 = D^3 := hc
    unfold e
    rw [div_pow,← mul_div_assoc,div_eq_iff (pow_ne_zero _ hnD)]
    linear_combination ((a:K)^2*A)*hh + D^2*((a:K)^2*hb' + ha)
  refine ⟨e,he,?_⟩
  have hx := Seen.X (a:=a)
  have hq := Seen.one.add ((Seen.C D).mul (hx.pow 2))
  have hp := (Seen.C u).mul (hx.mul (Seen.one.add ((Seen.C A).mul (hx.pow 2))))
  refine hp.solve' hq (tQ_ne D) hr ?_
  let φ : K →+* Mer K := emb.comp C
  have h' : φ A * φ D * φ (a:K)^2 = 1 := by
    rw [← map_pow,← map_mul,← map_mul,hb',ha,map_one]
  have he' : emb (C e) = (φ u)^2*φ (a:K)*φ A/φ D := by
    change φ e = _
    unfold e
    rw [map_div₀,map_mul,map_mul,map_pow]
  rw [he']
  apply triple_rev h' (emb_ne X_ne_zero) (emb_ne hzero)
  simpa only [φ,tP,tQ,u,RingHom.comp_apply,map_mul,map_pow,map_one,map_add] using congrArg emb hr

end JacCM
end

noncomputable section
open PowerSeries
namespace JacCM
variable {p m : ℕ} {K : Type} [Field K] [CharZero K] {b j k : K}

private theorem sq_parity' (t : ℤ) : t^2%4=t%2 := by
  rw [sq,Int.mul_emod]
  have hi : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases hi with hi|hi|hi|hi <;> rw [hi] <;> norm_num <;> omega

theorem CM_other (x y : ℤ) (hp : p = 2*m+1)
    (h : 2*(p:ℤ) = x^2+5*y^2) (hb : b^2 = 4*b+1) (hj : j^2 = -5) (hk : k^2 = -2)
    (thirds : ∀ (l : JacLog b) (g : JacLog (4-b)) (a : Kˣ) (j' : K),
      (j')^2 = -5 → b*(a:K)^2 = 1 →
      Shape a (4-b) (R l g ((1+j')/k)) true ∧ ht (R l g ((1+j')/k)^2) = 6)
    (second : ∀ (l : JacLog b) (g : JacLog (4-b)) (a : Kˣ), b*(a:K)^2 = 1 →
      Shape a (4-b) (R l g (-k)) false ∧ ht (R l g (-k)^2) = 4) :
    CM p b (4-b) (((x:K)+y*j)/k) := by
  intro l g a ha
  let U := (1+j)/k
  let V := (1+(-j))/k
  have hl (r s : ℤ) : (r:K)*U+s*V = (((r+s:ℤ):K)+((r-s:ℤ):K)*j)/k := by
    dsimp [U,V]
    push_cast
    ring
  have hne (r s : ℤ) (he : decide ((r+s)%2=1) = true) : (r:K)*U+s*V ≠ 0 := by
    rw [hl]
    exact div_ne_zero (basis_ne hj _ _ (by simp only [decide_eq_true_eq] at he; omega)) (k_ne hk)
  have hU : U ≠ 0 := by simpa using hne 1 0 (by decide)
  have hV : V ≠ 0 := by simpa using hne 0 1 (by decide)
  have hUV : U+V = -k := by
    unfold U V
    rw [← add_div,div_eq_iff (k_ne hk)]
    linear_combination hk
  obtain ⟨hsU,htU⟩ := thirds l g a j hj ha
  obtain ⟨hsV,htV⟩ := thirds l g a (-j) (by rw [neg_sq,hj]) ha
  obtain ⟨hsUV,htUV⟩ := second l g a ha
  rw [← hUV] at hsUV htUV
  have hb' : (4-b)^2=4*(4-b)+1 := by linear_combination hb
  have hs := shape_all l g (b_ne hb') U V hU hV hne hsU hsV hsUV
  have hx := sq_parity' x
  have hy := sq_parity' y
  let r := (x+y)/2
  let s := (x-y)/2
  have hrs : r+s=x := by unfold r s; omega
  have hrs' : r-s=y := by unfold r s; omega
  have hpar : decide ((r+s)%2=1) = true := by apply decide_eq_true; omega
  have hr := hs r s
  have hd := CM_height l g hb' U V (fun i j => (hs i j).rat) r s
  rw [hl,hpar,hrs,hrs'] at hr
  change ht (R l g U ^2) = 6 at htU
  change ht (R l g V ^2) = 6 at htV
  rw [hl,hrs,hrs',htU,htV,htUV] at hd
  refine ⟨hr,?_⟩
  have he : (ht (R l g (((x:K)+y*j)/k)^2):ℤ) = 2*p := by
    rw [hd,h,← hrs,← hrs']
    norm_num
    ring
  exact_mod_cast he

end JacCM
end

noncomputable section
open Finset
namespace JacCM

theorem other_split (p : ℕ) [Fact p.Prime]
    (h_mod : (p : ℤ) ≡ 3 [ZMOD 20] ∨ (p : ℤ) ≡ 7 [ZMOD 20])
    (x y : ℤ) (h_sq : 2*(p : ℤ) = x ^ 2 + 5 * y ^ 2)
    (CM_other' : ∀ {m : ℕ} {b j k : PadicAlgCl p}, p = 2*m+1 →
      b^2 = 4*b+1 → j^2 = -5 → k^2 = -2 → CM p b (4-b) (((x:PadicAlgCl p)+y*j)/k))
    (bridge : ∀ m, p = 2*m+1 → ∀ t : Red p (PadicAlgCl p), 16*t*(1-t) = -1 →
      2*(∑ n ∈ range p, (OeisA179524.a n:Red p (PadicAlgCl p))) =
        (1+(1-t)^p-t^p)*SunH.Q _ m t + 2*t^p*SunH.Q _ m (1-t)) :
    ∑ n ∈ range p, OeisA179524.a n ≡ 2*x^2-2*(p:ℤ) [ZMOD (p:ℤ)^2] := by
  simp only [Int.ModEq] at h_mod
  have hp2 : p ≠ 2 := by omega
  have hp5 : p ≠ 5 := by omega
  obtain ⟨m,hm⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  obtain ⟨j,hj,hπ,hβ⟩ := choose_j (K:=PadicAlgCl p) hp2 hp5 x y (.inr h_sq)
  obtain ⟨k,hk⟩ := IsAlgClosed.exists_pow_nat_eq (-2:PadicAlgCl p) (n:=2) (by decide)
  have hh : 2*(p:PadicAlgCl p) = (x:PadicAlgCl p)^2+5*(y:PadicAlgCl p)^2 := by exact_mod_cast h_sq
  have hk' : ‖k‖ = 1 := by
    have h : ‖k‖^2 = 1 := by rw [← norm_pow,hk,norm_neg,norm_two hp2]
    nlinarith [norm_nonneg k]
  have hu : ‖((x:PadicAlgCl p)+y*j)/k‖ = ‖(p:PadicAlgCl p)‖ := by rw [norm_div,hπ,hk',div_one]
  have hv : ‖-((x:PadicAlgCl p)-y*j)/k‖ = 1 := by rw [norm_div,norm_neg,hβ,hk',div_one]
  apply split_eval hm _ _ hu hv _ _ _ true _ (bridge m hm)
  · rw [div_mul_div_comm,← pow_two,hk,div_eq_iff (by norm_num : (-2:PadicAlgCl p) ≠ 0)]
    linear_combination (y:PadicAlgCl p)^2*hj + hh
  · have he : Odd m := ⟨m/2,by omega⟩
    rw [he.neg_one_pow,div_pow,div_pow,hk,neg_sq]
    push_cast
    linear_combination -(y:PadicAlgCl p)^2*hj - hh
  · exact fun _ hb => CM_other' hm hb hj hk

end JacCM
end

open OeisA179524
namespace OpenProblemsAttempt

theorem solution (p : ℕ) (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 3 [ZMOD 20] ∨ (p : ℤ) ≡ 7 [ZMOD 20])
    (x y : ℤ) (h_sq : 2 * (p : ℤ) = x ^ 2 + 5 * y ^ 2) :
    ∑ k ∈ Finset.range p, a k ≡ 2 * x ^ 2 - 2 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  letI : Fact p.Prime := ⟨hp⟩
  apply JacCM.other_split p h_mod x y h_sq
  · intro m b j k hm hb hj hk
    exact JacCM.CM_other x y hm h_sq hb hj hk
      (fun l g _ _ hj' ha => JacCM.third_seeds l g hb hj' hk ha)
      (fun l g _ ha => JacCM.second_seeds l g hb hk ha)
  · exact fun m hm => SunH.to_quartic p m hp hm (JacCM.red_zero p)

end OpenProblemsAttempt

