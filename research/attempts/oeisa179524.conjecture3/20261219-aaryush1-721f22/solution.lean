import FormalConjectures.OEIS.«179524»
/-!
# A179524 conjecture 3

This proof uses an explicit polynomial differential equation for the finite
Clausen square, a binomial column recurrence, and a polynomial coefficient
change under a degree-five substitution. The change uses the derivative
of homogeneous monomials, with no inversion of formal series. The final
calculation adjoins a square root of five in a quadratic algebra.

For earlier formalizations see google-deepmind/formal-conjectures PRs 8762
and 8865 and PALOMAR-2026-12-03-000040. The outline in Mira Leung’s README
informed the choice of an explicit substitution on the cubic and the
perturbation in the quadratic transform. The formulas here were independently
computed, and the Lean implementation was written from scratch.
-/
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
variable {R : Type*} [CommRing R]

def wr (N D : R[X]) := derivative N * D - N * derivative D

lemma pull (p m i j : ℕ) (hp : p.Prime) (hm : p=2*m+1) (h : i+j=4*m)
    (hz : (p:R)=0) (a d : R[X]) :
    (wr (X*a) d * ((X*a)^i*d^j)).coeff (2*m) =
      if i=2*m then (eval 0 a * eval 0 d)^p else 0 := by
  rcases lt_trichotomy i (2*m) with hl|he|hg
  · rw [if_neg hl.ne]
    have hu := SunPlus.unit_p hp (by rw [hz,zero_pow (by decide)] : (p:R)^2=0)
      (show 0 < i+1 by omega) (by omega)
    have hc : (i:R)+1 + ((j:R)+1)=0 := by
      have e := congrArg (Nat.cast : ℕ → R) (show i+1+(j+1)=2*p by omega)
      push_cast at e
      rwa [hz,mul_zero] at e
    have hc' : (i:R[X])+1+((j:R[X])+1)=0 := by
      simpa only [map_add,map_natCast,map_one,map_zero] using congrArg C hc
    have hd (n : R[X]) : C ((i+1:ℕ):R)*(wr n d*(n^i*d^j)) =
        derivative (n^(i+1)*d^(j+1)) := by
      rw [wr,derivative_mul,derivative_pow,derivative_pow,Nat.add_sub_cancel,Nat.add_sub_cancel,
        pow_succ n i,pow_succ d j]
      simp only [map_add,map_natCast,Nat.cast_succ,map_one]
      linear_combination -(n*n^i*d^j*derivative d)*hc'
    apply hu.mul_left_cancel
    rw [mul_zero,← coeff_C_mul,hd,coeff_derivative]
    rw [← Nat.cast_add_one, show 2*m+1=p by omega,hz,mul_zero]
  · subst i
    rw [show j=2*m by omega, if_pos rfl,mul_pow,mul_assoc (X^(2*m)),mul_left_comm,
      coeff_X_pow_mul',if_pos le_rfl,Nat.sub_self,coeff_zero_eq_eval_zero]
    rw [wr,derivative_mul,derivative_X]
    simp only [eval_mul,eval_X,eval_pow,eval_add,eval_sub,one_mul,zero_mul,add_zero,
      sub_zero]
    rw [show p=2*m+1 from hm,pow_succ,mul_pow,mul_comm]
  · rw [if_neg (by omega),mul_pow,mul_assoc (X^i),mul_left_comm]
    rw [coeff_X_pow_mul',if_neg (by omega)]

end
end SunH
namespace SunH
variable {R : Type*} [CommRing R]

lemma p_power (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)=0)
    (w v : R[X]) : (w^p*v).coeff (2*m) = (eval 0 w)^p * v.coeff (2*m) := by
  have hw : derivative (w^p)=0 := by rw [derivative_pow,hz,map_zero,zero_mul,zero_mul]
  rw [coeff_mul]
  rw [sum_eq_single_of_mem (0,2*m) (by simp)]
  · simp [coeff_zero_eq_eval_zero]
  rintro ⟨i,j⟩ hij h
  have e : i+j=2*m := by simpa using hij
  simp only [Ne,Prod.mk.injEq] at h
  have hu := SunPlus.unit_p hp (by rw [hz,zero_pow (by decide)] : (p:R)^2=0)
    (show 0 < i by omega) (by omega)
  have z : (w^p).coeff i=0 := by
    apply hu.mul_right_cancel
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    rw [zero_mul,Nat.cast_succ,← coeff_derivative,hw,coeff_zero]
  dsimp only
  rw [z,zero_mul]

end SunH

namespace SunH
noncomputable section
variable {R : Type*} [CommRing R]

def F (n d : R[X]) (t : R) :=
  n*d*((n^2+C (4*t)*d^2)+4*n*d)

def H (t : R) (m : ℕ) :=
  ∑ k ∈ range (m/2+1), (4:R)^(m-k)*m.choose (2*k)*(Nat.centralBinom k:R)*t^k

def diagTerm (t : R) (m i : ℕ) :=
  if 2*(i/2)=i then (4:R)^(m-i/2)*m.choose i*(Nat.centralBinom (i/2):R)*t^(i/2) else 0

lemma diag_sum (t : R) (m : ℕ) : ∑ i ∈ range (m+1), diagTerm t m i = H t m := by
  rw [← sum_filter_of_ne (p:=fun i => 2*(i/2)=i) (by
    intro i _ hi; by_contra h; exact hi (if_neg h))]
  unfold H
  symm
  refine sum_bij' (fun k _ => 2*k) (fun i _ => i/2) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [mem_filter,mem_range] at *; omega
  · intro i hi; simp only [mem_filter,mem_range] at *; omega
  · intros; omega
  · intro i hi; exact (mem_filter.mp hi).2
  · intro k _; simp [diagTerm]

def rowP (t : R) (n d : R[X]) (m i : ℕ) :=
  (n*d)^m*((n^2+C (4*t)*d^2)^i*(4*n*d)^(m-i)*(m.choose i:R[X]))

lemma row_pf (p m i : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hi : i ≤ m)
    (hz : (p:R)=0) (a d : R[X]) (t : R) :
    (wr (X*a) d * rowP t (X*a) d m i).coeff (2*m) =
       (eval 0 a * eval 0 d)^p * diagTerm t m i := by
  let n := X*a
  let u (k : ℕ) := C ((4*t)^(i-k)*4^(m-i)*(i.choose k:R)*(m.choose i:R))
  let term (k : ℕ) := u k * (wr n d * (n^(m+2*k+(m-i))*d^(m+2*(i-k)+(m-i))))
  have he : wr (X*a) d*rowP t (X*a) d m i =
      ∑ k ∈ range (i+1), term k := by
    rw [rowP,add_pow,sum_mul,sum_mul,mul_sum,mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [term,u,n,map_mul,map_pow,map_natCast,map_ofNat,mul_pow,pow_add,pow_mul]
    ring
  have ht (k : ℕ) (hk : k ∈ range (i+1)) : (term k).coeff (2*m)=
      ((4*t)^(i-k)*4^(m-i)*(i.choose k:R)*(m.choose i:R)) *
      (if 2*k=i then (eval 0 a*eval 0 d)^p else 0) := by
    rw [mem_range] at hk
    have e : m+2*k+(m-i)=2*m ↔ 2*k=i := by omega
    simp only [term,u,n,coeff_C_mul,
      pull p m (m+2*k+(m-i)) (m+2*(i-k)+(m-i)) hp hm (by omega) hz a d,e]
  rw [he,finsetSum_coeff,sum_eq_single_of_mem (i/2) (mem_range.mpr (by omega)),
    ht _ (mem_range.mpr (by omega)),diagTerm]
  · split
    · next h =>
      have e : i-i/2=i/2 := by omega
      have h1 : (i.choose (i/2):R) = (Nat.centralBinom (i/2):R) := by
        unfold Nat.centralBinom
        rw [h]
      rw [h1,e,mul_pow,show m-i/2=i/2+(m-i) by omega,pow_add]
      ring
    · simp
  intro k hk hne
  rw [ht k hk,if_neg (by omega),mul_zero]

lemma pullback (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (hz : (p:R)=0) (a d : R[X]) (t : R) :
    (wr (X*a) d * F (X*a) d t ^m).coeff (2*m) =
       (eval 0 a * eval 0 d)^p * H t m := by
  rw [F,mul_pow,add_pow,mul_sum,mul_sum,finsetSum_coeff,← diag_sum,mul_sum]
  exact sum_congr rfl fun i hi => row_pf p m i hp hm (by rw [mem_range] at hi;omega) hz a d t

end
end SunH

namespace SunH
noncomputable section
variable {R : Type*} [CommRing R]

def u (r x : R) := r+(3*r-5)*x+(r-2)*x^2
def v (r x : R) := 1+(3*r-5)*x+(5-2*r)*x^2
def u1 (r x : R) := (3*r-5)+2*(r-2)*x
def v1 (r x : R) := (3*r-5)+2*(5-2*r)*x
def Jacob (r x : R) := (u r x+2*x*u1 r x)*v r x-2*x*u r x*v1 r x

set_option maxHeartbeats 2200000 in
lemma deg5 (r x : R) (hr : r^2=5) :
    Jacob r x ^ 2 * (x^2+4*x+2+r) =
    5 * (x^2 * u r x ^ 4 -4*x*u r x ^ 2 * v r x ^ 2 + (2+r)*v r x ^ 4) := by
  unfold Jacob u1 v1 u v
  linear_combination (
    r^3*(-76*x^8 + 420*x^7 - 915*x^6 + 1542*x^5 - 270*x^4 - 90*x^3 + 9*x^2) +
    r^2*(-x^10 - 24*x^9 + 487*x^8 - 3036*x^7 + 5948*x^6 - 8436*x^5 + 3003*x^4 + 126*x^3 - 41*x^2 - 6*x) +
    r*(4*x^10 + 98*x^9 - 1133*x^8 + 7010*x^7 - 12787*x^6 + 15808*x^5 - 8082*x^4 + 1052*x^3 - 31*x^2 + 16*x + 1) - 4*x^10 - 100*x^9 + 945*x^8 - 5190*x^7 + 9120*x^6 - 10266*x^5 + 6355*x^4 - 1700*x^3 + 250*x^2 - 40*x + 2)*hr

lemma jac (r : R) :
    wr (X*(-(u (C r) X)^2)) ((v (C r) X)^2) =
      -(u (C r) X)*(v (C r) X)*Jacob (C r) X := by
  have hu : derivative (u (C r) X) = u1 (C r) X := by
    simp only [u,u1,derivative_mul,map_add,map_sub,derivative_X,derivative_C,derivative_sq,
      derivative_ofNat,map_ofNat]
    ring
  have hv : derivative (v (C r) X) = v1 (C r) X := by
    simp only [v,v1,derivative_mul,map_add,map_sub,derivative_X,derivative_C,derivative_sq,
      derivative_ofNat,derivative_one,map_ofNat]
    ring
  simp only [wr,derivative_mul,derivative_X,map_neg,derivative_sq,hu,hv,Jacob,map_ofNat]
  ring

lemma deq (t r : R) (hr : r^2=5) (ht : 4*t=2+r) :
    wr (X*(-(u (C r) X)^2)) ((v (C r) X)^2) ^ 2 * F X 1 t =
    (-5)*F (X*(-(u (C r) X)^2)) ((v (C r) X)^2) t := by
  have h := deg5 (C r) X (by rw [← map_pow,hr,map_ofNat])
  rw [jac,F,F,ht,map_add,map_ofNat]
  linear_combination X * u (C r) X ^ 2 * v (C r) X ^ 2 * h

end
end SunH

namespace SunH
noncomputable section
variable {R : Type*} [CommRing R]

lemma zero_inert (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (h5 : 5 < p)
    (hz : (p:R)=0) (hleg : (-5:R)^m = -1) (t r : R) (hr : r^2=5) (ht : 4*t=2+r) :
    H t m = 0 := by
  let a := -(u (C r) X)^2
  let d := (v (C r) X)^2
  let w := wr (X*a) d
  have ha : eval 0 a * eval 0 d = (-5:R) := by simp [a,d,u,v,hr]
  have hw : eval 0 w = (-5:R) := by
    change eval 0 (wr (X*a) d) = _
    rw [wr,derivative_mul,derivative_X]
    simpa using ha
  have hi : w^2*F X 1 t=(-5)*F (X*a) d t := deq t r hr ht
  have e : w^p*F X 1 t ^m = -(w*F (X*a) d t^m) := by
    have hn : (-5:R[X])^m = -1 := by
      simpa only [map_pow,map_neg,map_ofNat,map_one] using congrArg C hleg
    rw [show w^p=w*(w^2)^m by rw [hm,pow_succ,pow_mul,mul_comm],mul_assoc,← mul_pow,hi,
      mul_pow,hn]
    ring
  have c := congrArg (fun P : R[X] => P.coeff (2*m)) e
  have h0 := pullback p m hp hm hz 1 1 t
  have hx : (F X 1 t ^m).coeff (2*m) = H t m := by simpa [wr] using h0
  rw [p_power p m hp hm hz,hw,hx,coeff_neg,pullback p m hp hm hz,ha] at c
  have u2 := SunPlus.unit_p hp (by rw [hz,zero_pow (by decide)] : (p:R)^2=0)
    (show 0 < 2 by decide) (by omega)
  have u5 := SunPlus.unit_p hp (by rw [hz,zero_pow (by decide)] : (p:R)^2=0)
    (show 0 < 5 by decide) h5
  push_cast at u2 u5
  apply (u2.mul (u5.neg.pow p)).mul_left_cancel
  linear_combination c

end
end SunH

namespace SunH
lemma minus_five (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1)
    (h : (p:ℤ) ≡ 11 [ZMOD 20] ∨ (p:ℤ) ≡ 13 [ZMOD 20] ∨ (p:ℤ) ≡ 17 [ZMOD 20] ∨
      (p:ℤ) ≡ 19 [ZMOD 20]) :
    (-5:ZMod p)^m = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have he : (p:ℤ)%20=11 ∨ (p:ℤ)%20=13 ∨ (p:ℤ)%20=17 ∨ (p:ℤ)%20=19 := by
    change (p:ℤ)%20=11%20 ∨ (p:ℤ)%20=13%20 ∨ (p:ℤ)%20=17%20 ∨ (p:ℤ)%20=19%20 at h
    omega
  have ht : legendreSym p (-5) = -1 := by
    have h5 : legendreSym p 5 = legendreSym 5 p := by
      exact legendreSym.quadratic_reciprocity_one_mod_four (p:=5) (by decide) (by omega : p≠2)
    rw [legendreSym.at_neg (by omega : p≠2),h5,legendreSym.mod 5]
    have h4 : (p:ZMod 4)=((p%4:ℕ):ZMod 4) := by simp
    rw [h4]
    rcases he with h|h|h|h
    · rw [show p%4=3 by omega,show (p:ℤ)%(5:ℕ)=1 by omega]; decide +kernel
    · rw [show p%4=1 by omega,show (p:ℤ)%(5:ℕ)=3 by omega]; decide +kernel
    · rw [show p%4=1 by omega,show (p:ℤ)%(5:ℕ)=2 by omega]; decide +kernel
    · rw [show p%4=3 by omega,show (p:ℤ)%(5:ℕ)=4 by omega]; decide +kernel
  have e := legendreSym.eq_pow p (-5)
  rw [ht,show p/2=m by omega] at e
  push_cast at e
  exact e.symm
end SunH

namespace SunH
noncomputable section
variable {R : Type*} [CommRing R]

def weight (m k : ℕ) : ℤ := (m.choose (2*k):ℤ)*Nat.centralBinom k

lemma weight_step (m k : ℕ) :
    ((k:ℤ)+1)^2*weight m (k+1)=((m:ℤ)-2*k)*(m-2*(k:ℤ)-1)*weight m k := by
  have he := SunPlus.choose_step (R:=ℤ) m (2*k)
  have hf := SunPlus.choose_step (R:=ℤ) m (2*k+1)
  have hu := SunPlus.step2 (R:=ℤ) k
  push_cast at he hf
  have h : 2*((k:ℤ)+1)*(2*k+1)*m.choose (2*k+2) =
      (m-2*(k:ℤ))*(m-2*(k:ℤ)-1)*m.choose (2*k) := by
    linear_combination (2*(k:ℤ)+1)*hf + (m-2*(k:ℤ)-1)*he
  apply mul_left_cancel₀ (show 2*(2*(k:ℤ)+1) ≠ 0 by positivity)
  unfold weight
  rw [show 2*(k+1)=2*k+2 by omega]
  linear_combination ((k:ℤ)+1)*Nat.centralBinom (k+1)*h +
    (m-2*(k:ℤ))*(m-2*(k:ℤ)-1)*m.choose (2*k)*hu

lemma weight_eq (p m k : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hk : k < p)
    (ι : ZMod (p^2) →+* R) (hz : (p:R)=0) :
    (4:R)^k * ι (b p m k) = weight m k := by
  induction k with
  | zero => simp [b,weight]
  | succ k ih =>
    have h := congrArg ι (b_step p m k hp hm hk)
    have hs : ι (s0 p m)=0 := by simp [s0,hz]
    simp only [fact2,map_mul,map_add,map_one,map_natCast,map_ofNat,hs,add_zero] at h
    have he := congrArg (Nat.cast : ℕ → R) hm
    rw [hz] at he
    push_cast at he
    have e1 : (4*(k:R)+1)= -2*((m:R)-2*k) := by linear_combination -he
    have e2 : (4*(k:R)+3)= -2*((m:R)-2*k-1) := by linear_combination -he
    rw [e1,e2] at h
    have w := congrArg (Int.cast : ℤ → R) (weight_step m k)
    push_cast at w
    have u2 := SunPlus.unit_p hp (by rw [hz,zero_pow (by decide)] : (p:R)^2=0)
      (show 0 < 2 by decide) (by have := hp.two_le; omega)
    have uk := SunPlus.unit_p hp (by rw [hz,zero_pow (by decide)] : (p:R)^2=0)
      (show 0 < k+1 by omega) hk
    push_cast at uk u2
    apply ((u2.mul uk).pow 2).mul_left_cancel
    rw [pow_succ]
    linear_combination (4:R)^k*h - 4*w +
      4*((m:R)-2*k)*(m-2*(k:R)-1)*ih (by omega)

lemma hasse (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (ι : ZMod (p^2) →+* R)
    (hz : (p:R)=0) (t : R) :
    (4:R)^m * (series (b p m) p).eval₂ ι t = H t m := by
  rw [series,eval₂_finsetSum,mul_sum,H]
  let z := fun k : ℕ => (4:R)^m * (C (b p m k)*X^k).eval₂ ι t
  trans ∑ k ∈ range (m/2+1), z k
  · symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    rw [mem_range] at hk
    obtain ⟨w,hw⟩ := b_low p m k hm (by omega)
    simp [z,eval₂_mul,hw,hz]
  · apply sum_congr rfl
    intro k hk
    rw [mem_range] at hk
    have he := weight_eq p m k hp hm (by omega) ι hz
    unfold z
    rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    have h4 : (4:R)^m=4^(m-k)*4^k := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
    rw [h4,mul_assoc,← mul_assoc ((4:R)^k),he]
    simp [weight,mul_assoc]

end
end SunH

namespace SunH
noncomputable section

abbrev Five (n : ℕ) := QuadraticAlgebra (ZMod n) 5 0

def red (p : ℕ) := ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self _ (by decide)) (ZMod p)

def down (p : ℕ) : Five (p^2) →+* Five p where
  toFun x := ⟨red p x.re, red p x.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := QuadraticAlgebra.ext (map_one (red p)) (map_zero (red p))
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp [map_ofNat]

lemma red_mul (p : ℕ) (hp : p.Prime) (x y : ZMod (p^2))
    (hx : red p x = 0) (hy : red p y = 0) : x*y=0 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val y,map_natCast,ZMod.natCast_eq_zero_iff] at hy
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  rw [← ZMod.natCast_zmod_val x,← ZMod.natCast_zmod_val y,ha,hb,Nat.cast_mul,Nat.cast_mul,
    mul_mul_mul_comm,← pow_two,ZMod.natCast_pow_eq_zero_of_le p (le_refl 2),zero_mul]

lemma down_zero (p : ℕ) (hp : p.Prime) (x : Five (p^2)) (hx : down p x=0) :
    x^2=0 := by
  have ha : red p x.re = 0 := congrArg QuadraticAlgebra.re hx
  have hb : red p x.im = 0 := congrArg QuadraticAlgebra.im hx
  rw [pow_two x]
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.re_mul,red_mul p hp _ _ ha ha,mul_assoc,red_mul p hp _ _ hb hb]
    simp
  · rw [QuadraticAlgebra.im_mul,red_mul p hp _ _ ha hb,red_mul p hp _ _ hb ha]
    simp

lemma five_root (n : ℕ) : (QuadraticAlgebra.omega:Five n)^2 = 5 := by
  rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk]
  exact (congrArg (algebraMap (ZMod n) (Five n)) (rfl : (5:ZMod n)=5)).trans
    (map_ofNat (algebraMap (ZMod n) (Five n)) 5)

lemma choose_t (p : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    ∃ t : Five (p^2), 4*t=2+QuadraticAlgebra.omega ∧ 16*t*(1-t)= -1 := by
  have hz : (p:Five (p^2))^2=0 := by
    simpa only [map_natCast,map_pow,map_zero] using congrArg (algebraMap (ZMod (p^2))
      (Five (p^2))) (ZMod.natCast_pow_eq_zero_of_le p (le_refl 2))
  have hu := SunPlus.unit_p hp hz (show 0 < 4 by decide) (by omega)
  push_cast at hu
  obtain ⟨z,hz⟩ := hu.exists_right_inv
  let r : Five (p^2) := QuadraticAlgebra.omega
  let t := z*(2+r)
  have ht : 4*t=2+r := by unfold t; rw [← mul_assoc,hz,one_mul]
  refine ⟨t,ht,?_⟩
  have he : r^2=5 := five_root _
  linear_combination (2-4*t-r)*ht - he

end
end SunH

namespace SunH

lemma reduction_zero (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (h5 : 5 < p)
    (hl : (-5:ZMod p)^m = -1) (t : Five (p^2))
    (ht : 4*t=2+QuadraticAlgebra.omega) :
    ((series (b p m) p).eval₂ (algebraMap (ZMod (p^2)) (Five (p^2))) t)^2=0 := by
  let ι := algebraMap (ZMod (p^2)) (Five (p^2))
  let j := (down p).comp ι
  have hz : (p:Five p)=0 := by
    simpa only [map_natCast,map_zero] using congrArg (algebraMap (ZMod p) (Five p))
      (ZMod.natCast_self p)
  have hl' : (-5:Five p)^m= -1 := by
    simpa only [map_pow,map_neg,map_ofNat,map_one] using congrArg (algebraMap (ZMod p) (Five p)) hl
  have h4 := SunPlus.unit_p hp (by rw [hz,zero_pow (by decide)] : (p:Five p)^2=0)
    (show 0 < 4 by decide) (by omega)
  push_cast at h4
  let r := down p (QuadraticAlgebra.omega:Five (p^2))
  have hr : r^2=5 := by rw [← map_pow,five_root,map_ofNat]
  have ht' : 4*down p t=2+r := by
    simpa only [map_add,map_ofNat,map_mul] using congrArg (down p) ht
  apply down_zero p hp
  have he : down p ((series (b p m) p).eval₂ ι t) =
       (series (b p m) p).eval₂ j (down p t) := by
    simp only [series,eval₂_finsetSum,map_sum,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,map_mul,map_pow,
      j,RingHom.comp_apply]
  apply (h4.pow m).mul_left_cancel
  rw [mul_zero,he,hasse p m hp hm j hz,zero_inert p m hp hm h5 hz hl' _ r hr ht']

lemma result (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (h5 : 5 < p)
    (hl : (-5:ZMod p)^m = -1) :
    ∑ k ∈ range p, (OeisA179524.a k:ZMod (p^2)) = 0 := by
  obtain ⟨t,ht,hD⟩ := choose_t p hp h5
  let ι := algebraMap (ZMod (p^2)) (Five (p^2))
  apply QuadraticAlgebra.algebraMap_injective (a:=(5:ZMod (p^2))) (b:=0)
  rw [map_zero,map_sum]
  simp only [map_intCast]
  rw [value p m hp hm ι t hD,reduction_zero p m hp hm h5 hl t ht,mul_zero]

end SunH

namespace OpenProblemsAttempt
theorem solution (p : ℕ) (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) :
    ∑ k ∈ Finset.range p, OeisA179524.a k ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  have h5 : 5 < p := by
    unfold Int.ModEq at h_mod
    omega
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have hm : p=2*(p/2)+1 := by omega
  rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff,Int.cast_sum,Int.cast_zero]
  exact SunH.result p (p/2) hp hm h5 (SunH.minus_five p (p/2) hp hm h_mod)
end OpenProblemsAttempt

