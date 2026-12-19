import FormalConjectures.OEIS.«179537»

/-!
# A179537, fourth conjecture of Zhi-Wei Sun

The alternating squared binomial sums T(r) satisfy a two-step recurrence.
Applying this also to the odd columns determines the first moment in
each even column. At the very last column the binomial sum has only
one term. In this way the sum in the conjecture reduces modulo p² to

  ∑ (42k+16) C(k)³ + 21p ∑ 16^k C(k),   C(k) = binom(2k,k).

A second, exact telescoping identity evaluates the first sum modulo p².
The other sum modulo p is the binomial expansion of (−63)^((p−1)/2).
Quadratic reciprocity finishes the proof for p > 3.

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
namespace SunAlt
variable {R : Type*} [CommRing R]

lemma h01 (m : ℕ) :
    2 * T R (2*m+1) 1 = (2*(m:R)+1)*(2*m) := by
  induction m with
  | zero => simp [T,B]
  | succ m ih =>
    rw [T,show 2*(m+1)+1 = 2*m+1+1+1 by omega,sum_range_succ,sum_range_succ, ← T]
    have he := (show Even (2*m) from ⟨m,by omega⟩).neg_one_pow (α:=R)
    simp only [B,Nat.choose_one_right, pow_succ (-1:R) (2*m+1),pow_succ (-1:R) (2*m),he]
    push_cast
    linear_combination ih

lemma odd_col (p m k : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^2=0) (hk : k < m) :
    2*(-1:R)^k*(2*k+1)*(Nat.centralBinom k:R)*T R p (2*k+1) = -(p:R) := by
  induction k with
  | zero =>
    subst p
    simp only [mul_zero,zero_add,pow_zero,Nat.cast_zero, Nat.centralBinom_zero,Nat.cast_one,mul_one]
    push_cast at hz ⊢
    linear_combination h01 (R:=R) m + hz
  | succ k ih =>
    have recu := recur p (2*k+1) hp hz (by omega)
    have hu := unit_p hp hz (show 0 < k+1 by omega) (by omega)
    push_cast at hu recu
    apply hu.mul_left_cancel
    rw [show 2*(k+1)+1=2*k+1+2 by omega,pow_succ (-1:R) k]
    push_cast
    linear_combination -(-1:R)^k*(2*k+1)*(Nat.centralBinom k:R)*recu +
      ((k:R)+1)*ih (by omega) -
      2*(-1:R)^k*(2*k+3)*T R p (2*k+1+2)*step2 (R:=R) k

lemma moment (p r : ℕ) (hp : p.Prime) (hz : (p:R)^2=0) (hr : r+1 < p) :
    2*M R p r = ((r:R)-1)*T R p r - 2*(r+1)*T R p (r+1) := by
  have hu := unit_p hp hz (show 0 < r+1 by omega) hr
  push_cast at hu
  have h : ((r:R)+1)*(2*M R p r - (((r:R)-1)*T R p r - 2*(r+1)*T R p (r+1))) = 0 := by
    rw [← sweep p r hz (fun _ => 1)]
    simp only [T,M, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    linear_combination 2*B_step (R:=R) r n
  apply sub_eq_zero.mp
  apply hu.mul_left_cancel
  rwa [mul_zero]

lemma weighted_interior (p m k : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hz : (p:R)^2=0)
    (hk : k < m) :
    ((-16:R)^k * (Nat.centralBinom k:R)^2) * (42*M R p (2*k) + 37*T R p (2*k)) =
    (42*(k:R)+16)*(Nat.centralBinom k:R)^3 + 21*p*16^k*(Nat.centralBinom k:R) := by
  have h := moment p (2*k) hp hz (by omega)
  push_cast at h
  have e := even_col p m k hp hm hz hk.le
  have o := odd_col p m k hp hm hz hk
  rw [neg_pow] at e ⊢
  linear_combination 21 * (-1:R)^k * 16^k * (Nat.centralBinom k:R)^2*h +
    (42*(k:R)+16)*(Nat.centralBinom k:R)^2*e - 21*(16:R)^k*(Nat.centralBinom k:R)*o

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

lemma exact_sum (n : ℕ) :
    (∑ j ∈ range n,(21*(j:ℤ)+8)*(Nat.centralBinom j:ℤ)^3) =
    4*(n:ℤ)*(Nat.centralBinom n:ℤ)*squareSum n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.succ_mul_centralBinom_succ n)
    push_cast at h
    linear_combination -(Nat.centralBinom n:ℤ)*square_step n - 4*squareSum (n+1)*h

end CubeSum
namespace CubeSum

def red (p : ℕ) := ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self _ (by decide)) (ZMod p)

lemma mul_p (p : ℕ) (hp : p.Prime) (a b : ZMod (p^2)) (h : red p a = red p b) :
    (p:ZMod (p^2))*a = (p:ZMod (p^2))*b := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [← sub_eq_zero, ← map_sub, ← ZMod.natCast_zmod_val (a-b),map_natCast,
    ZMod.natCast_eq_zero_iff] at h
  rw [← sub_eq_zero, ← mul_sub, ← ZMod.natCast_zmod_val (a-b)]
  obtain ⟨x,hx⟩ := h
  rw [hx,Nat.cast_mul,← mul_assoc,← pow_two, ZMod.natCast_pow_eq_zero_of_le p (le_refl 2),zero_mul]

lemma sq_mod (p : ℕ) (hp : p.Prime) : (squareSum p:ZMod p) = 1 := by
  rw [squareSum,Int.cast_sum,sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · simp [row]
  · intro j hj he
    have := hp.pos
    have hd : p ∣ (p+j-1).choose j := hp.dvd_choose (mem_range.mp hj) (by omega) (by omega)
    rw [row,Int.cast_pow,Int.cast_natCast,(ZMod.natCast_eq_zero_iff ..).mpr hd]
    simp

lemma central_mod (p : ℕ) (hp : p.Prime) : (Nat.centralBinom p:ZMod p) = 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=2*p) (k:=p)
  rw [Nat.mul_mod_left,Nat.mod_self,Nat.mul_div_cancel _ hp.pos,Nat.div_self hp.pos,
    Nat.choose_self,one_mul,Nat.choose_one_right] at h
  rw [Nat.centralBinom_eq_two_mul_choose,(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
  norm_num

lemma prime_sum (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    (∑ k ∈ range (m+1), (42*(k:ZMod (p^2))+16)*(Nat.centralBinom k:ZMod (p^2))^3) =
      16*(p:ZMod (p^2)) := by
  have h := congrArg (Int.cast : ℤ → ZMod (p^2)) (exact_sum p)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat] at h
  have hh : (∑ k ∈ range (m+1), (21*(k:ZMod (p^2))+8)*(Nat.centralBinom k:ZMod (p^2))^3) =
      ∑ k ∈ range p, (21*(k:ZMod (p^2))+8)*(Nat.centralBinom k:ZMod (p^2))^3 := by
    refine sum_subset (range_mono (by omega)) ?_
    intro k hk hn
    simp only [mem_range] at hk hn
    have hd : p ∣ Nat.centralBinom k := hp.dvd_choose hk (by omega) (by omega)
    have hz : (Nat.centralBinom k:ZMod (p^2))^3=0 := by
      rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
      exact (pow_dvd_pow p (by decide : 2 ≤ 3)).trans (pow_dvd_pow_of_dvd hd 3)
    rw [hz,mul_zero]
  have hv := mul_p p hp ((Nat.centralBinom p:ZMod (p^2)) * squareSum p) 2
    (by rw [map_mul,map_natCast,map_intCast,central_mod p hp,sq_mod p hp,mul_one,map_ofNat])
  trans 2*∑ k ∈ range (m+1), (21*(k:ZMod (p^2))+8)*(Nat.centralBinom k:ZMod (p^2))^3
  · rw [mul_sum]
    apply sum_congr rfl
    intros
    ring
  · rw [hh,h]
    linear_combination 8*hv

end CubeSum
namespace CubeSum

lemma minus_four (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) (k : ℕ) (hk : k ≤ m) :
    (-4:ZMod p)^k * m.choose k = (Nat.centralBinom k:ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq m k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show k ≤ m by omega), Nat.cast_succ] at h
    have h0 := congrArg (Nat.cast : ℕ → ZMod p) hm
    rw [ZMod.natCast_self] at h0
    push_cast at h0
    have hb := congrArg (Nat.cast : ℕ → ZMod p) (Nat.succ_mul_centralBinom_succ k)
    push_cast at hb
    have he : ((k:ZMod p)+1) ≠ 0 := by
      rw [← Nat.cast_succ, ne_eq, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    apply mul_left_cancel₀ he
    rw [pow_succ]
    linear_combination (-4:ZMod p)^k*(-4)*h - hb +
      2*(2*(k:ZMod p)+1)*ih (by omega) + 2*(-4:ZMod p)^k*(m.choose k:ZMod p)*h0

lemma tetra (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    (16:ZMod p)^m = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h4 : (4:ZMod p) ≠ 0 := by
    have hd : ¬ p ∣ 4 := by
      rw [show 4=2*2 by decide,hp.dvd_mul]
      have := hp.two_le
      exact not_or.mpr ⟨Nat.not_dvd_of_pos_of_lt (by decide) (by omega),
        Nat.not_dvd_of_pos_of_lt (by decide) (by omega)⟩
    simpa using (ZMod.natCast_eq_zero_iff 4 p).not.mpr hd
  rw [show (16:ZMod p) = 4^2 by norm_num, ← pow_mul, show 2*m=p-1 by omega]
  exact ZMod.pow_card_sub_one_eq_one h4

lemma end_factor (p m : ℕ) (hp : p.Prime) (hm : p=2*m+1) :
    (p:ZMod (p^2)) * (Nat.centralBinom m:ZMod (p^2))^2 = (p:ZMod (p^2))*16^m := by
  apply mul_p p hp
  rw [map_pow,map_natCast,map_pow,map_ofNat, ← minus_four p m hp hm m le_rfl,
    Nat.choose_self,Nat.cast_one,mul_one, ← pow_mul, mul_comm m 2, pow_mul]
  norm_num

lemma symbol (p m : ℕ) [hp : Fact p.Prime] (hm : p=2*m+1) (h3 : 3 < p) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ k ∈ range (m+1), (16:ZMod p)^k * (Nat.centralBinom k:ZMod p)) =
       (legendreSym 7 p:ZMod p) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hneg : legendreSym p (-7) = legendreSym 7 p := by
    have hp2 : p ≠ 2 := by omega
    rw [legendreSym.at_neg hp2, ZMod.χ₄_eq_neg_one_pow (show p % 2 = 1 by omega),
      legendreSym.quadratic_reciprocity' hp2 (by decide : 7 ≠ 2),
      mul_comm (p/2), pow_mul, show (-1:ℤ)^(7/2) = -1 by decide]
    rfl
  have h₃ : (3:ZMod p) ≠ 0 := by
    simpa using (ZMod.natCast_eq_zero_iff 3 p).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h3)
  trans ((-64:ZMod p)+1)^m
  · rw [add_pow]
    apply sum_congr rfl
    intro k hk
    rw [← minus_four p m hp.out hm k (by rw [mem_range] at hk; omega),
        show (-64:ZMod p)=16*(-4) by norm_num, mul_pow,one_pow]
    ring
  · rw [show (-64:ZMod p)+1=(-7)*3^2 by norm_num, mul_pow, ← pow_mul,
       show 2*m=p-1 by omega, ZMod.pow_card_sub_one_eq_one h₃,mul_one,
       ← hneg,legendreSym.eq_pow,show p/2=m by omega]
    push_cast
    rfl

end CubeSum
namespace SunAlt
open CubeSum

lemma last_pair (p m : ℕ) (hm : p=2*m+1) :
    M (ZMod (p^2)) p (2*m) = (2*(m:ZMod (p^2)))*T (ZMod (p^2)) p (2*m) := by
  rw [M,T, mul_sum,show range p = range (2*m+1) by rw [hm], sum_range_succ, sum_range_succ]
  have zero (n : ℕ) (hn : n ∈ range (2*m)) : B (ZMod (p^2)) (2*m) n = 0 := by
    simp [B,Nat.choose_eq_zero_of_lt (mem_range.mp hn)]
  rw [sum_eq_zero (fun n hn => mul_eq_zero_of_right _ (zero n hn)),
    sum_eq_zero (fun n hn => mul_eq_zero_of_right _ (zero n hn))]
  push_cast
  rfl

lemma weighted_col (p m k : ℕ) (hp : p.Prime) (hm : p=2*m+1) (hk : k ≤ m) :
    ((-16:ZMod (p^2))^k * (Nat.centralBinom k:ZMod (p^2))^2) *
    (42*M (ZMod (p^2)) p (2*k) + 37*T (ZMod (p^2)) p (2*k)) =
    (42*(k:ZMod (p^2))+16)*(Nat.centralBinom k:ZMod (p^2))^3 +
      21*(p:ZMod (p^2))*16^k*(Nat.centralBinom k:ZMod (p^2)) := by
  have hz := ZMod.natCast_pow_eq_zero_of_le p (le_refl 2)
  rcases hk.eq_or_lt with rfl|hl
  · rw [last_pair p k hm]
    have h := even_col p k k hp hm hz le_rfl
    have he := congrArg (Nat.cast : ℕ → ZMod (p^2)) hm
    push_cast at he
    have hf := end_factor p k hp hm
    linear_combination (84*(k:ZMod (p^2))+37)*(Nat.centralBinom k:ZMod (p^2))^2*h -
      21*(Nat.centralBinom k:ZMod (p^2))^3*he + 21*(Nat.centralBinom k:ZMod (p^2))*hf
  · exact weighted_interior p m k hp hm hz hl

lemma four (p m : ℕ) [hp : Fact p.Prime] (hm : p=2*m+1) (h3 : 3 < p) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ k ∈ range p, ((42*(k:ℤ)+37)*(-1:ℤ)^k*OeisA179537.a k)) ≡
      (p:ℤ)*(21*legendreSym 7 p+16) [ZMOD (p:ℤ)^2] := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_add,Int.cast_pow,Int.cast_neg,Int.cast_natCast,
    Int.cast_one, Int.cast_ofNat]
  rw [alt_split p m hm (fun n => 42*(n:ZMod (p^2))+37)]
  have e : (∑ k ∈ range (m+1), ((-16:ZMod (p^2))^k * (Nat.centralBinom k:ZMod (p^2))^2) *
      ∑ n ∈ range p, (42*(n:ZMod (p^2))+37)*B (ZMod (p^2)) (2*k) n) =
      (∑ k ∈ range (m+1), (42*(k:ZMod (p^2))+16)*(Nat.centralBinom k:ZMod (p^2))^3) +
      (21*(p:ZMod (p^2)))*∑ k ∈ range (m+1), (16:ZMod (p^2))^k *
        (Nat.centralBinom k:ZMod (p^2)) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    rw [← mul_assoc (21*_)]
    refine Eq.trans ?_ (weighted_col p m k hp.out hm (by rw [mem_range] at hk; omega))
    simp only [M,T, mul_sum,← sum_add_distrib, add_mul, mul_assoc]
  rw [e, prime_sum p m hp.out hm]
  have he := mul_p p hp.out
    (∑ k ∈ range (m+1), (16:ZMod (p^2))^k*(Nat.centralBinom k:ZMod (p^2)))
    (legendreSym 7 p:ZMod (p^2))
    (by simp only [map_sum,map_mul,map_pow,map_ofNat,map_natCast,map_intCast]; exact symbol p m hm h3)
  linear_combination 21*he

end SunAlt

namespace OpenProblemsAttempt
open OeisA179537

theorem solution (p : ℕ) [hp : Fact p.Prime] (_hp7 : p ≠ 7) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ k ∈ range p, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k * a k)) ≡
      (p : ℤ) * (21 * legendreSym 7 p + 16) [ZMOD (p : ℤ) ^ 2] := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases h2 : p=2
  · subst p
    have he : legendreSym 7 (2:ℤ) = 1 := (legendreSym.eq_one_iff _ (by decide)).mpr
      ⟨3,by decide⟩
    rw [show ((2:ℕ):ℤ)=2 by rfl,he]
    decide
  by_cases h3 : p=3
  · subst p
    have he : legendreSym 7 (3:ℤ) = -1 := (legendreSym.eq_neg_one_iff _).mpr (by
      rintro ⟨x,h⟩
      fin_cases x <;> revert h <;> decide)
    rw [show ((3:ℕ):ℤ)=3 by rfl,he]
    decide
  obtain ⟨m,hm⟩ := hp.out.odd_of_ne_two h2
  have := hp.out.two_le
  exact SunAlt.four p m hm (by omega)

end OpenProblemsAttempt
