import FormalConjectures.OEIS.«208425»
/-! 
A208425 conjecture 2 (Zhi-Wei Sun). Sum over the upper index first and
reduce the resulting binomial coefficients modulo p². In characteristic p,
the remaining central binomial sum is evaluated at a sixth root of unity.
A reciprocal convolution controls the undetermined coefficient in degree p
after differentiating a polynomial and its two fractional linear transforms.
-/

open Finset OeisA208425
namespace A208425Proof

def term (p k : ℕ) := (p+k).choose (3*k+1) * (3*k).choose k * (2*k).choose k

lemma split_entry (n k : ℕ) :
    n.choose k * (n-k).choose k * (n+k).choose k =
      (n+k).choose (3*k) * (3*k).choose k * (2*k).choose k := by
  rw [Nat.choose_mul (show k ≤ 3*k by omega), Nat.add_sub_cancel,
    show 3*k-k = 2*k by omega, mul_assoc ((n+k).choose k), Nat.choose_mul (show k ≤ 2*k by omega),
    show 2*k-k = k by omega, mul_comm]

lemma hockey (p k : ℕ) :
    (∑ n ∈ range p, (n + k).choose (3*k)) = (p+k).choose (3*k+1) := by
  induction p with
  | zero => simp [Nat.choose_eq_zero_of_lt (show k < 3*k+1 by omega)]
  | succ p ih =>
    rw [sum_range_succ, ih, show p+1+k=p+k+1 by omega, Nat.choose_succ_succ', add_comm]

lemma sum_eq (p : ℕ) (hp : 0 < p) :
    (∑ n ∈ range p, a n) = ∑ k ∈ range ((p-1)/2+1), term p k := by
  have he (n : ℕ) (hn : n ∈ range p) : a n =
      ∑ k ∈ range p, ((n+k).choose (3*k) * (3*k).choose k * (2*k).choose k) := by
    unfold a
    simp_rw [split_entry]
    refine sum_subset (range_mono (mem_range.mp hn)) ?_
    intro k hk h
    simp only [mem_range] at h
    rw [Nat.choose_eq_zero_of_lt (show n+k < 3*k by omega), zero_mul, zero_mul]
  rw [sum_congr rfl he, sum_comm]
  simp_rw [← sum_mul, hockey]
  unfold term
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro k hk h
  simp only [mem_range] at h
  rw [Nat.choose_eq_zero_of_lt (show p+k < 3*k+1 by omega), zero_mul, zero_mul]

lemma term_mul (p k : ℕ) (hp : 0 < p) :
    (3*k+1) * term p k = p * ((p+k).choose k * (p-1).choose (2*k) * (2*k).choose k) := by
  have h1 := Nat.add_one_mul_choose_eq (p-1+k) (3*k)
  rw [show p-1+k+1 = p+k by omega] at h1
  have h2 := Nat.choose_mul (n:=p-1+k) (show k ≤ 3*k by omega)
  rw [Nat.add_sub_cancel, show 3*k-k=2*k by omega] at h2
  have h3 := Nat.choose_mul_succ_eq (p-1+k) k
  rw [show p-1+k+1 = p+k by omega, Nat.add_sub_cancel] at h3
  unfold term
  calc
    _ = ((p+k).choose (3*k+1) * (3*k+1)) * (3*k).choose k * (2*k).choose k := by ring
    _ = ((p-1+k+1) * (p-1+k).choose (3*k)) * (3*k).choose k * (2*k).choose k := by
      rw [← h1, show p-1+k+1 = p+k by omega]
    _ = ((p-1+k).choose k * (p+k)) * (p-1).choose (2*k) * (2*k).choose k := by
      rw [mul_assoc (p-1+k+1), h2, show p-1+k+1=p+k by omega]
      ring
    _ = _ := by rw [h3]; ring

lemma plus_mod {p k : ℕ} [Fact p.Prime] (hk : k < p) :
    ((p+k).choose k : ZMod p) = 1 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p+k) (k:=k)
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt hk, Nat.div_eq_of_lt hk, Nat.choose_zero_right,
    Nat.choose_self, one_mul] at h
  simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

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

lemma paired_mod {p k : ℕ} (hp : p.Prime) (hk : k < p) :
    ((p-1).choose k : ZMod (p^2)) * ((p+k).choose k : ZMod (p^2)) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he := congrArg (Nat.cast : ℕ → ZMod (p^2)) (Nat.choose_succ_right_eq (p-1) k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show k ≤ p - 1 by omega),
      Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one] at he
    have hf := congrArg (Nat.cast : ℕ → ZMod (p^2)) (Nat.add_one_mul_choose_eq (p+k) k)
    rw [show p+k+1 = p+(k+1) by omega, Nat.cast_mul, Nat.cast_mul] at hf
    have hu : IsUnit ((↑(k+1:ℕ)) : ZMod (p^2)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) hk)).symm.pow_right 2)
    have hz : (p:ZMod (p^2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    apply (hu.pow 2).mul_left_cancel
    calc
      _ = (((p-1).choose (k+1) : ZMod (p^2)) * ↑(k+1:ℕ)) *
          (((p+(k+1)).choose (k+1) : ZMod (p^2)) * ↑(k+1:ℕ)) := by ring
      _ = (((p-1).choose k : ZMod (p^2)) * ((p+k).choose k : ZMod (p^2))) *
          ((p : ZMod (p^2))^2 - (↑(k+1:ℕ) : ZMod (p^2))^2) := by
        rw [he, ← hf, Nat.cast_add p]
        push_cast
        ring
      _ = _ := by rw [hz, ih (by omega), pow_succ]; ring


def summand (p k : ℕ) [Fact p.Prime] : ZMod p := ((2*k).choose k : ZMod p) / ↑(3*k+1:ℕ)

def F (p : ℕ) [Fact p.Prime] : ZMod p := ∑ k ∈ range ((p-1)/2+1), summand p k

lemma term_mod {p k : ℕ} [Fact p.Prime] (hp : p.Prime) (h3 : 3 < p) (hk : 2*k < p) :
    term p k ≡ (if 3*k+1=p then (2*k).choose k else 0) + p * (summand p k).val [MOD p^2] := by
  by_cases he : 3*k+1 = p
  · have heven : Even k := by
      have hodd := hp.odd_of_ne_two (by omega)
      obtain ⟨j, hj⟩ := hodd
      exact ⟨k/2, by omega⟩
    have hv : summand p k = 0 := by simp [summand, he]
    rw [if_pos he, hv, ZMod.val_zero, mul_zero, add_zero]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold term
    rw [he, show 3*k = p-1 by omega, Nat.choose_symm_add]
    push_cast
    rw [mul_comm (↑((p+k).choose k) : ZMod (p^2)), paired_mod hp (by omega),
       heven.neg_one_pow, one_mul]
  · have hnd : ¬ p ∣ 3*k+1 := by
      rintro ⟨q, hq⟩
      rcases Nat.lt_or_ge q 2 with hq'|hq'
      · interval_cases q <;> simp_all
      · have hh := Nat.mul_le_mul_left p hq'
        omega
    rw [if_neg he, zero_add]
    apply Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hnd).pow_left 2)
    rw [term_mul p k hp.pos, mul_left_comm (3*k+1) p, pow_two]
    apply Nat.ModEq.mul_left'
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, Nat.cast_mul, plus_mod (by omega), minus_mod hk, (even_two_mul k).neg_one_pow,
      one_mul, one_mul, Nat.cast_mul, ZMod.natCast_zmod_val]
    unfold summand
    exact (mul_div_cancel₀ _ (show (↑(3*k+1:ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd)).symm

lemma reduce_sum {p : ℕ} [Fact p.Prime] (hp : p.Prime) (h3 : 3 < p) :
    (∑ n ∈ range p, a n) ≡
      (if p % 3 = 1 then (2*((p-1)/3)).choose ((p-1)/3) else 0) + p * (F p).val [MOD p^2] := by
  rw [sum_eq p hp.pos]
  have he : (∑ k ∈ range ((p-1)/2+1), if 3*k+1=p then (2*k).choose k else 0) =
      (if p % 3 = 1 then (2*((p-1)/3)).choose ((p-1)/3) else 0) := by
    rw [sum_eq_single ((p-1)/3)]
    · simp only [show (3*((p-1)/3)+1=p) ↔ (p%3=1) by omega]
    · intro k hk hne
      rw [if_neg (by omega)]
    · intro h
      simp only [mem_range] at h
      omega
  refine (Nat.ModEq.sum (s:=range ((p-1)/2+1))
    (fun k hk => term_mod (k:=k) hp h3 (by have := mem_range.mp hk; omega))).trans ?_
  rw [sum_add_distrib, he, ← mul_sum]
  apply Nat.ModEq.add Nat.ModEq.rfl
  rw [pow_two]
  apply Nat.ModEq.mul_left'
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [F]

lemma part_two {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hmod : p%3=1)
    (hF : F p = 0) :
    (∑ k ∈ range p, a k) % (p ^ 2) =
      ((2 * (p - 1) / 3).choose ((p - 1) / 3)) % (p ^ 2) := by
  have := hp.two_le
  have hs := reduce_sum hp (by omega)
  rw [if_pos hmod, hF, ZMod.val_zero, mul_zero, add_zero] at hs
  rw [show 2*(p-1)/3 = 2*((p-1)/3) by omega]
  exact hs


end A208425Proof
open Finset
namespace A208425Proof

variable {p : ℕ} [Fact p.Prime]

def cb (p n : ℕ) : ZMod p := ↑(Nat.centralBinom n)

lemma cb_succ (n : ℕ) : ((n:ZMod p)+1)*cb p (n+1)=(4*(n:ZMod p)+2)*cb p n := by
  have h := congrArg (Nat.cast : ℕ → ZMod p) (Nat.succ_mul_centralBinom_succ n)
  push_cast at h
  unfold cb
  rw [h]
  ring

lemma ncast_ne {n : ℕ} (h₁ : 0 < n) (h₂ : n < p) : (n:ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt h₁ h₂

def Csum (p n : ℕ) : ZMod p := ∑ r ∈ range (n+1), cb p r * cb p (n-r)

def D (p n : ℕ) [Fact p.Prime] : ZMod p :=
  ∑ r ∈ range (n+1), cb p r * cb p (n-r) / (r : ZMod p)

lemma conv_symm (n : ℕ) :
    (∑ r ∈ range (n+1), (n-r:ℕ) * (cb p r * cb p (n-r))) * 2 =
      (n:ZMod p) * Csum p n := by
  let f (r:ℕ) := ((n-r:ℕ):ZMod p) * (cb p r * cb p (n-r))
  change (∑ r ∈ range (n+1), f r)*2=_
  rw [mul_two]
  conv_lhs => rhs; rw [← Finset.sum_range_reflect]
  unfold Csum
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro r hr
  have h : r ≤ n := by simpa using mem_range.mp hr
  unfold f
  rw [show n+1-1-r = n-r by omega, Nat.sub_sub_self h, Nat.cast_sub h]
  ring

lemma conv_rec {n : ℕ} (hn : n+1<p) :
    Csum p (n+1) = 4 * Csum p n := by
  have hw (r : ℕ) (hr : r ∈ range (n+1)) :
      ((n+1-r:ℕ):ZMod p) * (cb p r * cb p (n+1-r)) =
      (4*((n-r:ℕ):ZMod p)+2) * (cb p r * cb p (n-r)) := by
    rw [show n+1-r=n-r+1 by have := mem_range.mp hr; omega, Nat.cast_add, Nat.cast_one,
      mul_left_comm, cb_succ]
    ring
  have hS := conv_symm (p:=p) (n+1)
  rw [sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, sum_congr rfl hw] at hS
  have hS2 := conv_symm (p:=p) n
  simp_rw [add_mul, mul_assoc, sum_add_distrib, ← mul_sum] at hS
  have hne := ncast_ne (p:=p) (n:=n+1) (by omega) hn
  apply mul_left_cancel₀ hne
  rw [← hS, Nat.cast_add, Nat.cast_one]
  unfold Csum at *
  linear_combination 4*hS2

lemma D_rec {n : ℕ} (hn : n+1<p) :
    ((n:ZMod p)+1)*D p (n+1) =
    (4*(n:ZMod p)+2)*D p n + 2*cb p n/((n:ZMod p)+1) := by
  have hne := ncast_ne (p:=p) (n:=n+1) (by omega) hn
  rw [Nat.cast_add, Nat.cast_one] at hne
  have hw (r : ℕ) (hr : r ∈ range (n+1)) :
      ((n:ZMod p)+1)*(cb p r * cb p (n+1-r) / (r:ZMod p)) =
        (4*(n:ZMod p)+2)*(cb p r * cb p (n-r)/(r:ZMod p))
        + cb p r * cb p (n+1-r) - 4 * (cb p r * cb p (n-r))
        + if r=0 then 4*cb p n - cb p (n+1) else 0 := by
    by_cases h : r=0
    · simp [h, cb, Nat.centralBinom_zero]
    have hr' := mem_range.mp hr
    have hr0 := ncast_ne (p:=p) (n:=r) (by omega) (by omega)
    have hs := cb_succ (p:=p) (n-r)
    rw [Nat.cast_sub (show r ≤ n by omega), show n-r+1=n+1-r by omega] at hs
    rw [if_neg h]
    field_simp
    linear_combination cb p r * hs
  have hS := conv_rec (p:=p) hn
  unfold Csum at hS
  rw [sum_range_succ, Nat.sub_self, show cb p 0 = 1 by simp [cb], mul_one] at hS
  unfold D
  rw [sum_range_succ, Nat.sub_self, show cb p 0 = 1 by simp [cb], mul_one, Nat.cast_add,
    Nat.cast_one, mul_add, mul_div_cancel₀ _ hne, mul_sum, sum_congr rfl hw]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_ite_eq', if_pos (mem_range.mpr (by omega))]
  have he := cb_succ (p:=p) n
  have hm : 4*cb p n - cb p (n+1) = 2*cb p n / ((n:ZMod p)+1) := by
    apply (eq_div_iff hne).mpr
    linear_combination -he
  rw [hm]
  linear_combination hS


def H (p n : ℕ) [Fact p.Prime] : ZMod p := ∑ r ∈ range n, ((r:ZMod p)+1)⁻¹

lemma H_succ (n : ℕ) : H p (n+1) = H p n + ((n:ZMod p)+1)⁻¹ := by
  simp [H, sum_range_succ]

lemma low_D {n : ℕ} (hhi : 2*n < p) :
    D p n = 2 * cb p n * (H p (2*n) - H p n) := by
  induction n with
  | zero => simp [D,H]
  | succ n ih =>
    have h1 := ncast_ne (p:=p) (n:=n+1) (by omega) (by omega)
    have h2 := ncast_ne (p:=p) (n:=2*n+1) (by omega) (by omega)
    have h3 := ncast_ne (p:=p) (n:=2*n+1+1) (by omega) (by omega)
    push_cast at h1 h2 h3
    apply mul_left_cancel₀ h1
    rw [D_rec (by omega), ih (by omega), show 2*(n+1)=2*n+1+1 by omega, H_succ, H_succ (2*n),
      H_succ n, ← mul_assoc ((n:ZMod p)+1), mul_left_comm ((n:ZMod p)+1) 2, cb_succ]
    push_cast
    have hcancel : 2 * ((2*(n:ZMod p)+1+1)⁻¹) = ((n:ZMod p)+1)⁻¹ := by
      apply mul_left_cancel₀ h1
      rw [← mul_assoc, show ((n:ZMod p)+1)*2=2*n+1+1 by ring,
        mul_inv_cancel₀ h3, mul_inv_cancel₀ h1]
    rw [div_eq_mul_inv]
    linear_combination -4*cb p n*(mul_inv_cancel₀ h2) - 4*cb p n*(mul_inv_cancel₀ h3)
      + 8*cb p n*(mul_inv_cancel₀ h1) + 2*cb p n*hcancel

lemma middle_H {d : ℕ} (hd : p=3*d+1) : H p (2*d) - H p d = 0 := by
  let f (r : ℕ) := ((r:ZMod p)+1)⁻¹
  have he : H p (2*d) - H p d = ∑ r ∈ range d, f (d+r) := by
    unfold H
    rw [two_mul, sum_range_add, add_sub_cancel_left]
  have hz : (3:ZMod p)*d+1=0 := by
    have hh := congrArg (Nat.cast : ℕ → ZMod p) hd.symm
    push_cast at hh
    rw [ZMod.natCast_self] at hh
    exact hh
  have hne : (2:ZMod p) ≠ 0 := by
    have hp : p.Prime := Fact.out
    have := hp.two_le
    simpa using ncast_ne (p:=p) (n:=2) (by omega) (by omega)
  rw [he]
  apply mul_left_cancel₀ hne
  rw [mul_zero, two_mul]
  conv_lhs => rhs; rw [← Finset.sum_range_reflect]
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro r hr
  have h := mem_range.mp hr
  have hs : ((↑(d+(d-1-r):ℕ)):ZMod p)+1 = -((↑(d+r:ℕ):ZMod p)+1) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    linear_combination hz
  unfold f
  rw [hs, inv_neg, add_neg_cancel]

lemma D1 {d : ℕ} (hd : p=3*d+1) : D p d = 0 := by
  rw [low_D (by omega), middle_H hd, mul_zero]


end A208425Proof
open Polynomial
namespace A208425Proof
variable {p : ℕ} [Fact p.Prime]

lemma deg3_deriv_zero (P : (ZMod p)[X]) (hD : P.derivative=0) (hdeg : P.natDegree < 3*p)
    (h0 : P.eval 0=0) (h1 : P.eval 1=0) :
    P = C (P.coeff p) * (X^p-X^(2*p)) := by
  have hp : p.Prime := Fact.out
  have hpp := hp.pos
  have he : P = C (P.coeff p)*X^p + C (P.coeff (2*p))*X^(2*p) := by
    ext n
    rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
    by_cases h : n=p
    · subst n; simp [show p≠2*p by omega]
    by_cases h' : n=2*p
    · subst n; simp [show 2*p≠p by omega]
    simp only [if_neg h, if_neg h', mul_zero, add_zero]
    by_cases hz : n=0
    · rw [hz, coeff_zero_eq_eval_zero, h0]
    by_cases hd : P.natDegree < n
    · exact coeff_eq_zero_of_natDegree_lt hd
    have hn : (n:ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      rintro ⟨j,hj⟩
      have hj' : j < 3 := by
        by_contra! hh
        have := Nat.mul_le_mul_left p hh
        omega
      interval_cases j <;> simp_all [mul_two]; omega
    have hcoe := coeff_derivative P (n-1)
    rw [hD, coeff_zero, Nat.sub_add_cancel (show 1 ≤ n by omega), ← Nat.cast_add_one,
      Nat.sub_add_cancel (show 1 ≤ n by omega)] at hcoe
    exact (mul_eq_zero.mp hcoe.symm).resolve_right hn
  have he' := congrArg (Polynomial.eval (1:ZMod p)) he
  simp only [h1, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at he'
  have hcoeff := eq_neg_of_add_eq_zero_right he'.symm
  conv_lhs => rw [he, hcoeff]
  rw [map_neg]
  ring

lemma central_short {t k : ℕ} (ht : p=2*t+1) (hk : k ≤ t) :
    cb p k = (-4)^k * (t.choose k : ZMod p) := by
  have hz : (2:ZMod p)*t+1=0 := by
    have hh := congrArg (Nat.cast : ℕ → ZMod p) ht.symm
    push_cast at hh
    rw [ZMod.natCast_self] at hh
    exact hh
  induction k with
  | zero => simp [cb]
  | succ k ih =>
    have hn := ncast_ne (p:=p) (n:=k+1) (by omega) (by omega)
    rw [Nat.cast_add_one] at hn
    have he := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq t k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show k ≤ t by omega), Nat.cast_add_one] at he
    apply mul_left_cancel₀ hn
    rw [cb_succ, ih (by omega), pow_succ, mul_left_comm ((k:ZMod p)+1), mul_comm ((k:ZMod p)+1), he]
    linear_combination 2*(-4)^k * (t.choose k : ZMod p) * hz
end A208425Proof


namespace A208425Proof
open Finset Polynomial
variable {p d t : ℕ} [Fact p.Prime]

noncomputable def W (p : ℕ) : (ZMod p)[X] := X * (1-X)
noncomputable def G (p d k : ℕ) : (ZMod p)[X] := W p ^ (2*d+1+k)
noncomputable def T (p d t k : ℕ) : (ZMod p)[X] :=
  (-X)^(2*d+1+k) * (1-X)^(2*d+1+2*(t-k))
noncomputable def weight (p k : ℕ) [Fact p.Prime] : ZMod p := 3 * summand p k

noncomputable def PG (p d t : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ k ∈ range (t+1), C (weight p k) * G p d k
noncomputable def PT (p d t : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  ∑ k ∈ range (t+1), C (weight p k) * T p d t k
noncomputable def U (p d t : ℕ) [Fact p.Prime] : (ZMod p)[X] :=
  PG p d t - PT p d t - (PT p d t).comp (1-X)



lemma W_diff (x : (ZMod p)[X]) (j : ℕ) :
    x * derivative (x^j) = j * derivative x * x^j := by
  cases j with
  | zero => simp
  | succ j =>
    rw [derivative_pow, Nat.add_sub_cancel, C_eq_natCast, pow_succ]
    ring

lemma d_G (p d k : ℕ) [Fact p.Prime] :
    W p * derivative (G p d k) = (1-2*X)*((2*d+1+k:ℕ):(ZMod p)[X])*G p d k := by
  have hw : derivative (W p) = 1-2*X := by
    simp only [W, derivative_mul, derivative_X, derivative_sub, derivative_one]
    ring
  unfold G
  rw [W_diff, hw]
  ring

lemma d_T (hd : p=3*d+1) (ht : p=2*t+1) (k : ℕ) (hk : k ≤ t) :
    W p * derivative (T p d t k) = (1+X)*((2*d+1+k:ℕ):(ZMod p)[X])*T p d t k := by
  let j := 2*d+1+k
  let r := 2*d+1+2*(t-k)
  have hr : (2:(ZMod p)[X]) * j + r = 0 := by
    have h1 : 2*j+r=3*p := by unfold j r; omega
    have h2 := congrArg (Nat.cast : ℕ → (ZMod p)[X]) h1
    push_cast at h2
    rw [CharP.cast_eq_zero (ZMod p)[X] p, mul_zero] at h2
    exact h2
  have hj := W_diff (-(X : (ZMod p)[X])) j
  have hb := W_diff (1-(X : (ZMod p)[X])) r
  rw [derivative_neg, derivative_X] at hj
  rw [derivative_sub, derivative_X, derivative_one] at hb
  change W p * derivative ((-X)^j * (1-X)^r) = (1+X)*(j:(ZMod p)[X])*((-X)^j * (1-X)^r)
  rw [derivative_mul]
  unfold W
  linear_combination -((1-X)^(r+1))*hj + (X*(-X)^j)*hb - (X*(-X)^j*(1-X)^r)*hr

lemma weight_mul (hd : p=3*d+1) (ht : p=2*t+1) {k : ℕ} (hk : k ≤ t) :
    weight p k * ((2*d+1+k:ℕ) : ZMod p) = cb p k - (if k=d then cb p d else 0) := by
  have hh : 3 * ((2*d+1+k:ℕ):ZMod p) = ((3*k+1:ℕ) : ZMod p) := by
    have h : (3:ZMod p)*d+1=0 := by
      have h := congrArg (Nat.cast : ℕ → ZMod p) hd.symm
      push_cast at h
      rw [ZMod.natCast_self] at h
      exact h
    push_cast
    linear_combination 2*h
  unfold weight summand
  rw [mul_right_comm, hh]
  by_cases he : k=d
  · subst k
    rw [if_pos rfl, sub_self, ← hd, ZMod.natCast_self, zero_mul]
  have hne : ((3*k+1:ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨q,hq⟩
    rcases Nat.lt_or_ge q 2 with h|h
    · interval_cases q <;> simp at hq
      omega
    · have := Nat.mul_le_mul_left p h
      omega
  rw [if_neg he, sub_zero, mul_div_cancel₀ _ hne]
  rfl

lemma d_sum (hd : p=3*d+1) (ht : p=2*t+1) (f : ℕ → (ZMod p)[X]) (L : (ZMod p)[X])
    (hf : ∀ k ≤ t, W p * derivative (f k) = L * ((2*d+1+k:ℕ) : (ZMod p)[X]) * f k) :
    W p * derivative (∑ k ∈ range (t+1), C (weight p k) * f k) =
      L * ((∑ k ∈ range (t+1), C (cb p k) * f k) - C (cb p d)*f d) := by
  have he : C (cb p d)*f d =
      ∑ k ∈ range (t+1), C (if k=d then cb p d else 0) * f k := by
    rw [sum_eq_single d]
    · simp
    · intro k hk hne
      simp [hne]
    · intro hn
      simp only [mem_range] at hn
      omega
  rw [he, ← sum_sub_distrib, derivative_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkt := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [derivative_C_mul, mul_left_comm (W p), hf k hkt, ← sub_mul, ← map_sub,
    ← weight_mul hd ht hkt, map_mul, C_eq_natCast]
  ring

lemma sum_G (ht : p=2*t+1) (d : ℕ) :
    (∑ k ∈ range (t+1), C (cb p k) * G p d k) =
    W p ^ (2*d+1) * (1-2*X)^(2*t) := by
  rw [pow_mul, show (1-2*X : (ZMod p)[X])^2 = -4*W p + 1 by unfold W; ring, add_pow, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [central_short ht (Nat.le_of_lt_succ (mem_range.mp hk)), map_mul, map_pow, map_neg, map_ofNat,
    C_eq_natCast, G, pow_add, mul_pow, one_pow]
  ring

lemma sum_T (ht : p=2*t+1) (d : ℕ) :
    (∑ k ∈ range (t+1), C (cb p k) * T p d t k) =
    -(W p ^ (2*d+1)) * (1+X)^(2*t) := by
  rw [pow_mul, show (1+X : (ZMod p)[X])^2 = (-4)*(-X) + (1-X)^2 by ring, add_pow, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [central_short ht (Nat.le_of_lt_succ (mem_range.mp hk)), map_mul, map_pow, map_neg, map_ofNat,
    C_eq_natCast, T, pow_add, pow_add (1-X) (2*d+1), pow_mul (1-X) 2 (t-k), mul_pow (-4 : (ZMod p)[X]),
    (show Odd (2*d+1) from ⟨d,rfl⟩).neg_pow]
  unfold W
  rw [mul_pow]
  ring

lemma d_PG (hd : p=3*d+1) (ht : p=2*t+1) :
    W p * derivative (PG p d t) =
      (1-2*X^p)*W p^(2*d+1) - C (cb p d)*(1-2*X)*W p^p := by
  have he : (1-2*(X:(ZMod p)[X]))^p=1-2*X^p := by
    have ht2 : (2:(ZMod p)[X])^p=2 := by
      rw [show (2:(ZMod p)[X])=1+1 by norm_num, add_pow_char, one_pow]
    rw [sub_pow_char, one_pow, mul_pow, ht2]
  have hpow := (show (1-2*(X:(ZMod p)[X]))^(2*t)*(1-2*X)=1-2*X^p by
    rw [← pow_succ, ← ht, he])
  unfold PG
  rw [d_sum hd ht (G p d) (1-2*X) (fun k _ => d_G p d k), sum_G ht d,
    G, show 2*d+1+d=p by omega, ← hpow]
  ring

lemma d_PT (hd : p=3*d+1) (ht : p=2*t+1) :
    W p * derivative (PT p d t) =
      -(1+X^p)*W p^(2*d+1) + C (cb p d)*(1+X)*W p^p := by
  have ho : Odd p := ⟨t, ht⟩
  have hpow : (1+(X:(ZMod p)[X]))^(2*t)*(1+X)=1+X^p := by
    rw [← pow_succ, ← ht, add_pow_char, one_pow]
  have he : T p d t d = -(W p ^ p) := by
    rw [T, show 2*d+1+d=p by omega, show 2*d+1+2*(t-d)=p by omega,
      ho.neg_pow, W, mul_pow, neg_mul]
  unfold PT
  rw [d_sum hd ht (T p d t) (1+X) (d_T hd ht), sum_T ht d, he, ← hpow]
  ring

lemma d_U (hd : p=3*d+1) (ht : p=2*t+1) : derivative (U p d t) = 0 := by
  have hw : W p ≠ 0 := by
    have hx : (1-X : (ZMod p)[X]) ≠ 0 := by
      intro h
      have he := congrArg (eval (0:ZMod p)) h
      simp at he
    exact mul_ne_zero X_ne_zero hx
  have hcomp : (W p).comp (1-X) = W p := by
    simp only [W, mul_comp, X_comp, sub_comp, one_comp]
    ring
  have hc := congrArg (fun f : (ZMod p)[X] => f.comp (1-X)) (d_PT hd ht)
  rw [mul_comp, hcomp, add_comp, mul_comp, neg_comp, add_comp, one_comp, pow_comp,
    X_comp, pow_comp, hcomp, mul_comp, mul_comp, C_comp, add_comp, one_comp,
    X_comp, pow_comp, hcomp, sub_pow_char, one_pow] at hc
  apply mul_left_cancel₀ hw
  unfold U
  rw [derivative_sub, derivative_sub, derivative_comp_one_sub_X, mul_sub, mul_sub,
    d_PG hd ht, d_PT hd ht, mul_neg, hc, mul_zero]
  ring


/-- The sign of the k-th coefficient in a translated power. -/
lemma coeff_bin (p n k : ℕ) :
    ((1-X : (ZMod p)[X])^n).coeff k = (-1)^k * (n.choose k : ZMod p) := by
  rw [show (1-X : (ZMod p)[X]) = -X+1 by ring, add_pow, finsetSum_coeff]
  have H (i : ℕ) : (-(X : (ZMod p)[X]))^i * 1^(n-i) * (n.choose i : (ZMod p)[X]) =
      C ((-1)^i * (n.choose i : ZMod p)) * X^i := by
    rw [one_pow, mul_one, map_mul, map_pow, map_neg, map_one, C_eq_natCast,
      show (-X : (ZMod p)[X])^i = (-1)^i * X^i by rw [← mul_pow, neg_one_mul]]
    ring
  simp_rw [H, coeff_C_mul_X_pow]
  rw [sum_eq_single k]
  · simp
  · intro i hi hne
    simp [Ne.symm hne]
  · intro hn
    rw [Nat.choose_eq_zero_of_lt (by simp only [mem_range] at hn; omega)]
    simp

lemma flipped_choose {a i : ℕ} (ha : 0<a) (hh : 2*a<p) (hi : i ≤ a) :
    ((p-a).choose i : ZMod p) = (-1)^i * ((a-1+i).choose i : ZMod p) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hl := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq (p-a) i)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      ZMod.natCast_self, ih (by omega)] at hl
    have hr := congrArg (Nat.cast : ℕ → ZMod p) (Nat.add_one_mul_choose_eq (a-1+i) i)
    rw [Nat.cast_mul, Nat.cast_mul, show a-1+i+1 = a-1+(i+1) by omega] at hr
    apply mul_right_cancel₀ (ncast_ne (p:=p) (n:=i+1) (by omega) (by omega))
    rw [hl, mul_assoc ((-1:ZMod p)^(i+1)), ← hr, show a-1+(i+1) = a+i by omega, Nat.cast_add, pow_succ]
    ring

lemma cb_reflect {a : ℕ} (ha : 0<a) (hh : 2*a<p) :
    2*((-1)^a * ((p-a).choose a : ZMod p)) = cb p a := by
  have he : (2*a).choose a = 2 * (a-1+a).choose a := by
    have h1 := Nat.choose_symm (show a ≤ a-1+a by omega)
    rw [show a-1+a-a=a-1 by omega] at h1
    have h2 := Nat.choose_succ_succ' (a-1+a) (a-1)
    rw [show a-1+a+1=2*a by omega, Nat.sub_add_cancel ha, h1] at h2
    rw [h2, two_mul]
  rw [flipped_choose ha hh le_rfl, ← mul_assoc ((-1:ZMod p)^a), ← pow_add,
    (show Even (a+a) from ⟨a,rfl⟩).neg_one_pow, one_mul, cb, Nat.centralBinom_eq_two_mul_choose,
    he, Nat.cast_mul, Nat.cast_two]

lemma lucas_one {a i : ℕ} (ha : a < p) (hi : i < p) :
    ((p+a).choose i : ZMod p) = (a.choose i : ZMod p) := by
  have he := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p+a) (k:=i)
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hi,
    Nat.div_eq_of_lt hi, Nat.choose_zero_right, mul_one] at he
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr he

lemma low_coeff (hd : p=3*d+1) (ht : p=2*t+1) {k : ℕ} (hk : k<d) :
    2 * ((G p d k).coeff p - (T p d t k).coeff p -
      ((T p d t k).comp (1-X)).coeff p) = 3 * cb p (d-k) := by
  let a := d-k
  have ha : 0<a := by unfold a; omega
  have hh : 2*a<p := by unfold a; omega
  have hj : 2*d+1+k=p-a := by unfold a; omega
  have hr : 2*d+1+2*(t-k)=p+2*a := by unfold a; omega
  have hG : 2*(G p d k).coeff p = cb p a := by
    rw [G, W, hj, mul_pow, coeff_X_pow_mul', if_pos (by omega), coeff_bin,
      Nat.sub_sub_self (by omega)]
    exact cb_reflect ha hh
  have hn : (-X : (ZMod p)[X])^(p-a) = C ((-1)^(p-a)) * X^(p-a) := by
    rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
  have hT : (T p d t k).coeff p = -cb p a := by
    rw [T, hj, hr, hn, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega),
      Nat.sub_sub_self (by omega), coeff_bin, lucas_one hh (by omega),
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega),
      (show Odd p from ⟨t, ht⟩).neg_one_pow, neg_one_mul]
    rfl
  have hV : ((T p d t k).comp (1-X)).coeff p = 0 := by
    rw [T, hr, mul_comp, pow_comp, pow_comp, sub_comp, one_comp, X_comp, sub_sub_cancel,
      coeff_mul_X_pow', if_neg (by omega)]
  rw [hT, hV]
  change _=3*cb p a
  linear_combination hG

lemma high_coeff (hd : p=3*d+1) (ht : p=2*t+1) {k : ℕ} (hk : d<k) (hkt : k ≤ t) :
    (G p d k).coeff p - (T p d t k).coeff p -
      ((T p d t k).comp (1-X)).coeff p = 0 := by
  let a := k-d
  have ha : 0<a := by unfold a; omega
  have hh : 2*a<p := by unfold a; omega
  have hj : 2*d+1+k=p+a := by unfold a; omega
  have hr : 2*d+1+2*(t-k)=p-2*a := by unfold a; omega
  have hn : (-X : (ZMod p)[X])^(p+a) = C ((-1)^(p+a)) * X^(p+a) := by
    rw [map_pow, map_neg, map_one, ← mul_pow, neg_one_mul]
  have hG : (G p d k).coeff p=0 := by
    rw [G, W, hj, mul_pow, coeff_X_pow_mul', if_neg (by omega)]
  have hT : (T p d t k).coeff p=0 := by
    rw [T, hj, hn, mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_neg (by omega), mul_zero]
  have hV : ((T p d t k).comp (1-X)).coeff p = 0 := by
    rw [T, hj, hr, hn, mul_assoc, mul_comp, C_comp, mul_comp, pow_comp, X_comp, pow_comp,
      sub_comp, one_comp, X_comp, sub_sub_cancel, coeff_C_mul, coeff_mul_X_pow', if_pos (by omega),
      Nat.sub_sub_self (by omega), coeff_bin, lucas_one (by omega) hh,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
  rw [hG, hT, hV, sub_zero, sub_zero]

lemma coeff_entry (hd : p=3*d+1) (ht : p=2*t+1) {k : ℕ} (hk : k ≤ t) :
    2 * (weight p k * ((G p d k).coeff p - (T p d t k).coeff p -
      ((T p d t k).comp (1-X)).coeff p)) =
      -3 * (cb p (d-k) * cb p k / ((d-k : ℕ):ZMod p)) := by
  rcases lt_trichotomy k d with h|h|h
  · have hn : ((d-k : ℕ):ZMod p) ≠ 0 := ncast_ne (by omega) (by omega)
    have he := weight_mul hd ht hk
    have hh : ((2*d+1+k:ℕ):ZMod p) = -((d-k : ℕ):ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show 2*d+1+k+(d-k)=p by omega, ZMod.natCast_self]
    rw [hh, if_neg (by omega), sub_zero, mul_neg] at he
    rw [mul_left_comm, low_coeff hd ht h]
    apply mul_right_cancel₀ hn
    rw [mul_assoc (-3:ZMod p), div_mul_cancel₀ _ hn]
    linear_combination -(3*cb p (d-k))*he
  · subst k
    have he : weight p d = 0 := by simp [weight, summand, ← hd]
    simp [he]
  · rw [high_coeff hd ht h hk, Nat.sub_eq_zero_of_le h.le, Nat.cast_zero, div_zero,
      mul_zero, mul_zero, mul_zero]

lemma coeff_U (hd : p=3*d+1) (ht : p=2*t+1) (h3 : 3<p) : (U p d t).coeff p = 0 := by
  have hsum : (∑ k ∈ range (t+1), cb p (d-k) * cb p k / ((d-k : ℕ):ZMod p)) = D p d := by
    unfold D
    rw [← sum_range_reflect (fun r => cb p r * cb p (d-r) / (r:ZMod p)) (d+1)]
    symm
    trans ∑ k ∈ range (d+1), cb p (d-k) * cb p k / ((d-k : ℕ):ZMod p)
    · apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [Nat.add_sub_cancel, Nat.sub_sub_self (by omega)]
    · apply sum_subset (range_mono (by omega))
      intro i hi h
      simp only [mem_range] at h
      rw [Nat.sub_eq_zero_of_le (by omega : d ≤ i), Nat.cast_zero, div_zero]
  have ht2 : (2:ZMod p) ≠ 0 := by simpa using ncast_ne (p:=p) (n:=2) (by omega) (by omega)
  apply mul_left_cancel₀ ht2
  have he := D1 (p:=p) (d:=d) hd
  conv_rhs => rw [mul_zero, ← mul_zero (-3:ZMod p), ← he, ← hsum, mul_sum]
  simp only [U, PG, PT, Polynomial.sum_comp, mul_comp, C_comp, coeff_sub, finsetSum_coeff,
    coeff_C_mul, ← sum_sub_distrib, mul_sum, ← mul_sub]
  apply sum_congr rfl
  intro i hi
  exact coeff_entry hd ht (Nat.le_of_lt_succ (mem_range.mp hi))


lemma exists_v (hd : p=3*d+1) : ∃ v : ZMod p, v*(1-v)=1 := by
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by rw [ZMod.card_units]; omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 h3
  have hu3 : (u : ZMod p)^3=1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hu1 : (u : ZMod p) ≠ 1 := by
    intro he
    have he' : u = 1 := Units.ext he
    rw [he', orderOf_one] at hu
    omega
  refine ⟨-u, ?_⟩
  apply mul_left_cancel₀ (sub_ne_zero.mpr hu1)
  linear_combination -hu3

lemma eval_G {v : ZMod p} (hv : v*(1-v)=1) (d t : ℕ) :
    (PG p d t).eval v = 3 * ∑ k ∈ range (t+1), summand p k := by
  simp only [PG, eval_finsetSum, G, W, eval_mul, eval_pow, eval_X, eval_C, eval_sub,
    eval_one, hv, one_pow, mul_one, weight, mul_sum]

lemma eval_T {v : ZMod p} (hv : v*(1-v)=1) (ht : p=2*t+1) (d : ℕ) :
    (PT p d t).eval v = -(3 * ∑ k ∈ range (t+1), summand p k) := by
  have hn : 1-v ≠ 0 := by
    intro h
    rw [h, mul_zero] at hv
    exact zero_ne_one hv
  have hp : (1-v)^(2*t) = 1 := by
    apply mul_right_cancel₀ hn
    rw [← pow_succ, ← ht, ZMod.pow_card, one_mul]
  have hv2 : -v = (1-v)^2 := by linear_combination hv
  unfold PT
  rw [eval_finsetSum, mul_sum, ← sum_neg_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [eval_mul, eval_C, weight, T, eval_mul, eval_pow, eval_neg, eval_X, eval_pow,
    eval_sub, eval_one, eval_X, pow_add, pow_add (1-v) (2*d+1),
    (show Odd (2*d+1) from ⟨d,rfl⟩).neg_pow, hv2]
  rw [← pow_mul]
  have h1 := congrArg (fun x : ZMod p => x^(2*d+1)) hv
  simp only [mul_pow, one_pow] at h1
  calc
    _ = -(3 * summand p k) * (v^(2*d+1)*(1-v)^(2*d+1)) *
          ((1-v)^(2*(t-k))*(1-v)^(2*k)) := by ring
    _ = _ := by rw [h1, ← pow_add, show 2*(t-k)+2*k=2*t by omega, hp, mul_one, mul_one]


lemma G_deg (hd : p=3*d+1) (ht : p=2*t+1) : (PG p d t).natDegree ≤ 3*p-1 := by
  have hw : (W p).natDegree ≤ 2 := by
    unfold W
    apply natDegree_mul_le.trans
    have h := natDegree_sub_le (1 : (ZMod p)[X]) X
    rw [natDegree_one, natDegree_X] at h
    rw [natDegree_X]
    omega
  unfold PG
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  rw [G, natDegree_pow]
  have := mem_range.mp hk
  exact (Nat.mul_le_mul le_rfl hw).trans (by omega)

lemma T_deg (hd : p=3*d+1) (ht : p=2*t+1) : (PT p d t).natDegree ≤ 3*p-1 := by
  have h : (1-X : (ZMod p)[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  unfold PT
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  rw [T]
  apply natDegree_mul_le.trans
  rw [natDegree_pow, natDegree_pow, natDegree_neg, natDegree_X]
  have := mem_range.mp hk
  have := Nat.mul_le_mul_left (2*d+1+2*(t-k)) h
  omega

lemma U_deg (hd : p=3*d+1) (ht : p=2*t+1) : (U p d t).natDegree < 3*p := by
  have h := T_deg hd ht
  have h1 := G_deg hd ht
  have hh : ((PT p d t).comp (1-X)).natDegree ≤ 3*p-1 := by
    apply natDegree_comp_le.trans
    exact (Nat.mul_le_mul h ((natDegree_sub_le _ _).trans
      (show max (natDegree (1:(ZMod p)[X])) (natDegree X) ≤ 1 by simp))).trans (by simp)
  unfold U
  exact (natDegree_sub_le _ _).trans_lt (max_lt
    ((natDegree_sub_le _ _).trans_lt (max_lt (by omega) (by omega))) (by omega))

lemma G_edge (d t : ℕ) (v : ZMod p) (hv : v=0 ∨ v=1) :
    (PG p d t).eval v = 0 := by
  unfold PG
  rw [eval_finsetSum]
  refine sum_eq_zero ?_
  intro k hk
  have h0 : v*(1-v) = 0 := by rcases hv with rfl|rfl <;> simp
  simp only [eval_mul, G, W, eval_pow, eval_X, eval_sub, eval_one, h0,
    zero_pow (show 2*d+1+k≠0 by omega), mul_zero]

lemma T_edge (d t : ℕ) (v : ZMod p) (hv : v=0 ∨ v=1) :
    (PT p d t).eval v = 0 := by
  unfold PT
  rw [eval_finsetSum]
  refine sum_eq_zero ?_
  intro k hk
  simp only [eval_mul, T, eval_pow, eval_neg, eval_X, eval_sub, eval_one]
  rcases hv with rfl | rfl
  · rw [neg_zero, zero_pow (by omega), zero_mul, mul_zero]
  · rw [sub_self, zero_pow (by omega), mul_zero, mul_zero]

lemma U_zero (hd : p=3*d+1) (ht : p=2*t+1) (h : (U p d t).coeff p = 0) :
    U p d t = 0 := by
  have h0 : (U p d t).eval 0 = 0 := by
    simp only [U, eval_sub, eval_comp, eval_one, eval_X, sub_zero,
      G_edge d t (0 : ZMod p) (Or.inl rfl), T_edge d t (0 : ZMod p) (Or.inl rfl),
      T_edge d t (1 : ZMod p) (Or.inr rfl)]
  have h1 : (U p d t).eval 1 = 0 := by
    simp only [U, eval_sub, eval_comp, eval_one, eval_X, sub_self,
      G_edge d t (1 : ZMod p) (Or.inr rfl), T_edge d t (0 : ZMod p) (Or.inl rfl),
      T_edge d t (1 : ZMod p) (Or.inr rfl)]
  have he := deg3_deriv_zero _ (d_U hd ht) (U_deg hd ht) h0 h1
  rw [h, map_zero, zero_mul] at he
  exact he

lemma finish_two (hd : p=3*d+1) (ht : p=2*t+1) (h3 : 3 < p)
    (h : (U p d t).coeff p = 0) : F p = 0 := by
  obtain ⟨v,hv⟩ := exists_v hd
  have hv' : (1-v)*(1-(1-v)) = 1 := by rw [sub_sub_cancel, mul_comm, hv]
  have he := congrArg (eval v) (U_zero hd ht h)
  rw [U, eval_sub, eval_sub, eval_comp, eval_sub, eval_X, eval_one, eval_G hv,
      eval_T hv ht, eval_T hv' ht, eval_zero] at he
  have hne : (3:ZMod p) ≠ 0 := by
    simpa using ncast_ne (p:=p) (n:=3) (by omega) h3
  unfold F
  rw [show (p-1)/2=t by omega]
  apply mul_left_cancel₀ (mul_ne_zero hne hne)
  linear_combination he

end A208425Proof

namespace OpenProblemsAttempt
open A208425Proof

theorem solution (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 1) :
    (∑ k ∈ Finset.range p, a k) % (p ^ 2) =
      ((2 * (p - 1) / 3).choose ((p - 1) / 3)) % (p ^ 2) := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply part_two hp hmod
  have h0 := hp.two_le
  obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega)
  let d := (p-1)/3
  have hh : p = 3*d+1 := by unfold d; omega
  exact finish_two hh ht (by omega) (coeff_U hh ht (by omega))

end OpenProblemsAttempt


