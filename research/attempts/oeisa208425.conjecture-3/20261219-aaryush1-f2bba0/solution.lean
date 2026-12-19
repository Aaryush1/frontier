import FormalConjectures.OEIS.«208425»
/-!
A208425 conjecture 3 (Zhi-Wei Sun). Sum over the upper index first,
reduce the resulting binomial factors modulo p², and integrate a
central binomial polynomial over an algebraic closure of the prime field.
The evaluation at a sixth root uses the complementary halves of
the binomial expansion of a translated odd power.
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

lemma rat_transfer {p S B : ℕ} (hp : p.Prime)
    (hB : ¬ p ∣ B) (h : S * B ≡ 2*p [MOD p^2]) :
    ((S : ℚ) - (2*p : ℚ)/B).num % (p^2 : ℤ) = 0 := by
  have hBpos : B ≠ 0 := by intro hz; exact hB (hz ▸ dvd_zero p)
  let q : ℚ := (S : ℚ) - (2*p : ℚ)/B
  have hx : q.num * (B:ℤ) = ((S:ℤ) * B - 2*p)*q.den := by
    have he : (q.num : ℚ) * B = ((S:ℚ) * B - 2*p)*q.den := by
      rw [← q.mul_den_eq_num]
      unfold q
      field_simp
    exact_mod_cast he
  have hu : IsUnit (B : ZMod (p^2)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hB).symm.pow_right 2)
  have hs := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at hs
  have hnum : (q.num : ZMod (p^2)) = 0 := by
    apply hu.mul_right_cancel
    have he := congrArg (Int.cast : ℤ → ZMod (p^2)) hx
    push_cast at he
    rw [he, hs, sub_self, zero_mul, zero_mul]
  apply Int.emod_eq_zero_of_dvd
  change (p:ℤ)^2 ∣ q.num
  rw [← Nat.cast_pow]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnum

lemma part_three {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hmod : p%3=2)
    (hF : 3 < p → F p * (((2*(p+1)/3).choose ((p+1)/3)) : ZMod p) = 2) :
    ((∑ k ∈ range p, (a k : ℚ)) -
      (2 * p : ℚ) / ((2 * (p + 1) / 3).choose ((p + 1) / 3) : ℚ)).num % (p ^ 2 : ℤ) = 0 := by
  by_cases h3 : 3 < p
  · let B := (2*(p+1)/3).choose ((p+1)/3)
    have hB : ¬ p ∣ B := by
      intro hd
      have he : (B:ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      have h2 : (2:ZMod p) ≠ 0 := by
        rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
      apply h2
      change 3 < p → F p * (B:ZMod p) = 2 at hF
      rw [← hF h3, he, mul_zero]
    have hs := reduce_sum hp h3
    rw [if_neg (by omega), zero_add] at hs
    rw [← Nat.cast_sum]
    apply rat_transfer hp hB
    refine (hs.mul_right B).trans ?_
    rw [mul_assoc, mul_comm 2 p, pow_two]
    apply Nat.ModEq.mul_left'
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_two]
    exact hF h3
  · have := hp.two_le
    have he : p = 2 := by omega
    subst p
    norm_num [sum_range_succ, a, Nat.choose]

end A208425Proof

open Polynomial

namespace A208425Proof

variable {K : Type*} [Field K] {p m t : ℕ} [Fact p.Prime] [CharP K p]

/-- A polynomial of degree below 2p, with derivative zero and two specified zeros. -/
lemma vanishing (p : ℕ) [Fact p.Prime] [CharP K p] {f : K[X]} (hd : derivative f = 0)
    (hb : f.natDegree < 2*p) (hz : f.eval 0 = 0) (ho : f.eval 1 = 0) : f = 0 := by
  have hp := (Fact.out : p.Prime).pos
  have h : f = C (f.coeff p) * X^p := by
    ext i
    rw [coeff_C_mul_X_pow]
    by_cases hi : i = p
    · subst i
      simp
    rw [if_neg (by omega)]
    by_cases hi0 : i = 0
    · subst i
      exact (coeff_zero_eq_eval_zero f).trans hz
    by_cases hi2 : 2*p ≤ i
    · exact coeff_eq_zero_of_natDegree_lt (hb.trans_le hi2)
    have hn : (i:K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      rintro ⟨k,rfl⟩
      rcases Nat.lt_or_ge k 2 with h|h
      · interval_cases k <;> simp_all
      · have := Nat.mul_le_mul_left p h
        omega
    have he := coeff_derivative f (i-1)
    rw [hd, coeff_zero, Nat.sub_add_cancel (by omega), ← Nat.cast_add_one, Nat.sub_add_cancel (by omega)] at he
    exact (mul_eq_zero.mp he.symm).resolve_right hn
  rw [h] at ho
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one] at ho
  rw [h, ho, map_zero, zero_mul]

/-- Lower half of the binomial expansion of (1-X)^(2m+1). -/
noncomputable def lower (K : Type*) [Field K] (m j : ℕ) : K[X] :=
  ∑ k ∈ range (j+1), (((2*m+1).choose k : ℕ) : K[X]) * (-X)^k

noncomputable def tailP (K : Type*) [Field K] (m : ℕ) : K[X] :=
  (1-X)^(m+1) * lower K m m

noncomputable def W (K : Type*) [Field K] : K[X] := X * (1-X)

noncomputable def scale (K : Type*) [Field K] (m : ℕ) : K :=
  (m+1:K) * ((2*m+1).choose m : K)

omit [Fact p.Prime] in
lemma small_char {K : Type*} [CommSemiring K] [CharP K p] (hm : p = 3*m+2) :
    3*(m:K)+2=0 := by
  have h := CharP.cast_eq_zero K p
  rw [hm] at h
  push_cast at h
  exact h

omit [Fact p.Prime] in
lemma d_lower (hm : p = 3*m+2) {j : ℕ} (hj : j ≤ m) :
    (1-X) * derivative (lower K m j) - ((m:K[X])+1)*lower K m j =
    (2*(m:K[X])+1-(j:K[X])) * ((2*m+1).choose j : K[X]) * (-X)^j := by
  have hchar : 3*(m:K[X])+2=0 := small_char hm
  induction j with
  | zero =>
    simp [lower]
    linear_combination -hchar
  | succ j ih =>
    have hi := ih (by omega)
    have hstep : lower K m (j+1) = lower K m j + ((2*m+1).choose (j+1) : K[X]) * (-X)^(j+1) := by
      unfold lower
      rw [sum_range_succ]
    have hc := congrArg (Nat.cast : ℕ → K[X]) (Nat.choose_succ_right_eq (2*m+1) j)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hc
    push_cast at hc
    rw [hstep, map_add, derivative_natCast_mul, derivative_pow, Nat.add_sub_cancel, derivative_neg,
      derivative_X, C_eq_natCast, pow_succ]
    push_cast
    linear_combination hi - (-X)^j * hc -
      (((2*m+1).choose (j+1) : K[X]) * (-X)^j * (-X)) * hchar

omit [Fact p.Prime] in
lemma d_tail (hm : p = 3*m+2) (hodd : Odd m) :
    derivative (tailP K m) = -C (scale K m) * W K ^ m := by
  have he := d_lower (K:=K) hm (le_refl m)
  have ho : (-X : K[X])^m = -X^m := hodd.neg_pow _
  unfold tailP scale W
  rw [derivative_mul, derivative_pow, Nat.add_sub_cancel, derivative_sub, derivative_one, derivative_X,
    C_eq_natCast, pow_succ, mul_pow, map_mul, map_add, C_eq_natCast, C_1, C_eq_natCast]
  rw [ho] at he
  push_cast
  linear_combination (1-X)^m*he

lemma tail_deg (m : ℕ) : (tailP K m).natDegree ≤ 2*m+1 := by
  have h : (lower K m m).natDegree ≤ m := by
    unfold lower
    refine natDegree_sum_le_of_forall_le _ _ ?_
    intro k hk
    have hk' := mem_range.mp hk
    apply natDegree_mul_le.trans
    rw [natDegree_natCast, natDegree_pow, natDegree_neg, natDegree_X]
    omega
  unfold tailP
  apply natDegree_mul_le.trans
  have hd : ((1-X : K[X])).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
  rw [natDegree_pow]
  have := Nat.mul_le_mul_left (m+1) hd
  omega

lemma tail_zero (m : ℕ) : (tailP K m).eval 0 = 1 := by
  unfold tailP lower
  rw [eval_mul, eval_finsetSum, sum_eq_single 0]
  · simp
  · intro k hk hne
    simp [zero_pow hne]
  · simp

lemma tail_one (m : ℕ) : (tailP K m).eval 1 = 0 := by
  simp [tailP]

lemma tail_sym (hm : p = 3*m+2) (hodd : Odd m) :
    tailP K m + (tailP K m).comp (1-X) = 1 := by
  apply sub_eq_zero.mp
  apply vanishing p
  · rw [derivative_sub, map_add, derivative_comp_one_sub_X, d_tail hm hodd, derivative_one]
    simp only [mul_comp, neg_comp, C_comp, pow_comp, W, X_comp, sub_comp, one_comp]
    ring
  · have h := tail_deg (K:=K) m
    have hh : ((tailP K m).comp (1-X)).natDegree ≤ 2*m+1 := by
      apply natDegree_comp_le.trans
      exact (Nat.mul_le_mul h ((natDegree_sub_le _ _).trans (show max (natDegree (1:K[X])) (natDegree X) ≤ 1 by simp))).trans (by simp)
    exact (natDegree_sub_le _ _).trans_lt (max_lt ((natDegree_add_le _ _).trans_lt
      (max_lt (by omega) (by omega))) (by rw [natDegree_one]; omega))
  · simp [eval_comp, tail_zero, tail_one]
  · simp [eval_comp, tail_zero, tail_one]

/-- At a sixth root of unity the upper half is a multiple of the lower
half evaluated at the inverse root. -/
lemma lower_reflect (m : ℕ) (v : K) (hv : v * (1-v) = 1) :
    (1-v)^(2*m+1) =
      (lower K m m).eval v + (-v)^(2*m+1)*(lower K m m).eval (1-v) := by
  let f (k : ℕ) := ((2*m+1).choose k : K)*(-v)^k
  have hb : (1-v)^(2*m+1) = ∑ k ∈ range (2*m+1+1), f k := by
    rw [show 1-v = -v+1 by ring, add_pow]
    simp only [f, one_pow, mul_one, mul_comm]
  rw [hb, show 2*m+1+1=m+1+(m+1) by omega, sum_range_add]
  congr 1
  · simp [lower, eval_finsetSum, f]
  rw [← sum_range_reflect]
  unfold lower
  rw [eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  unfold f
  rw [show m+1+(m+1-1-i)=2*m+1-i by omega, Nat.choose_symm (by omega)]
  simp only [eval_mul, eval_natCast, eval_pow, eval_neg, eval_X]
  have he : (-v)^(2*m+1) * (-(1-v))^i = (-v)^(2*m+1-i) := by
    conv_lhs => lhs; arg 2; rw [show 2*m+1=2*m+1-i+i by omega]
    rw [pow_add, mul_assoc, ← mul_pow, neg_mul_neg, hv, one_pow, mul_one]
  rw [mul_left_comm ((-v)^(2*m+1)), he]

omit [Fact p.Prime] [CharP K p] in
lemma sixth_power (hm : p = 3*m+2) (hodd : Odd m) (v : K) (hv : v*(1-v)=1) :
    v^p=1-v := by
  have h3 : v^3 = -1 := by linear_combination -(v+1)*hv
  rw [hm, pow_add, pow_mul, h3, hodd.neg_one_pow]
  linear_combination hv

lemma tail_eval (hm : p = 3*m+2) (hodd : Odd m) (v : K) (hv : v*(1-v)=1) :
    (1-2*v^p) * (1 - (tailP K m).eval v) + v^p = 1 := by
  have hp := sixth_power hm hodd v hv
  have hp' : (1-v)^p=v := by
    simpa using sixth_power hm hodd (1-v) (by rw [sub_sub_cancel, mul_comm, hv])
  have hs := congrArg (eval v) (tail_sym (K:=K) hm hodd)
  rw [eval_add, eval_comp, eval_sub, eval_one, eval_X] at hs
  have ht : v = (tailP K m).eval v - (1-v)*(tailP K m).eval (1-v) := by
    have hpow : (-v)^(2*m+1) = -v^(2*m+1) := (show Odd (2*m+1) from ⟨m, rfl⟩).neg_pow _
    have h1 : (1-v)^(m+1)*(-v)^(2*m+1) = -(1-v)*v^(m+1) := by
      rw [hpow, mul_neg, neg_mul, neg_inj]
      rw [show 2*m+1=m+(m+1) by omega, pow_add, pow_succ (1-v)]
      calc
        _ = (1-v) * (v*(1-v))^m * v^(m+1) := by rw [mul_pow]; ring
        _ = _ := by rw [hv, one_pow, mul_one]
    conv_lhs => rw [← hp', show p=m+1+(2*m+1) by omega, pow_add, lower_reflect m v hv]
    unfold tailP
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_mul, eval_pow, eval_sub, eval_X,
      eval_one, sub_sub_cancel, mul_add, ← mul_assoc, h1]
    ring
  have hc : (2-v)*(tailP K m).eval v = 1 := by linear_combination (1-v)*hs - ht
  rw [hp]
  linear_combination (1-v)*hc + (tailP K m).eval v * hv

omit [Fact p.Prime] in
lemma cb_half_choose {t k : ℕ} (ht : p = 2*t+1) (hk : k ≤ t) :
    ((2*k).choose k : K) = (-4:K)^k * (t.choose k : K) := by
  have ht0 : 2*(t:K)+1=0 := by
    have h := CharP.cast_eq_zero K p
    rw [ht] at h
    push_cast at h
    exact h
  induction k with
  | zero => simp
  | succ k ih =>
    have hne : ((k+1:ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have h1 := congrArg (Nat.cast : ℕ → K) (Nat.succ_mul_centralBinom_succ k)
    simp only [Nat.centralBinom_eq_two_mul_choose, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat] at h1
    have h2 := congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq t k)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at h2
    apply mul_left_cancel₀ hne
    rw [Nat.cast_add, Nat.cast_one, h1, ih (by omega), pow_succ]
    push_cast at h2
    linear_combination -((-4:K)^k * (-4))*h2 + 2*((-4:K)^k * (t.choose k : K))*ht0

noncomputable def coeffF (K : Type*) [Field K] (k : ℕ) : K :=
  ((2*k).choose k : K) / ((3*k+1:ℕ) : K)

noncomputable def antideriv (K : Type*) [Field K] (m t : ℕ) : K[X] :=
  ∑ k ∈ range (t+1), C (3 * coeffF K k) * W K ^ (m+1+k)

omit [Fact p.Prime] in
lemma derivative_entry (hm : p = 3*m+2) (ht : p=2*t+1) {k : ℕ} (hk : k ≤ t) :
    derivative (C (3 * coeffF K k) * W K ^ (m+1+k)) =
      (1-2*X) * W K ^ m * ((-4 * W K)^k * (t.choose k : K[X])) := by
  have hnd : ¬ p ∣ 3*k+1 := by
    rintro ⟨q,hq⟩
    rcases Nat.lt_or_ge q 2 with h|h
    · interval_cases q <;> simp at hq
      omega
    · have := Nat.mul_le_mul_left p h
      omega
  have hn : ((3*k+1:ℕ):K) ≠ 0 := by rw [Ne, CharP.cast_eq_zero_iff K p]; exact hnd
  have hf : 3 * coeffF K k * ((m+1+k : ℕ):K) = (-4:K)^k * (t.choose k : K) := by
    have hh : 3 * ((m+1+k : ℕ):K) = ((3*k+1:ℕ):K) := by
      push_cast
      linear_combination small_char (K:=K) hm
    unfold coeffF
    rw [mul_right_comm, hh, mul_div_cancel₀ _ hn, cb_half_choose ht hk]
  have hw : derivative (W K) = 1-2*X := by
    simp only [W, derivative_mul, derivative_X, derivative_sub, derivative_one]
    ring
  rw [derivative_C_mul, derivative_pow, hw, show m+1+k-1=m+k by omega, pow_add,
      ← mul_assoc, ← mul_assoc, ← map_mul, hf, map_mul, map_pow, C_eq_natCast]
  rw [map_neg, map_ofNat]
  ring

lemma derivative_antideriv (hm : p=3*m+2) (ht : p=2*t+1) :
    derivative (antideriv K m t) = (1-2*X^p) * W K ^ m := by
  unfold antideriv
  rw [derivative_sum]
  have he : (1-2*(X:K[X]))^p=1-2*X^p := by
    have ht2 : (2:K[X])^p=2 := by
      rw [show (2:K[X])=1+1 by norm_num, add_pow_char, one_pow]
    rw [sub_pow_char, one_pow, mul_pow, ht2]
  rw [← he]
  calc
    _ = ∑ k ∈ range (t+1), (1-2*X)*W K ^ m*((-4*W K)^k*↑(t.choose k)) := by
      apply sum_congr rfl
      intro k hk
      exact derivative_entry hm ht (Nat.le_of_lt_succ (mem_range.mp hk))
    _ = (1-2*X)*W K^m * (-4*W K + 1)^t := by
      rw [← mul_sum, add_pow]
      simp only [one_pow, mul_one]
    _ = _ := by
      rw [show -4*W K + 1=(1-2*X)^2 by unfold W; ring, ← pow_mul, ht, pow_succ]
      ring

lemma antideriv_deg (m t : ℕ) :
    (antideriv K m t).natDegree ≤ (m+1+t)*2 := by
  have hw : (W K).natDegree ≤ 2 := by
    apply natDegree_mul_le.trans
    have hd := natDegree_sub_le (1 : K[X]) X
    rw [natDegree_one, natDegree_X] at hd
    rw [natDegree_X]
    omega
  unfold antideriv
  refine natDegree_sum_le_of_forall_le _ _ ?_
  intro k hk
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow]
  exact Nat.mul_le_mul (by have := mem_range.mp hk; omega) hw

lemma antideriv_zero (m t : ℕ) (v : K) (hv : v*(1-v)=0) :
    (antideriv K m t).eval v = 0 := by
  rw [antideriv, eval_finsetSum]
  refine sum_eq_zero ?_
  intro k hk
  simp only [eval_mul, eval_pow, W, eval_sub, eval_one, eval_X, hv,
    zero_pow (show m+1+k ≠ 0 by omega), mul_zero]

/-- Two finite-field antiderivatives agree by degree and endpoint values. -/
lemma antideriv_id (hm : p=3*m+2) (ht : p=2*t+1) (hodd : Odd m) :
    C (scale K m) * antideriv K m t =
      (1-2*X^p)*(1-tailP K m) + X^p := by
  apply sub_eq_zero.mp
  apply vanishing p
  · have hp : derivative ((X:K[X])^p) = 0 := by
      rw [derivative_pow, CharP.cast_eq_zero K p, map_zero, zero_mul, zero_mul]
    rw [derivative_sub, derivative_C_mul, derivative_antideriv hm ht, map_add,
      derivative_mul, derivative_sub, derivative_one, derivative_mul, derivative_ofNat, hp,
      derivative_sub, derivative_one, d_tail hm hodd]
    ring
  · have h1 : (1-2*X^p : K[X]).natDegree ≤ p := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact natDegree_mul_le.trans (by simp)
    have h2 : (1-tailP K m).natDegree ≤ 2*m+1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (tail_deg m))
    have h3 := natDegree_mul_le_of_le h1 h2
    have h4 := (natDegree_C_mul_le (scale K m) _).trans (antideriv_deg (K:=K) m t)
    apply (natDegree_sub_le _ _).trans_lt
    apply max_lt
    · omega
    · exact (natDegree_add_le _ _).trans_lt
        (max_lt (by omega) (by rw [natDegree_X_pow]; omega))
  · have hn : p ≠ 0 := by omega
    simp [antideriv_zero m t 0 (by simp : (0:K)*(1-0)=0), tail_zero, zero_pow hn]
  · simp [antideriv_zero m t 1 (by simp : (1:K)*(1-1)=0), tail_one]
    ring

lemma choose_double (m : ℕ) :
    (2*(m+1)).choose (m+1) = 2 * (2*m+1).choose m := by
  rw [show 2*(m+1)=2*m+1+1 by omega, Nat.choose_succ_succ', two_mul ((2*m+1).choose m)]
  have he := Nat.choose_symm (show m ≤ 2*m+1 by omega)
  rw [show 2*m+1-m=m+1 by omega] at he
  rw [he]

lemma finite_identity [IsAlgClosed K] (hm : p=3*m+2) (ht : p=2*t+1) (hodd : Odd m)
    (_h3 : 3 < p) :
    (∑ k ∈ range (t+1), coeffF K k) * ((2*(m+1)).choose (m+1) : K) = 2 := by
  have h2 : (2:K) ≠ 0 := by
    rw [← Nat.cast_two, Ne, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-3:K) (by decide : 0<2)
  let v := (1+u)/2
  have hv : v*(1-v)=1 := by
    unfold v
    field_simp
    linear_combination -hu
  have hi := congrArg (eval v) (antideriv_id (K:=K) hm ht hodd)
  rw [eval_mul, eval_C, eval_add, eval_mul, eval_sub, eval_one, eval_mul, eval_ofNat,
      eval_pow, eval_X, eval_sub, eval_one, tail_eval hm hodd v hv] at hi
  have he : (antideriv K m t).eval v = 3 * ∑ k ∈ range (t+1), coeffF K k := by
    simp only [antideriv, eval_finsetSum, eval_mul, eval_C, eval_pow, W, eval_sub, eval_one,
      eval_X, hv, one_pow, mul_one, mul_sum]
  rw [he] at hi
  have hc : 3 * scale K m = ((2*m+1).choose m : K) := by
    unfold scale
    linear_combination ((2*m+1).choose m : K) * small_char (K:=K) hm
  rw [choose_double, Nat.cast_mul, Nat.cast_two, ← hc]
  linear_combination 2*hi

lemma finish_three (p : ℕ) (hp : p.Prime) (hmod : p%3=2) :
    ((∑ k ∈ Finset.range p, (a k : ℚ)) -
      (2 * p : ℚ) / ((2 * (p + 1) / 3).choose ((p + 1) / 3) : ℚ)).num % (p ^ 2 : ℤ) = 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply part_three hp hmod
  intro h3
  let m := p/3
  let t := (p-1)/2
  have ho := hp.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := ho
  have hm : p=3*m+2 := by unfold m; omega
  have ht : p=2*t+1 := by unfold t; omega
  have hodd : Odd m := ⟨m/2, by omega⟩
  let L := AlgebraicClosure (ZMod p)
  have h := finite_identity (K:=L) hm ht hodd h3
  apply (algebraMap (ZMod p) L).injective
  rw [show (p+1)/3=m+1 by omega, show 2*(p+1)/3=2*(m+1) by omega]
  simp only [F, summand, map_mul, map_natCast, map_ofNat, map_sum, map_div₀]
  exact h

end A208425Proof


namespace OpenProblemsAttempt

theorem solution (p : ℕ) (hp : p.Prime) (hmod : p%3=2) :
    ((∑ k ∈ Finset.range p, (a k : ℚ)) -
      (2 * p : ℚ) / ((2 * (p + 1) / 3).choose ((p + 1) / 3) : ℚ)).num % (p ^ 2 : ℤ) = 0 :=
  A208425Proof.finish_three p hp hmod

end OpenProblemsAttempt
