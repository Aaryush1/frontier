import FormalConjectures.OEIS.«208425»
/-!
A208425 conjecture 1 (Zhi-Wei Sun). A previous formal proof is listed at
https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000046&version=1 .
This independent proof converts the sequence to a weighted Franel sum.
Jacobsthal's binomial congruence in the needed strength follows by
reflecting and doubling the reduced residues modulo a prime power.
-/
open Finset OeisA208425

namespace A208425One

lemma vander (a b N : ℕ) (ha : a ≤ N) :
    (∑ j ∈ range (N+1), a.choose j * b.choose j) = (a+b).choose a := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  trans ∑ j ∈ range (a+1), a.choose j * b.choose j
  · symm
    apply sum_subset (range_mono (by omega))
    intro j hj h
    simp only [mem_range] at h
    rw [Nat.choose_eq_zero_of_lt (show a < j by omega), zero_mul]
  · rw [← sum_range_reflect (fun j => a.choose j * b.choose j)]
    apply sum_congr rfl
    intro j hj
    rw [Nat.add_sub_cancel, Nat.choose_symm (mem_range_succ_iff.mp hj)]

lemma inner (a b j : ℕ) (hj : j ≤ a) :
    (∑ k ∈ range (a+b+1), a.choose k * b.choose k * k.choose j) =
      a.choose j * (a-j+b).choose a := by
  rw [show a+b+1 = j+(a-j+b+1) by omega, sum_range_add]
  have hz : (∑ k ∈ range j, a.choose k * b.choose k * k.choose j) = 0 :=
    sum_eq_zero fun k hk => by rw [Nat.choose_eq_zero_of_lt (mem_range.mp hk), mul_zero]
  rw [hz, zero_add, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  trans ∑ k ∈ range (a-j+1), a.choose (j+k) * b.choose (j+k) * (j+k).choose j
  · symm
    apply sum_subset (range_mono (by omega))
    intro k hk h
    simp only [mem_range] at h
    rw [Nat.choose_eq_zero_of_lt (show a < j+k by omega), zero_mul, zero_mul]
  · rw [← sum_range_reflect (fun k => a.choose (j+k) * b.choose (j+k) * (j+k).choose j)]
    trans ∑ k ∈ range (a-j+1), a.choose j * ((a-j).choose k * b.choose (a-k))
    · apply sum_congr rfl
      intro k hk
      have h := mem_range_succ_iff.mp hk
      rw [Nat.add_sub_cancel, mul_right_comm, Nat.choose_mul (show j ≤ j+(a-j-k) by omega),
          Nat.add_sub_cancel_left, Nat.choose_symm h, show j+(a-j-k)=a-k by omega, mul_assoc]
    · apply sum_subset (range_mono (by omega))
      intro k hk h
      simp only [mem_range] at h
      rw [Nat.choose_eq_zero_of_lt (show a-j < k by omega), zero_mul, mul_zero]

/-- Pfaff–Saalschütz in a symmetric special case. -/
lemma franel (a b : ℕ) :
    (∑ k ∈ range (a+b+1), a.choose k * b.choose k * (a+b+k).choose k) =
      ((a+b).choose a)^2 := by
  have hc (k : ℕ) (hk : k ∈ range (a+b+1)) :
      a.choose k * b.choose k * (a+b+k).choose k =
        ∑ j ∈ range (a+b+1), (a+b).choose j * (a.choose k * b.choose k * k.choose j) := by
    rw [Nat.add_comm (a+b) k, ← vander k (a+b) (a+b) (mem_range_succ_iff.mp hk), mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl hc, sum_comm]
  simp_rw [← mul_sum]
  rw [pow_two]
  trans ∑ j ∈ range (a+b+1), (a+b).choose a * (a.choose j * b.choose j)
  · apply sum_congr rfl
    intro j hj
    by_cases hj' : j ≤ a
    · rw [inner a b j hj', show a-j+b = a+b-j by omega]
      by_cases hb : j ≤ b
      · have hh := Nat.choose_mul (n:=a+b) hb
        rw [show (a+b-j).choose a = (a+b-j).choose (b-j) from
            Nat.choose_symm_of_eq_add (by omega), mul_left_comm,
            ← hh, ← Nat.choose_symm_add]
        ring
      · rw [Nat.choose_eq_zero_of_lt (by omega : a+b-j < a),
          Nat.choose_eq_zero_of_lt (by omega : b < j)]
        ring
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < j), zero_mul, mul_zero]
      refine mul_eq_zero_of_right _ (sum_eq_zero ?_)
      intro k hk
      by_cases h : k ≤ a
      · rw [Nat.choose_eq_zero_of_lt (by omega : k < j), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (by omega : a < k), zero_mul, zero_mul]
  · rw [← mul_sum, vander a b (a+b) (by omega)]

def tr (n : ℕ) : ℤ := if n % 3 = 0 then 2 else -1

lemma tr_neg (n : ℕ) : tr (n+1) + tr (n+2) = -tr n := by
  unfold tr
  split_ifs <;> omega

lemma pascal (d : ℕ) :
    ∑ i ∈ range (d+1), (d.choose i : ℤ) * tr (d+i) = 2 * (-1)^d := by
  induction d with
  | zero => simp [tr]
  | succ d ih =>
    rw [sum_range_succ' _ (d+1)]
    simp_rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib]
    rw [add_assoc, show (d+1).choose 0 = d.choose 0 by simp, ← sum_range_succ' (fun i => (d.choose i : ℤ) * tr (d+1+i))]
    rw [sum_range_succ (fun i => (d.choose i : ℤ) * tr (d+1+i)) (d+1),
        Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    rw [← sum_add_distrib, pow_succ, ← mul_assoc, ← ih, sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [show d+1+(i+1)=d+i+2 by omega, show d+1+i=d+i+1 by omega,
       ← mul_add, add_comm (tr _), tr_neg]
    ring

def weight (n r : ℕ) : ℤ := (-1)^n * tr (n+r)

lemma coeff (n k : ℕ) (hk : k ≤ n) :
    (∑ r ∈ range (n+1), (n.choose r : ℤ) * r.choose k * (n-r).choose k * weight n r) =
      2 * (n.choose k : ℤ) * (n-k).choose k := by
  rw [show n+1 = k+(n-k+1) by omega, sum_range_add]
  have hz : (∑ r ∈ range k, (n.choose r : ℤ) * r.choose k * (n-r).choose k * weight n r)=0 :=
    sum_eq_zero fun r hr => by
      rw [Nat.choose_eq_zero_of_lt (mem_range.mp hr), Nat.cast_zero, mul_zero, zero_mul, zero_mul]
  rw [hz, zero_add]
  have hc (i : ℕ) (hi : i ∈ range (n-k+1)) :
      (n.choose (k+i) : ℤ) * (k+i).choose k * (n-(k+i)).choose k * weight n (k+i) =
        (n.choose k : ℤ) * (n-k).choose k *
          ((n-2*k).choose i : ℤ) * weight n (k+i) := by
    have : i ≤ n-k := mem_range_succ_iff.mp hi
    have h1 := Nat.choose_mul (n:=n) (show k ≤ k+i by omega)
    rw [Nat.add_sub_cancel_left] at h1
    have h2 := Nat.choose_mul (n:=n-k) (show i ≤ i+k by omega)
    have h3 := Nat.choose_mul (n:=n-k) (show k ≤ i+k by omega)
    rw [Nat.add_sub_cancel_left, Nat.choose_symm_add] at h2
    rw [Nat.add_sub_cancel] at h3
    rw [← Nat.cast_mul, h1, Nat.cast_mul, mul_assoc _ ((n-k).choose i : ℤ),
      ← Nat.cast_mul, show n-(k+i) = n-k-i by omega, ← h2, h3, Nat.cast_mul,
      show n-k-k = n-2*k by omega, ← mul_assoc]
  rw [sum_congr rfl hc]
  by_cases h : 2*k ≤ n
  · have hw (i : ℕ) : weight n (k+i) = (-1)^(n-2*k) * tr (n-2*k+i) := by
      have e : (-1:ℤ)^n = (-1)^(n-2*k) := by
        conv_lhs => rw [← Nat.sub_add_cancel h, pow_add, (even_two_mul k).neg_one_pow, mul_one]
      unfold weight tr
      rw [e, show (n+(k+i))%3=(n-2*k+i)%3 by omega]
    simp_rw [hw, mul_assoc]
    rw [← mul_sum, ← mul_sum]
    have hsum : (∑ i ∈ range (n-k+1), ((n-2*k).choose i : ℤ) *
        ((-1)^(n-2*k) * tr (n-2*k+i))) = 2 := by
      trans ∑ i ∈ range (n-2*k+1), ((n-2*k).choose i : ℤ) *
        ((-1)^(n-2*k) * tr (n-2*k+i))
      · symm
        apply sum_subset (range_mono (by omega))
        intro i hi hi'
        simp only [mem_range] at hi'
        rw [Nat.choose_eq_zero_of_lt (by omega : n-2*k < i), Nat.cast_zero, zero_mul]
      · simp_rw [mul_left_comm _ ((-1:ℤ)^(n-2*k))]
        rw [← mul_sum, pascal]
        rw [mul_left_comm, ← pow_add, (show Even (n-2*k+(n-2*k)) from ⟨_,rfl⟩).neg_one_pow]
        ring
    rw [hsum]; ring
  · simp [Nat.choose_eq_zero_of_lt (show n-k < k by omega)]

lemma as_cubes (n : ℕ) :
    (∑ r ∈ range (n+1), (n.choose r : ℤ)^3 * weight n r) = 2 * a n := by
  have hc (r : ℕ) (hr : r ∈ range (n+1)) :
      (n.choose r : ℤ)^3 * weight n r =
      ∑ k ∈ range (n+1), (n.choose r : ℤ) * r.choose k * (n-r).choose k *
          weight n r * (n+k).choose k := by
    have he := franel r (n-r)
    rw [Nat.add_sub_of_le (mem_range_succ_iff.mp hr)] at he
    rw [pow_succ, ← Nat.cast_pow, ← he, Nat.cast_sum, sum_mul, sum_mul]
    exact sum_congr rfl fun _ _ => by push_cast; ring
  rw [sum_congr rfl hc, sum_comm, a, Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  rw [← sum_mul, coeff n k (mem_range_succ_iff.mp hk)]
  push_cast
  ring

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

lemma scale_weight {p : ℕ} (hp : p.Prime) (h3 : 3<p) (n k : ℕ) :
    weight (p*n) (p*k) = weight n k := by
  have hodd := hp.odd_of_ne_two (by omega)
  have hnot : ¬ 3 ∣ p := by
    intro h
    rcases (Nat.dvd_prime hp).mp h with h|h <;> omega
  have hn : Nat.Prime 3 := by decide
  unfold weight tr
  rw [pow_mul, hodd.neg_one_pow, ← mul_add]
  simp only [← Nat.dvd_iff_mod_eq_zero, hn.dvd_mul, or_iff_right hnot]

lemma sum_scale {p n s : ℕ} (hp : p.Prime) (h3 : 3<p) (hs : 0<s) (hn : p^s ∣ p*n) :
    (a (p*n) : ZMod ((p^s)^3)) = (a n : ZMod ((p^s)^3)) := by
  have hu : IsUnit (2:ZMod ((p^s)^3)) := by
    simpa using zunit (i:=2) hp ⟨s,rfl⟩ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  apply hu.mul_left_cancel
  have h (N : ℕ) : 2*(a N : ZMod ((p^s)^3)) =
      ∑ k ∈ range (N+1), (N.choose k : ZMod ((p^s)^3))^3 * (weight N k : ZMod ((p^s)^3)) := by
    have he := congrArg (Int.cast : ℤ → ZMod ((p^s)^3)) (as_cubes N)
    push_cast at he
    exact he.symm
  rw [h, h]
  trans ∑ k ∈ range (p*n+1) with p ∣ k,
    ((p*n).choose k : ZMod ((p^s)^3))^3 * (weight (p*n) k : ZMod ((p^s)^3))
  · symm
    refine sum_subset (filter_subset _ _) ?_
    intro k hk hh
    have hnot : ¬p ∣ k := fun h => hh (mem_filter.mpr ⟨hk,h⟩)
    have hd : p^s ∣ (p*n).choose k :=
      ((hp.coprime_iff_not_dvd.mpr hnot).pow_left s).dvd_of_dvd_mul_right
        (hn.trans (dvd_times_choose _ _))
    rw [← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow_of_dvd hd 3), zero_mul]
  · symm
    refine sum_bij (fun k _ => p*k) ?_ ?_ ?_ ?_
    · intro k hk
      exact mem_filter.mpr ⟨mem_range_succ_iff.mpr (Nat.mul_le_mul_left p
        (mem_range_succ_iff.mp hk)), dvd_mul_right p k⟩
    · intro i hi j hj he
      exact Nat.eq_of_mul_eq_mul_left hp.pos he
    · intro i hi
      obtain ⟨h,⟨j,rfl⟩⟩ := mem_filter.mp hi
      exact ⟨j, mem_range_succ_iff.mpr (Nat.le_of_mul_le_mul_left
        (mem_range_succ_iff.mp h) hp.pos), rfl⟩
    · intro k hk
      rw [choose_cube hp h3 hs hn (mem_range_succ_iff.mp hk), scale_weight hp h3]

end A208425One

namespace OpenProblemsAttempt

theorem solution (p : ℕ) (hp : p.Prime) (hpgt3 : 3 < p) (n : ℕ) (hn : 0 < n) :
    0 ≤ padicValRat p (((a (p * n) : ℚ) - (a n : ℚ)) / ((p * n : ℚ) ^ 3)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let s := padicValNat p (p*n)
  have hs : 0 < s := by
    unfold s
    rw [padicValNat.mul hp.ne_zero hn.ne', padicValNat_self]
    omega
  have he := A208425One.sum_scale (n:=n) hp hpgt3 hs pow_padicValNat_dvd
  let z := (a (p*n) : ℤ) - (a n : ℤ)
  have hd : (p:ℤ)^(s*3) ∣ z := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd z ((p^s)^3)).mp (by
      unfold z
      push_cast
      exact sub_eq_zero.mpr he)
    rw [pow_mul]
    push_cast at h
    exact h
  rw [← Nat.cast_mul, show (a (p*n) : ℚ) - (a n : ℚ) = (z:ℚ) by unfold z; push_cast; rfl]
  rcases (padicValInt_dvd_iff _ _).mp hd with hz|hz
  · simp [hz]
  · by_cases h0 : z=0
    · simp [h0]
    have hpn : 0 < p*n := Nat.mul_pos hp.pos hn
    rw [padicValRat.div (by exact_mod_cast h0) (by positivity),
      padicValRat.pow, padicValRat.of_nat, padicValRat.of_int]
    change 0 ≤ (padicValInt p z:ℤ) - (↑(3:ℕ):ℤ) * (s:ℤ)
    omega

end OpenProblemsAttempt
