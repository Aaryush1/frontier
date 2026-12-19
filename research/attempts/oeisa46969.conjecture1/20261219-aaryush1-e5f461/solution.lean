import FormalConjectures.OEIS.«46969»

namespace OpenProblemsAttempt
open OeisA46969

/- Set n = 2p and q = n-1. We show that 6Bₙ is an integer divisible by p but
coprime to 6q. The exact denominator is then 12q. To test at p and q, we
combine two congruences for power sums over a complete system of residues. -/

open Finset

/- A first-order expansion modulo a square. -/
private lemma powers_linear {R : Type*} [CommRing R] (x t : R) (ht : t^2 = 0) (k : ℕ) :
    (x+t)^(k+1) = x^(k+1) + (k+1 : R) * t * x^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (x+t), ih]
    push_cast
    linear_combination ((k+1 : R) * x^k) * ht

private lemma split_even_odd {R : Type*} [CommRing R] (f : ℕ → R) (h : ℕ) :
    ∑ i ∈ range (2*h+1), f i =
    (∑ i ∈ range (h+1), f (2*i)) + ∑ i ∈ range h, f (2*i+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)+1 = 2*h+1+1+1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ (fun i => f (2*i)) (h+1), sum_range_succ (fun i => f (2*i+1)) h,
        show 2*(h+1) = 2*h+1+1 by omega]
    abel

/- For r = 2h+1, doubling residues gives all even residues and then
all odd residues shifted by r. Use this identity in the ring modulo r². -/
private lemma doubling_aux {R : Type*} [CommRing R] (r h k : ℕ) (hr : r = 2*h+1)
    (ht : (r : R)^2 = 0) :
    ((2 : R)^(k+1)-1) * (∑ i ∈ range r, (i:R)^(k+1)) =
      ((k:R)+1) * (r:R) * ∑ j ∈ range h, (2*(j:R)+1)^k := by
  have h₁ := split_even_odd (fun i : ℕ => (i:R)^(k+1)) h
  rw [← hr] at h₁
  push_cast at h₁
  have h₂ : (2 : R)^(k+1) * (∑ i ∈ range r, (i:R)^(k+1)) =
      (∑ i ∈ range (h+1), (2*(i:R))^(k+1)) +
      ∑ i ∈ range h, (2*(i:R)+1+(r:R))^(k+1) := by
    simp only [mul_sum, ← mul_pow]
    conv_lhs => rw [show r = (h+1)+h by omega, sum_range_add]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [hr]
    push_cast
    ring
  rw [sub_mul, one_mul, h₂, h₁]
  simp_rw [powers_linear _ _ ht, sum_add_distrib, mul_sum]
  abel

private lemma doubling (r h n : ℕ) (hr : r = 2*h+1) (hn : 0 < n) :
    (r : ℤ)^2 ∣ ((2:ℤ)^n - 1) * (∑ i ∈ range r, (i:ℤ)^n) -
      (n:ℤ) * (r:ℤ) * ∑ j ∈ range h, (2*(j:ℤ)+1)^(n-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  exact doubling_aux (R := ZMod (r^2)) r h k hr (by
    rw [← Nat.cast_pow]
    simp)

private lemma sum_odd_pow (q h : ℕ) [Fact q.Prime] :
    (∑ j ∈ range h, (2*(j:ZMod q)+1)^q) = (h:ZMod q)^2 := by
  simp_rw [ZMod.pow_card]
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ, ih]; push_cast; ring

private lemma int_sum (s : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ i ∈ s, ∃ z : ℤ, (z : ℚ) = f i) :
    ∃ z : ℤ, (z : ℚ) = ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨z, hz⟩ := h a (mem_insert_self _ _)
    obtain ⟨w, hw⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    exact ⟨z+w, by rw [sum_insert ha, Int.cast_add, hz, hw]⟩

/- Any common multiple of the primes through n+1 clears all Bernoulli
denominators through index n by the von Staudt–Clausen theorem. -/
private lemma int_bernoulli (n m i : ℕ) (hn : 0 < n) (hi : i ≤ n)
    (hm : ∀ l : ℕ, l.Prime → l < n + 2 → l ∣ m) :
    ∃ z : ℤ, (z : ℚ) = (m : ℚ) * bernoulli i := by
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp he
    subst i
    obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    let s := (range (2*k+2)).filter fun l => l.Prime ∧ l-1 ∣ 2*k
    have hw : ∃ w : ℤ, (w:ℚ) = ∑ l ∈ s, (m:ℚ) * ((1:ℚ)/l) := by
      apply int_sum
      intro l hl
      obtain ⟨hlr, hpl, _⟩ := mem_filter.mp hl
      have hlt := mem_range.mp hlr
      obtain ⟨b, hb⟩ := hm l hpl (by omega)
      refine ⟨b, ?_⟩
      rw [hb]
      have : (l:ℚ) ≠ 0 := by exact_mod_cast hpl.ne_zero
      push_cast
      field_simp
    obtain ⟨w,hw⟩ := hw
    refine ⟨(m:ℤ)*z-w, ?_⟩
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hz, hw, ← mul_sum, mul_add]
    exact add_sub_cancel_right _ _
  · by_cases h1 : i = 1
    · obtain ⟨b,hb⟩ := hm 2 Nat.prime_two (by omega)
      refine ⟨-(b:ℤ), ?_⟩
      rw [h1, bernoulli_one, hb]
      push_cast
      ring
    · have hp := ho.pos
      exact ⟨0, by rw [bernoulli_eq_zero_of_odd ho (by omega)]; simp⟩

/- Clear denominators in Faulhaber's formula. The penultimate coefficient
vanishes and the lower terms have at least three powers of r, one of
which suffices to absorb the possible factor r in the denominator. -/
private lemma cleared_faulhaber (n r D : ℕ) (hn : 3 < n) (he : Even n)
    (hD : ∀ l : ℕ, l.Prime → l < n + 2 → l ∣ r * D)
    (u : ℤ) (hu : (u:ℚ) = 6 * bernoulli n) :
    (r:ℤ)^2 ∣ (D:ℤ) * ((n:ℤ)+1) *
      (6 * (∑ i ∈ range r, (i:ℤ)^n) - (r:ℤ) * u) := by
  let f (i : ℕ) := bernoulli i * ((n+1).choose i) * (r:ℚ)^(n+1-i)
  have hs : ((n:ℚ)+1) * (∑ i ∈ range r, (i:ℚ)^n) =
      ∑ i ∈ range (n+1), f i := by
    rw [sum_range_pow, ← sum_div]
    unfold f
    field_simp
  have hlast : f n = bernoulli n * ((n:ℚ)+1) * r := by
    simp [f, Nat.choose_succ_self_right]
  rw [sum_range_succ, hlast] at hs
  have hz : ∃ z : ℤ, (z:ℚ) * (r:ℚ)^2 = ∑ i ∈ range n, (D:ℚ) * f i := by
    have local_int (i : ℕ) (hi : i ∈ range n) :
        ∃ z : ℤ, (z:ℚ) * (r:ℚ)^2 = (D:ℚ) * f i := by
      have hlt := mem_range.mp hi
      by_cases h : i+1 = n
      · have hoi : Odd i := by
          obtain ⟨k,hk⟩ := he
          exact ⟨k-1, by omega⟩
        refine ⟨0, ?_⟩
        simp [f, bernoulli_eq_zero_of_odd hoi (by omega)]
      · obtain ⟨w,hw⟩ := int_bernoulli n (r*D) i (by omega) hlt.le hD
        refine ⟨w * ((n+1).choose i : ℤ) * (r:ℤ)^(n+1-i-3), ?_⟩
        unfold f
        push_cast
        rw [hw, Nat.cast_mul]
        conv_rhs => rw [show n+1-i = (n+1-i-3)+3 by omega, pow_add]
        ring
    choose! g hg using local_int
    refine ⟨∑ i ∈ range n, g i, ?_⟩
    rw [Int.cast_sum, sum_mul]
    exact sum_congr rfl hg
  obtain ⟨z,hz⟩ := hz
  rw [← mul_sum] at hz
  refine ⟨6*z, ?_⟩
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [hu]
  linear_combination 6 * (D:ℚ) * hs - 6 * hz

/- Eliminate the power sum, cancel one power of r and reduce modulo r. -/
private lemma special_kummer (n r h : ℕ) [hpr : Fact r.Prime] (hr : r = 2*h+1)
    (hn : 3 < n) (he : Even n) (hnr : (n : ZMod r)+1 ≠ 0)
    (u : ℤ) (hu : (u:ℚ) = 6 * bernoulli n) :
    ((2:ZMod r)^n-1) * (u:ZMod r) =
      6 * (n:ZMod r) * ∑ j ∈ range h, (2*(j:ZMod r)+1)^(n-1) := by
  let T := (range (n+2)).filter (fun l => l.Prime ∧ l ≠ r)
  let D := ∏ l ∈ T, l
  have hD : ∀ l : ℕ, l.Prime → l < n + 2 → l ∣ r * D := by
    intro l hl hlr
    by_cases e : l = r
    · exact e ▸ dvd_mul_right _ _
    · have hm : l ∈ T := mem_filter.mpr ⟨mem_range.mpr hlr, hl, e⟩
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun l : ℕ => l) hm) _
  have hDr : (D:ZMod r) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    apply hpr.out.coprime_iff_not_dvd.mp
    apply Nat.Coprime.prod_right
    intro l hl
    obtain ⟨_, hlp, hlr⟩ := mem_filter.mp hl
    exact (Nat.coprime_primes hpr.out hlp).mpr (Ne.symm hlr)
  obtain ⟨z,hz⟩ := cleared_faulhaber n r D hn he hD u hu
  obtain ⟨w,hw⟩ := doubling r h n hr (by omega)
  have hv : (D:ℤ)*((n:ℤ)+1)*(((2:ℤ)^n-1)*u -
      6*(n:ℤ)*(∑ j ∈ range h, (2*(j:ℤ)+1)^(n-1))) =
      (r:ℤ) * (6*(D:ℤ)*((n:ℤ)+1)*w - ((2:ℤ)^n-1)*z) := by
    apply mul_left_cancel₀ (show (r:ℤ) ≠ 0 by exact_mod_cast hpr.out.ne_zero)
    linear_combination 6*(D:ℤ)*((n:ℤ)+1)*hw - ((2:ℤ)^n-1)*hz
  have hmod := congrArg (fun v : ℤ => (v:ZMod r)) hv
  push_cast at hmod
  rw [ZMod.natCast_self, zero_mul] at hmod
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmod).resolve_left (mul_ne_zero hDr hnr))

private lemma no_three_div {l : ℕ} (hl : l.Prime) (h : 3 < l) : ¬3 ∣ l := by
  rw [Nat.dvd_prime hl]
  omega

/- Only 2 and 3 appear in the von Staudt–Clausen correction since
2p+1 must be divisible by 3. -/
private lemma exact_staudt {p : ℕ} (hp : p.Prime) (hq : (2*p-1).Prime) (hg : 3 < p) :
    ∃ u : ℤ, (u : ℚ) = 6*bernoulli (2*p) ∧ ¬(2:ℤ) ∣ u ∧ ¬(3:ℤ) ∣ u := by
  have hset : ((range (2*p+2)).filter fun l => l.Prime ∧ l - 1 ∣ 2*p) = {2,3} := by
    ext l
    rw [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, hl, hd⟩
      by_cases h2 : l = 2
      · exact Or.inl h2
      obtain ⟨k,rfl⟩ := hl.odd_of_ne_two h2
      rw [Nat.add_sub_cancel, Nat.mul_dvd_mul_iff_left (by decide : 0 < (2:ℕ))] at hd
      rcases (Nat.dvd_prime hp).mp hd with h1|h1
      · omega
      · have h3 := no_three_div hp hg
        have h4 := no_three_div hq (by omega)
        have h5 := no_three_div hl (by omega)
        have h1p : p = 3*(p/3)+1 ∨ p = 3*(p/3)+2 := by omega
        rcases h1p with h1p | h1p
        · exact (h5 ⟨2*(p/3)+1, by omega⟩).elim
        · exact (h4 ⟨2*(p/3)+1, by omega⟩).elim
    · rintro (rfl|rfl)
      · exact ⟨by omega, Nat.prime_two, by simp⟩
      · exact ⟨by omega, Nat.prime_three, by simp⟩
  obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen p
  rw [hset, sum_insert (by decide : (2:ℕ) ∉ ({3}:Finset ℕ)), sum_singleton] at hz
  refine ⟨6*z-5, ?_, by omega, by omega⟩
  push_cast
  rw [hz]
  ring

/- At p the right side vanishes and the multiplier of u is 3. -/
private lemma p_divides {p : ℕ} (hp : p.Prime) (hg : 3 < p)
    (u : ℤ) (hu : (u:ℚ) = 6 * bernoulli (2*p)) : (p:ℤ) ∣ u := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h,hh⟩ := hp.odd_of_ne_two (by omega)
  have hn : ((2*p:ℕ):ZMod p) = 0 := by simp
  have hk := special_kummer (2*p) p h hh (by omega) (even_two_mul p)
    (by rw [hn]; simp) u hu
  have heq : (2:ZMod p)^(2*p)-1 = 3 := by
    rw [pow_mul, ZMod.pow_card]
    ring
  have h3 : (3:ZMod p) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hg)
  rw [heq, hn, mul_zero, zero_mul] at hk
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp ((mul_eq_zero.mp hk).resolve_left h3)

/- At q the odd power sum is the sum of the first h odd numbers
by Fermat, so its residue is nonzero. -/
private lemma q_not_divides {p q : ℕ} (hq : q.Prime) (hg : 3 < q)
    (hpq : 2*p = q+1)
    (u : ℤ) (hu : (u:ℚ) = 6 * bernoulli (2*p)) : ¬ (q:ℤ) ∣ u := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨h,hh⟩ := hq.odd_of_ne_two (by omega)
  have hn : ((2*p:ℕ):ZMod q) = 1 := by rw [hpq]; simp
  have h2 : (2:ZMod q) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 q).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : (3:ZMod q) ≠ 0 := by
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 3 q).mp (Nat.not_dvd_of_pos_of_lt (by decide) hg)
  have h6 : (6:ZMod q) ≠ 0 := by
    rw [show (6:ZMod q) = 2*3 by ring]
    exact mul_ne_zero h2 h3
  have hhq : (h:ZMod q) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hk := special_kummer (2*p) q h hh (by omega) (even_two_mul p)
    (by rw [hn, one_add_one_eq_two]; exact h2) u hu
  intro hd
  have huz := (ZMod.intCast_zmod_eq_zero_iff_dvd u q).mpr hd
  rw [huz, mul_zero, hn, mul_one, show 2*p-1 = q by omega, sum_odd_pow] at hk
  exact mul_ne_zero h6 (pow_ne_zero 2 hhq) hk.symm

private lemma cp_abs_of_prime (s : ℕ) (h : s.Prime) (p : ℕ) (v : ℤ)
    (hn : ¬ (s:ℤ) ∣ (p:ℤ)*v) : s.Coprime v.natAbs := by
  apply h.coprime_iff_not_dvd.mpr
  intro hd
  apply hn
  apply dvd_mul_of_dvd_right
  rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

private lemma exact_denominator (p : ℕ) (hp : p.Prime) (hp' : (2*p-1).Prime)
    (h3 : 3 < p) :
    (bernoulli (2*p) / ((2*p*(2*p-1) : ℕ) : ℚ)).den = 12 * (2*p-1) := by
  obtain ⟨u,hu,h2,h₃⟩ := exact_staudt hp hp' h3
  have hq := q_not_divides hp' (by omega) (by omega : 2*p = 2*p-1+1) u hu
  obtain ⟨v,hv⟩ := p_divides hp h3 u hu
  rw [hv] at h2 h₃ hq hu
  have hc2 := cp_abs_of_prime 2 Nat.prime_two p v (by simpa using h2)
  have hc3 := cp_abs_of_prime 3 Nat.prime_three p v (by simpa using h₃)
  have hcq := cp_abs_of_prime _ hp' p v hq
  have hc : v.natAbs.Coprime (12 * (2*p-1)) := by
    rw [show 12 = (2:ℕ)^2 * 3 by decide]
    exact ((hc2.pow_left 2).mul_left hc3 |>.mul_left hcq).symm
  let q := 2*p-1
  have hqn : 0 < q := hp'.pos
  have hden := Rat.den_div_eq_of_coprime (a := v) (b := ((12*q:ℕ):ℤ))
      (by positivity) (by rw [Int.natAbs_natCast]; exact hc)
  have he : bernoulli (2*p) / ((2*p*q : ℕ) : ℚ) =
      (v:ℚ) / (((12*q:ℕ):ℤ) : ℚ) := by
    push_cast at hu ⊢
    have hbase : bernoulli (2*p) = (p:ℚ) * v / 6 := by linarith
    rw [hbase]
    field_simp
    ring
  change (bernoulli (2*p) / ((2*p*q : ℕ) : ℚ)).den = 12*q
  rw [he]
  exact_mod_cast hden

theorem solution (p : ℕ) (hp : p.Prime) (hp' : (2 * p - 1).Prime) (h3 : 3 < p) :
    (a p / 12).Prime := by
  simp only [a, if_neg hp.ne_zero]
  rw [exact_denominator p hp hp' h3, Nat.mul_div_cancel_left _ (by decide : 0 < 12)]
  exact hp'

end OpenProblemsAttempt
