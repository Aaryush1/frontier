import FormalConjectures.ErdosProblems.«700»

/-!
The criterion for nearby primes with increasing gaps is due to A. Tresmontant
(https://erdosproblemaday.com/submission/yzwb6a), as described in the updated
Formal Conjectures notes on Erdős 700. The earlier affirmative answer is credited
there to GPT 5.6 Sol Pro prompted by Price. This independent formalization uses a
slightly stronger closeness hypothesis, explicit applications of Kummer's theorem,
and a finite counting argument with two different bin sizes.
-/

open Erdos700
open Erdos700.erdos_700
open Erdos700.erdos_700.parts
open Finset

namespace OpenProblemsAttempt

set_option maxHeartbeats 800000

/-- If there is no carry, the bottom i digits of k are at most those of n. -/
private theorem digit_le {p k n : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (h : ¬p ∣ n.choose k) (i : ℕ) (hi : 0 < i) : k % p^i ≤ n % p^i := by
  have h0 := Nat.factorization_eq_zero_of_not_dvd h
  rw [Nat.factorization_choose hp hk (b := Nat.log p n + i + 1) (by omega),
    Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  have hc : k % p^i + (n-k) % p^i < p^i :=
    lt_of_not_ge (h0 (Finset.mem_Ico.mpr ⟨hi, by omega⟩))
  calc
    _ ≤ k % p^i + (n-k) % p^i := Nat.le_add_right _ _
    _ = (k + (n-k)) % p^i := by rw [Nat.add_mod, Nat.mod_eq_of_lt hc]
    _ = _ := by rw [Nat.add_sub_of_le hk]

private theorem divides_index {p k n : ℕ} (hp : p.Prime) (hk : k ≤ n) (hd : p ∣ n)
    (h : ¬p ∣ n.choose k) : p ∣ k := by
  have h' := digit_le hp hk h 1 (by decide)
  rw [pow_one, Nat.mod_eq_zero_of_dvd hd] at h'
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem small_index {p k n : ℕ} (hp : p.Prime) (hk : k ≤ n / 2)
    (hlo : p^3 ≤ n) (hhi : n < 2 * p^3) (h : ¬p ∣ n.choose k) : k + p^3 ≤ n := by
  have h' := digit_le hp (by omega : k ≤ n) h 3 (by decide)
  rw [Nat.mod_eq_of_lt (by omega : k < p^3)] at h'
  have he : 1 ≤ n / p^3 := (Nat.le_div_iff_mul_le (by have := hp.pos; positivity)).2 (by simpa)
  have hm := Nat.mul_le_mul_left (p^3) he
  rw [mul_one] at hm
  have := Nat.mod_add_div n (p^3)
  omega

private theorem second_digit {p k n a b : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (h : ¬p ∣ n.choose k) (he : k = p*a) (hf : n = p*b) : a % p ≤ b % p := by
  have h' := digit_le hp hk h 2 (by decide)
  rw [he, hf, pow_two, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h'
  exact Nat.le_of_mul_le_mul_left h' hp.pos

private theorem neg_residue {x b p t : ℕ} (hb : 0 < b) (hbp : b < p) (he : x+b = p*t) :
    x % p + b = p := by
  have hd : p ∣ x % p + b := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, he]
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_right p t)
  obtain ⟨u, hu⟩ := hd
  have hlt := Nat.mod_lt x (show 0 < p by omega)
  have hu1 : u = 1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · rw [show u = 0 by omega, mul_zero] at hu
      omega
    · have := Nat.mul_le_mul_left p (show 2 ≤ u by omega)
      omega
  rwa [hu1, mul_one] at hu

/-- Convenient consequences of the short interval and the strict gap inequality. -/
private theorem size_bounds {p q r x y d : ℕ}
    (hx : 0 < x) (hxy : x < y) (he : q = p + x) (he' : r = q + y)
    (hd : d = x+y) (hb : 10*d^2 < p) :
    q^2 ≤ p*r ∧ q*r < 2*p^2 ∧ r < p^2 := by
  have hp : 0 < p := by omega
  have hd1 : 1 ≤ d := by omega
  have hdp : 10 * d < p := by nlinarith only [hb, hd1]
  have hxx : x^2 < p := by nlinarith only [hb, show x ≤ d by omega]
  have hqr : q*r < 2*p^2 := by
    have h1 : 10 * r < 11 * p := by omega
    nlinarith only [h1, Nat.mul_le_mul_right r (show q ≤ r by omega),
      Nat.mul_lt_mul_of_pos_right h1 (show 0 < r by omega),
      Nat.mul_lt_mul_of_pos_right h1 hp]
  refine ⟨?_, hqr, ?_⟩
  · rw [he', he]
    nlinarith only [hxx, Nat.mul_le_mul_left p hxy]
  · have hq : 2 ≤ q := by omega
    nlinarith only [hqr, Nat.mul_le_mul_right r hq]

/-- The two smaller primes cannot both be missing. The top digit at q
forces j < y and the middle digit at q gives the opposite inequality. -/
private theorem small_pair {p q r x y d k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hx : 0 < x) (hxy : x < y)
    (he : q = p+x) (he' : r = q+y) (hd : d = x+y) (hb : 10*d^2 < p)
    (hk : 1 < k) (hk' : k ≤ p*q*r / 2)
    (h1 : ¬p ∣ (p*q*r).choose k) (h2 : ¬q ∣ (p*q*r).choose k) : False := by
  obtain ⟨hlo, hhi, -⟩ := size_bounds hx hxy he he' hd hb
  have hpq : p < q := by omega
  have hkn : k ≤ p*q*r := by omega
  have hpk := divides_index hp hkn (by exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h1
  have hqk := divides_index hq hkn (by exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) h2
  obtain ⟨j, hj⟩ := ((Nat.coprime_primes hp hq).2 hpq.ne).mul_dvd_of_dvd_of_dvd hpk hqk
  have hjp : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hj; omega)
  have hpos := hp.pos
  have hqpos := hq.pos
  have h3 : q^3 ≤ p*q*r := by nlinarith only [Nat.mul_le_mul_right q hlo]
  have h4 : p*q*r < 2*q^3 := by
    have ht : p^3 ≤ q^3 := Nat.pow_le_pow_left hpq.le _
    nlinarith only [Nat.mul_lt_mul_of_pos_left hhi hpos, ht]
  have htop := small_index hq hk' h3 h4 h2
  have hjy : j < y := by
    by_contra! h
    rw [hj] at htop
    rw [he'] at htop
    nlinarith only [htop, Nat.mul_le_mul_left (p*q) h,
      Nat.mul_lt_mul_of_pos_right hpq (show 0 < q^2 by positivity)]
  have hxy' : x*y < q := by
    have hy : y ≤ d := by omega
    nlinarith only [Nat.mul_le_mul (show x ≤ d by omega) hy, hb, hpq]
  have hmid := second_digit hq hkn h2 (a := p*j) (b := p*r)
    (by rw [hj]; ring) (by ring)
  have hkx := neg_residue (x := p*j) (t := j) (mul_pos hx hjp)
    ((Nat.mul_lt_mul_of_pos_left hjy hx).trans hxy') (by rw [he]; ring)
  have hnx := neg_residue (x := p*r) (t := p+y) (mul_pos hx (by omega : 0 < y))
    hxy' (by rw [he', he]; ring)
  have := Nat.mul_lt_mul_of_pos_left hjy hx
  omega

/-- Nor can the largest prime and either smaller prime both be missing.
The high digits force j to be small, and hence the middle digit of k at r
would be too large. -/
private theorem large_pair {p q r x y d a k : ℕ}
    (ha : a.Prime) (hr : r.Prime) (hx : 0 < x) (hxy : x < y)
    (he : q = p+x) (he' : r = q+y) (hd : d = x+y) (hb : 10*d^2 < p)
    (hpa : p ≤ a) (haq : a ≤ q) (han : a ∣ p*q*r)
    (hk : 1 < k) (hk' : k ≤ p*q*r / 2)
    (h1 : ¬a ∣ (p*q*r).choose k) (h2 : ¬r ∣ (p*q*r).choose k) : False := by
  obtain ⟨hlo, hhi, -⟩ := size_bounds hx hxy he he' hd hb
  have har : a < r := by omega
  have hkn : k ≤ p*q*r := by omega
  have hak := divides_index ha hkn han h1
  have hrk := divides_index hr hkn (dvd_mul_left _ _) h2
  obtain ⟨j, hj⟩ := ((Nat.coprime_primes ha hr).2 har.ne).mul_dvd_of_dvd_of_dvd hak hrk
  have hjp : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hj; omega)
  have hpos : 0 < p := by omega
  have hrpos := hr.pos
  have h3 : a^3 ≤ p*q*r := by
    refine (Nat.pow_le_pow_left haq 3).trans ?_
    nlinarith only [Nat.mul_le_mul_right q hlo]
  have h4 : p*q*r < 2*a^3 := by
    have ht : p^3 ≤ a^3 := Nat.pow_le_pow_left hpa _
    nlinarith only [Nat.mul_lt_mul_of_pos_left hhi hpos, ht]
  have htop := small_index ha hk' h3 h4 h1
  have hjd : j < 2*d := by
    by_contra! h
    have h1' : p * r * (2*d) ≤ k := by
      rw [hj]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right r hpa) h
    have h2' : p^3 ≤ a^3 := Nat.pow_le_pow_left hpa _
    have h3' : q*r < p^2 + r*(2*d) := by
      have hqr : q < r := by omega
      have hrd : r = p+d := by omega
      nlinarith only [Nat.mul_lt_mul_of_pos_right hqr hrpos,
        show r^2 = p^2 + 2*p*d + d^2 by rw [hrd]; ring,
        show r*d = p*d + d^2 by rw [hrd]; ring]
    nlinarith only [Nat.mul_lt_mul_of_pos_left h3' hpos, h1', h2', htop]
  let e := r-a
  have hep : 0 < e := by omega
  have hed : e ≤ d := by omega
  have hbd : e*j + d*y < r := by
    nlinarith only [Nat.mul_le_mul hed hjd.le, Nat.mul_le_mul_left d (show y ≤ d by omega),
      hb, show p < r by omega]
  have hmid := second_digit hr hkn h2 (a := a*j) (b := p*q)
    (by rw [hj]; ring) (by ring)
  have hkx := neg_residue (x := a*j) (t := j) (mul_pos hep hjp)
    (by omega : e*j < r) (by rw [← add_mul, show a+e = r by omega])
  have hpr : p*q % r = d*y := by
    have hyp : y ≤ p := by nlinarith only [hb, show y ≤ d by omega]
    have heq : p*q = d*y + r*(p-y) := by
      have h1' : r = p+d := by omega
      have h2' : q+y = r := by omega
      rw [Nat.mul_sub]
      have h3' : r*y ≤ r*p := Nat.mul_le_mul_left _ hyp
      have h4' : p*q + r*y = d*y + r*p := by
        nlinarith only [congrArg (fun t => p*t) h2', congrArg (fun t => t*y) h1']
      omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : d*y < r)]
  omega

private theorem large_product {p q r a b n k : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (han : a ∣ n) (hbn : b ∣ n) (hac : a ∣ n.choose k) (hbc : b ∣ n.choose k)
    (hn : n = p*q*r) (hr : r < p^2) (hp : 0 < p) (hq : p ≤ q) (hrq : q ≤ r)
    (hpq : p*q ≤ a*b) : n < Nat.gcd n (n.choose k) ^ 2 := by
  have hpos : 0 < n := by
    rw [hn]
    exact mul_pos (mul_pos hp (hp.trans_le hq)) ((hp.trans_le hq).trans_le hrq)
  have hd : a*b ∣ Nat.gcd n (n.choose k) :=
    ((Nat.coprime_primes ha hb).2 hab).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_gcd han hac) (Nat.dvd_gcd hbn hbc)
  have hprod : p*q ≤ Nat.gcd n (n.choose k) :=
    hpq.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) hd)
  have hlt : r < p*q := by nlinarith only [hr, Nat.mul_le_mul_left p hq]
  have hpos' : 0 < p*q := by omega
  calc
    n = p*q*r := hn
    _ < (p*q)^2 := by rw [pow_two]; exact Nat.mul_lt_mul_of_pos_left hlt hpos'
    _ ≤ _ := Nat.pow_le_pow_left hprod _

private theorem triple_bound {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hgap : q-p < r-q) (hclose : 10*(r-p)^2 < p) :
    p*q*r < (f (p*q*r))^2 := by
  let x := q-p
  let y := r-q
  let d := r-p
  have hx : 0 < x := by omega
  have hxy : x < y := hgap
  have he : q = p+x := by omega
  have he' : r = q+y := by omega
  have hd : d = x+y := by omega
  have hrp := (size_bounds hx hxy he he' hd hclose).2.2
  have hpn : p ∣ p*q*r := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hqn : q ∣ p*q*r := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hrn : r ∣ p*q*r := dvd_mul_left _ _
  have hn : 4 ≤ p*q*r := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul hp.two_le hq.two_le) hr.two_le
    omega
  have hne : (fSet (p*q*r)).Nonempty :=
    ⟨_, f_mem _ 2 (by decide) (by omega)⟩
  obtain ⟨k, hk, hk', hkeq⟩ := Nat.sInf_mem hne
  rw [f_eq, hkeq]
  by_cases hc : p ∣ (p*q*r).choose k
  · by_cases hc' : q ∣ (p*q*r).choose k
    · exact large_product hp hq hpq.ne hpn hqn hc hc' rfl hrp hp.pos hpq.le hqr.le le_rfl
    · have hc'' : r ∣ (p*q*r).choose k := by
        by_contra h
        exact large_pair hq hr hx hxy he he' hd hclose hpq.le le_rfl hqn hk hk' hc' h
      exact large_product hp hr (hpq.trans hqr).ne hpn hrn hc hc'' rfl hrp hp.pos hpq.le hqr.le
        (Nat.mul_le_mul_left p hqr.le)
  · have hc' : q ∣ (p*q*r).choose k := by
      by_contra h
      exact small_pair hp hq hx hxy he he' hd hclose hk hk' hc h
    have hc'' : r ∣ (p*q*r).choose k := by
      by_contra h
      exact large_pair hp hr hx hxy he he' hd hclose le_rfl hpq.le hpn hk hk' hc h
    exact large_product hq hr hqr.ne hqn hrn hc' hc'' rfl hrp hp.pos hpq.le hqr.le
      (Nat.mul_le_mul hpq.le hqr.le)

/-- A crude Chebyshev-type estimate from the central binomial coefficient. -/
private theorem binomial_bound {u : ℕ} (hu : 0 < u) :
    Nat.centralBinom u ≤ (2*u)^((range (2*u+1)).filter Nat.Prime).card := by
  let F (p : ℕ) := p ^ (Nat.centralBinom u).factorization p
  calc
    _ = ∏ p ∈ range (2*u+1), F p := (Nat.prod_pow_factorization_centralBinom u).symm
    _ = ∏ p ∈ (range (2*u+1)).filter Nat.Prime, F p := by
      symm
      apply Finset.prod_filter_of_ne
      intro p _ h
      by_contra hp
      simp [F, Nat.factorization_eq_zero_of_not_prime _ hp] at h
    _ ≤ ∏ _p ∈ (range (2*u+1)).filter Nat.Prime, (2*u) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p _
      exact Nat.pow_factorization_choose_le (by omega : 0 < 2*u)
    _ = _ := by rw [Finset.prod_const]

private theorem exp_bound (k : ℕ) (hk : 10 ≤ k) : 9 * (1 + 6*k) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private theorem many_primes {m k : ℕ} (hk : 10 ≤ k) (he : m = 2^k) :
    8*m^5 < ((range (2*m^6+1)).filter Nat.Prime).card := by
  have hm := exp_bound k hk
  have hm' : 11 ≤ m := by omega
  have h4 : 4 ≤ m^6 := by have := Nat.le_self_pow (by decide : 6 ≠ 0) m; omega
  have h5 : 1 ≤ m^5 := by have := Nat.le_self_pow (by decide : 5 ≠ 0) m; omega
  have he' : (2:ℕ)^(1+6*k) = 2*m^6 := by rw [he, pow_add, mul_comm 6 k, pow_mul, pow_one]
  by_contra! h
  have hlt : (2:ℕ)^(2*m^6) < (2^(1+6*k))^(8*m^5+1) := by
    calc
      _ = 4^(m^6) := by rw [pow_mul, show (2:ℕ)^2 = 4 by decide]
      _ < m^6 * Nat.centralBinom (m^6) := Nat.four_pow_lt_mul_centralBinom _ h4
      _ ≤ 2*m^6 * ((2*m^6)^(8*m^5)) := by
        exact Nat.mul_le_mul (by omega)
          ((binomial_bound (by omega : 0 < m^6)).trans (Nat.pow_le_pow_right (by omega) h))
      _ = _ := by rw [he', pow_succ (2*m^6) (8*m^5), mul_comm]
  rw [← pow_mul, Nat.pow_lt_pow_iff_right (by decide : 1 < 2)] at hlt
  have hsize : 9 * (1+6*k) ≤ m := by omega
  have hmul := Nat.mul_le_mul_left (1+6*k) (show 8*m^5+1 ≤ 9*m^5 by omega)
  nlinarith only [hlt, hmul, Nat.mul_le_mul_right (m^5) hsize]

private theorem same_bin {p q m : ℕ} (hm : 0 < m) (he : p/m = q/m) : q < p+m := by
  have h := Nat.mod_add_div p m
  rw [he] at h
  have := Nat.mod_add_div q m
  have := Nat.mod_lt q hm
  omega

private theorem same_remainder {p q m : ℕ} (he : p%m = q%m) (hlt : p < q) : p+m ≤ q := by
  have h := Nat.mod_add_div p m
  rw [he] at h
  have h' := Nat.mod_add_div q m
  have hd : p/m < q/m := by
    by_contra! hle
    have := Nat.mul_le_mul_left m hle
    omega
  have := Nat.mul_le_mul_left m hd
  rw [Nat.mul_succ] at this
  omega

/-- A prime is marked if it has an earlier prime above the cutoff in its short bin. -/
private def Marked (m q : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ m^5 ≤ p ∧ p < q ∧ p/m = q/m

/-- Two marked primes in the same long bin and the same residue class
give the desired triple. -/
private theorem from_marked {q r m : ℕ} (hm : 11 ≤ m)
    (hqr : q < r) (hmark : Marked m q)
    (hbin : q/(m*m) = r/(m*m)) (hres : q%m = r%m) :
    ∃ p : ℕ, p.Prime ∧ m^5 ≤ p ∧ p < q ∧ q-p < r-q ∧ 10*(r-p)^2 < p := by
  obtain ⟨p, hp, hpm, hpq, he⟩ := hmark
  have hm0 : 0 < m := by omega
  have hgap := same_bin hm0 he
  have hgap' := same_remainder hres hqr
  have heb : p/(m*m) = r/(m*m) := by
    rw [← hbin, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, he]
  have hbig := same_bin (mul_pos hm0 hm0) heb
  refine ⟨p, hp, hpm, hpq, by omega, ?_⟩
  calc
    _ ≤ 10*(m*m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ < m^5 := by
      have h := Nat.mul_lt_mul_of_pos_right (show 10 < m by omega)
        (show 0 < m^4 by positivity)
      nlinarith only [h]
    _ ≤ _ := hpm

private theorem close_primes (b : ℕ) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ b < p ∧ p < q ∧ q < r ∧
      q-p < r-q ∧ 10*(r-p)^2 < p := by
  classical
  let k := b+10
  let m := 2^k
  have hk : 10 ≤ k := by omega
  have hm : 11 ≤ m := by have := Nat.lt_two_pow_self (n := k); omega
  have hm0 : 0 < m := by omega
  have hm5 := Nat.le_self_pow (by decide : 5 ≠ 0) m
  have hb : b < m^5 := by have := Nat.lt_two_pow_self (n := k); omega
  let P := (range (2*m^6+1)).filter Nat.Prime
  let H := P.filter (fun p => m^5 ≤ p)
  let L := P.filter (fun p => ¬m^5 ≤ p)
  let A := H.filter (Marked m)
  let B := H.filter (fun p => ¬Marked m p)
  have hP : 8*m^5 < P.card := many_primes hk rfl
  have hl : L.card ≤ m^5 := by
    rw [← card_range (m^5)]
    exact card_le_card fun p h => mem_range.mpr (lt_of_not_ge (mem_filter.mp h).2)
  have hH (q : ℕ) (h : q ∈ H) : q.Prime ∧ m^5 ≤ q ∧ q ≤ 2*m^6 := by
    obtain ⟨hq, hm⟩ := mem_filter.mp h
    obtain ⟨hu, hp⟩ := mem_filter.mp hq
    exact ⟨hp, hm, Nat.lt_succ_iff.mp (mem_range.mp hu)⟩
  have hB : B.card ≤ 2*m^5+1 := by
    rw [← card_range (2*m^5+1)]
    apply card_le_card_of_injOn (fun q => q/m)
    · intro q hq
      have h := (hH q (mem_filter.mp hq).1).2.2
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hm0).2
      nlinarith only [h, hm0]
    · intro q hq r hr he
      obtain ⟨hp, hc⟩ := mem_filter.mp hq
      obtain ⟨hp', hc'⟩ := mem_filter.mp hr
      rcases lt_trichotomy q r with h | h | h
      · exact (hc' ⟨q, (hH q hp).1, (hH q hp).2.1, h, he⟩).elim
      · exact h
      · exact (hc ⟨r, (hH r hp').1, (hH r hp').2.1, h, he.symm⟩).elim
  by_contra hn
  have bad (q : ℕ) (hq : q ∈ A) (r : ℕ) (hr : r ∈ A)
      (hqr : q < r) (he : (q/(m*m), q%m) = (r/(m*m), r%m)) : False := by
    have h1 := (hH q (mem_filter.mp hq).1).1
    have h2 := (hH r (mem_filter.mp hr).1).1
    obtain ⟨p, hp, hpm, hpq, hgap, hclose⟩ := from_marked hm hqr
      (mem_filter.mp hq).2 (congrArg Prod.fst he) (congrArg Prod.snd he)
    exact hn ⟨p,q,r,hp,h1,h2,hb.trans_le hpm,hpq,hqr,hgap,hclose⟩
  have hA : A.card ≤ (2*m^4+1)*m := by
    rw [show (2*m^4+1)*m = ((range (2*m^4+1)) ×ˢ range m).card by simp]
    apply card_le_card_of_injOn (fun q => (q/(m*m), q%m))
    · intro q hq
      have h := (hH q (mem_filter.mp hq).1).2.2
      apply mem_product.mpr
      refine ⟨mem_range.mpr ?_, mem_range.mpr (Nat.mod_lt _ hm0)⟩
      apply (Nat.div_lt_iff_lt_mul (mul_pos hm0 hm0)).2
      nlinarith only [h, mul_pos hm0 hm0]
    · intro q hq r hr he
      rcases lt_trichotomy q r with h | h | h
      · exact (bad q hq r hr h he).elim
      · exact h
      · exact (bad r hr q hq h he.symm).elim
  have hsplit : H.card + L.card = P.card := card_filter_add_card_filter_not (s := P) (fun p => m^5 ≤ p)
  have hsplit' : A.card + B.card = H.card := card_filter_add_card_filter_not (s := H) (Marked m)
  nlinarith only [hP, hl, hA, hB, hsplit, hsplit', hm5, hm]

theorem solution : {n : ℕ | ¬ n.Prime ∧ 1 < n ∧ (f n) ^ 2 > n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨p,q,r,hp,hq,hr,hbp,hpq,hqr,hgap,hclose⟩ := close_primes b
  have h1 : 1 < p*q := by have := Nat.mul_le_mul hp.two_le hq.two_le; omega
  have h2 : p ≤ p*q*r := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl p) hq.one_le) hr.one_le
    simpa using this
  exact ⟨p*q*r, ⟨Nat.not_prime_mul h1.ne' hr.ne_one, hp.one_lt.trans_le h2,
    triple_bound hp hq hr hpq hqr hgap hclose⟩, hbp.trans_le h2⟩

end OpenProblemsAttempt
