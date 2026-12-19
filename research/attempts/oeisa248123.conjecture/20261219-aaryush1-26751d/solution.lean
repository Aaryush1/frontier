import FormalConjectures.OEIS.«248123»

/-!
# Coprime multiples dividing a Catalan number

The prime factors of the witness come from two short intervals in a single
residue class. Divergence of the sum of log(p)/p in this class supplies
sufficiently dense intervals. Their separation lets us tune the number of
primes in each to force a carry simultaneously in all the corresponding bases.

This argument was developed independently. Prior work on the conjecture
includes Zedan Soorya's OEIS comment and laughingbear's Lean development
(https://github.com/google-deepmind/formal-conjectures/pull/8212).
-/

namespace CatalanPair

/- Kummer's count includes every prescribed interval of carry positions. -/
private lemma carry_interval {k p a b : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hc : ∀ j, a ≤ j → j < b → p^j ≤ 2*(k % p^j)) :
    b-a ≤ k.centralBinom.factorization p := by
  let B := Nat.log p (k+k) + b + 1
  have hB : Nat.log p (k+k) < B := by unfold B; omega
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hB, ← Nat.card_Ico]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by unfold B; omega⟩, ?_⟩
  simpa only [two_mul] using hc j hl hu

/- If a base power divides k+r, and r is small and positive, then
   the residue of k is at least half that base power. -/
private lemma high_residue {k r z : ℕ} (hr : 0 < r) (hz : 2*r ≤ z)
    (hd : z ∣ k+r) : z ≤ 2*(k%z) := by
  have hd' : z ∣ k%z + r := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd hd]
  have := Nat.le_of_dvd (by omega) hd'
  omega


/- For each p^e exactly dividing n, all 2e positions beginning at
   2n+2 give carries. The modulus has enough powers even for e=1. -/
private lemma n_sq_central {n m : ℕ} (hn : 0 < n)
    (hmod : n^(2*n+4) ∣ m+2*n+1) : n^2 ∣ (m+n).centralBinom := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hn.ne')
    (Nat.centralBinom_ne_zero _), Nat.factorization_pow]
  intro p
  rw [Finsupp.smul_apply, smul_eq_mul]
  by_cases he : n.factorization p = 0
  · simp [he]
  have hpf : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact he
  have hp := Nat.prime_of_mem_primeFactors hpf
  let e := n.factorization p
  have he1 : 1 ≤ e := Nat.pos_of_ne_zero he
  have hpe : p^e ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  have hmod' : p^(e*(2*n+4)) ∣ (m+n)+(n+1) := by
    rw [pow_mul, show (m+n)+(n+1)=m+2*n+1 by omega]
    exact (pow_dvd_pow_of_dvd hpe _).trans hmod
  have cap : 2*n+2+2*e ≤ e*(2*n+4) := by
    have := Nat.mul_le_mul_right (2*n+2) he1
    nlinarith
  have hcarry : ∀ j, 2*n+2 ≤ j → j < 2*n+2+2*e → p^j ≤ 2*((m+n)%p^j) := by
    intro j hj hu
    exact high_residue (Nat.succ_pos n)
      (le_trans (by omega : 2*(n+1) ≤ j) (Nat.lt_pow_self hp.one_lt).le)
      ((Nat.pow_dvd_pow _ (le_trans hu.le cap)).trans hmod')
  simpa only [Nat.add_sub_cancel_left] using carry_interval hp (by omega) hcarry

/- The squarefree cofactor needs only one position for each prime. -/
private lemma m_central {n m : ℕ} (hm : 0 < m) (hsq : Squarefree m)
    (hcarry : ∀ p ∈ m.primeFactors, ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*((m+n)%p^j)) :
    m ∣ (m+n).centralBinom := by
  apply (Nat.factorization_le_iff_dvd hm.ne' (Nat.centralBinom_ne_zero _)).mp
  intro p
  by_cases he : m.factorization p = 0
  · simp [he]
  have hpf : p ∈ m.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact he
  obtain ⟨j,hj,hc⟩ := hcarry p hpf
  refine (hsq.natFactorization_le_one p).trans ?_
  have hk := carry_interval (k:=m+n) (b:=j+1) (Nat.prime_of_mem_primeFactors hpf) hj
    (by
      intro i hl hu
      rw [show i=j by omega]
      exact hc)
  simpa using hk



/-- Sufficient conditions for the desired divisibility. -/
theorem carries (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hsq : Squarefree m)
    (hmod : n^(2*n+4) ∣ m+2*n+1)
    (hlarge : ∀ p ∈ m.primeFactors, n+1 < p)
    (hcarry : ∀ p ∈ m.primeFactors, ∃ j : ℕ, 0 < j ∧ p^j ≤ 2*((m+n)%p^j)) :
    m.Coprime n ∧ m*n ∣ catalan (m+n) := by
  have hcop : m.Coprime n := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpn
    have := hlarge p (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩)
    have := Nat.le_of_dvd hn hpn
    omega
  have hcop' : m.Coprime (m+n+1) := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpk
    have hpn : p ∣ n+1 := (Nat.dvd_add_iff_right hpm).mpr (by rwa [← add_assoc])
    exact (Nat.not_le_of_gt (hlarge p (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm.ne'⟩)))
      (Nat.le_of_dvd (Nat.succ_pos _) hpn)
  refine ⟨hcop, hcop.mul_dvd_of_dvd_of_dvd ?_ ?_⟩
  · apply hcop'.dvd_of_dvd_mul_left
    rw [succ_mul_catalan_eq_centralBinom]
    exact m_central hm hsq hcarry
  · -- Subtract the two multiples of n² to cancel the Catalan denominator.
    have hd : n^2 ∣ m+2*n+1 := (Nat.pow_dvd_pow n (by omega : 2 ≤ 2*n+4)).trans hmod
    have hbin := n_sq_central hn hmod
    rw [← succ_mul_catalan_eq_centralBinom] at hbin
    have he : n^2 ∣ n * catalan (m+n) := by
      apply (Nat.dvd_add_iff_right hbin).mpr
      rw [← add_mul, show (m+n+1)+n=m+2*n+1 by omega]
      exact dvd_mul_of_dvd_left hd _
    rw [sq] at he
    exact Nat.dvd_of_mul_dvd_mul_left hn he

end CatalanPair

noncomputable section
namespace CatalanPair
open Finset Filter ArithmeticFunction ArithmeticFunction.vonMangoldt

private def apWeight {N : ℕ} (a : ZMod N) (p : ℕ) : ℝ :=
  (if p.Prime then residueClass a p else 0) / p

private lemma apWeight_nonneg {N : ℕ} (a : ZMod N) (p : ℕ) : 0 ≤ apWeight a p := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  split_ifs
  · exact residueClass_nonneg a p
  · exact le_rfl

private def apBlock {N : ℕ} (a : ZMod N) (t : ℕ) : ℝ :=
  ∑ p ∈ Ico (t^16) ((t+1)^16), apWeight a p

private lemma apBlock_nonneg {N : ℕ} (a : ZMod N) (t : ℕ) : 0 ≤ apBlock a t :=
  sum_nonneg (fun p _ => apWeight_nonneg a p)

private lemma apBlock_small {N : ℕ} (a : ZMod N) {t : ℕ} (ht : 0 < t)
    (h : ((Ico (t^16) ((t+1)^16)).filter
      (fun p : ℕ => p.Prime ∧ (p : ZMod N) = a)).card ≤ t^13) :
    apBlock a t ≤ 16 * (1 / (t:ℝ)^2) := by
  let s := (Ico (t^16) ((t+1)^16)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod N) = a)
  have hs : apBlock a t = ∑ p ∈ s, apWeight a p := by
    symm
    apply sum_subset (filter_subset _ _)
    intro p hp hnp
    by_cases hpr : p.Prime
    · have hne : (p : ZMod N) ≠ a := fun e => hnp (mem_filter.mpr ⟨hp,hpr,e⟩)
      have hzero : residueClass a p = 0 :=
        Set.indicator_of_notMem (s := {n : ℕ | (n : ZMod N) = a}) hne _
      rw [apWeight, if_pos hpr, hzero, zero_div]
    · rw [apWeight, if_neg hpr, zero_div]
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have hw (p : ℕ) (hp : p ∈ s) : apWeight a p ≤ 16*(t:ℝ) / (t:ℝ)^16 := by
    obtain ⟨hI, hpr, _⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
    rw [apWeight, if_pos hpr]
    apply div_le_div₀ (by positivity) _ (by positivity) (by exact_mod_cast hlo)
    calc
      _ ≤ Real.log (p:ℝ) := (residueClass_le a p).trans vonMangoldt_le_log
      _ ≤ Real.log (((t:ℝ)+1)^16) := Real.log_le_log (by exact_mod_cast hpr.pos)
        (by exact_mod_cast hhi.le)
      _ ≤ 16 * (t:ℝ) := by
        rw [Real.log_pow, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left (by
          simpa using Real.log_le_sub_one_of_pos (show 0 < (t:ℝ)+1 by positivity))
          (by norm_num)
  calc
    _ = ∑ p ∈ s, apWeight a p := hs
    _ ≤ s.card • (16*(t:ℝ) / (t:ℝ)^16) := sum_le_card_nsmul _ _ _ hw
    _ ≤ (t:ℝ)^13 * (16*t / (t:ℝ)^16) := by
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
    _ = _ := by field_simp

private lemma apBlock_sum {N : ℕ} (a : ZMod N) (u : ℕ) :
    ∑ t ∈ range u, apBlock a t = ∑ p ∈ range (u^16), apWeight a p := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [sum_range_succ, ih, apBlock]
    exact sum_range_add_sum_Ico _ (Nat.pow_le_pow_left (Nat.le_succ u) _)

/-- Divergence of the weighted prime sum gives dense blocks in any invertible class. -/
theorem many_primes {N : ℕ} [NeZero N] (a : ZMod N) (ha : IsUnit a) (B : ℕ) :
    ∃ t : ℕ, B ≤ t ∧
      t^13 ≤ ((Finset.Ico (t^16) ((t+1)^16)).filter
        (fun p : ℕ => p.Prime ∧ (p : ZMod N) = a)).card := by
  by_contra! hs
  have hb : Summable (apBlock a) := by
    have h₂ := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left 16
    apply Summable.of_norm_bounded_eventually_nat h₂
    filter_upwards [eventually_ge_atTop B, eventually_ge_atTop 1] with t ht ht'
    rw [Real.norm_eq_abs, abs_of_nonneg (apBlock_nonneg a t)]
    exact apBlock_small a ht' (hs t ht).le
  apply not_summable_residueClass_prime_div ha
  apply summable_of_sum_range_le (c := ∑' t, apBlock a t) (apWeight_nonneg a)
  intro n
  calc
    _ ≤ ∑ p ∈ range (n^16), apWeight a p :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_self_pow (by decide) n))
        (fun p _ _ => apWeight_nonneg a p)
    _ = ∑ t ∈ range n, apBlock a t := (apBlock_sum a n).symm
    _ ≤ _ := hb.sum_le_tsum _ (fun t _ => apBlock_nonneg a t)

end CatalanPair
end

namespace CatalanPair

/-- Two tight clusters with many elements and substantial separation. -/
theorem clusters (t : ℕ) (ht : 100 ≤ t) (S : Finset ℕ)
    (hs : ∀ p ∈ S, t^16 ≤ p ∧ p < (t+1)^16)
    (hu : (t+1)^16 ≤ 2*t^16)
    (hcount : t^13 ≤ S.card) :
    ∃ (x y : ℕ) (A B : Finset ℕ), A ⊆ S ∧ B ⊆ S ∧
      t^16 ≤ x ∧ y < (t+1)^16 ∧ t^13 ≤ 4*(y-x) ∧
      t^4 ≤ A.card ∧ t^4 ≤ B.card ∧
      (∀ p ∈ A, x ≤ p ∧ p ≤ x+t^8) ∧ (∀ p ∈ B, y ≤ p ∧ p ≤ y+t^8) := by
  classical
  have ht0 : 0 < t := by omega
  have hw : 0 < t^8 := pow_pos ht0 _
  let f (p : ℕ) := p / t^8
  let bin (p : ℕ) := S.filter (fun q => f q = f p)
  let dense (p : ℕ) := t^4 ≤ (bin p).card
  let T := S.filter dense
  let U := S.filter (fun p => ¬dense p)
  -- The sparse bins together contain at most 2 t^12 elements.
  have hU : U.card ≤ 2*t^12 := by
    have hsmall : U.card ≤ t^4 * (U.image f).card := by
      apply Finset.card_le_mul_card_image
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      have hlt : (bin p).card < t^4 := lt_of_not_ge (Finset.mem_filter.mp hp).2
      apply le_trans _ hlt.le
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, he⟩
    have hr : U.image f ⊆ Finset.range (2*t^8) := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      have hupper := (hs p (Finset.mem_filter.mp hp).1).2.trans_le hu
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hw).mpr
      rwa [show 2*t^8*t^8 = 2*t^16 by ring]
    have hcard := Finset.card_le_card hr
    rw [Finset.card_range] at hcard
    exact hsmall.trans ((Nat.mul_le_mul_left _ hcard).trans (by apply le_of_eq; ring))
  have htotal : T.card + U.card = S.card := Finset.card_filter_add_card_filter_not dense
  have hlarge : 100*t^12 ≤ t^13 := by
    rw [show t^13 = t * t^12 by ring]
    exact Nat.mul_le_mul_right _ ht
  have hwidth : t^8 ≤ t^12 := Nat.pow_le_pow_right ht0 (by decide)
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  -- Every bin is contained in an interval of width t^8 starting at its minimum.
  have close {u v : ℕ} (h : f u = f v) : u ≤ v + t^8 := by
    change u / t^8 = v / t^8 at h
    calc
      u = t^8 * (v / t^8) + u % t^8 := by rw [← h, Nat.div_add_mod]
      _ ≤ v + t^8 := Nat.add_le_add (by rw [mul_comm]; exact Nat.div_mul_le_self _ _)
        (Nat.mod_lt _ hw).le
  have choose (p : ℕ) (hp : p ∈ T) :
      ∃ x ∈ S, x ≤ p ∧ p ≤ x + t^8 ∧ t^4 ≤ (bin p).card ∧
        ∀ q ∈ bin p, x ≤ q ∧ q ≤ x + t^8 := by
    obtain ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
    have hpb : p ∈ bin p := Finset.mem_filter.mpr ⟨hpS, rfl⟩
    have hne : (bin p).Nonempty := ⟨p, hpb⟩
    let x := (bin p).min' hne
    have hx : x ∈ bin p := (bin p).min'_mem hne
    obtain ⟨hxS, he⟩ := Finset.mem_filter.mp hx
    refine ⟨x, hxS, (bin p).min'_le _ hpb, close he.symm, hpD, ?_⟩
    intro q hq
    exact ⟨(bin p).min'_le _ hq, close ((Finset.mem_filter.mp hq).2.trans he.symm)⟩
  -- Extreme surviving elements are separated by at least T.card - 1.
  let a := T.min' hT
  let b := T.max' hT
  have hspan : T.card ≤ b+1-a := by
    rw [← Nat.card_Icc]
    exact Finset.card_le_card fun p hp =>
      Finset.mem_Icc.mpr ⟨T.min'_le p hp, T.le_max' p hp⟩
  obtain ⟨x,hx,hxa,-,hA,hAx⟩ := choose a (T.min'_mem hT)
  obtain ⟨y,hy,-,hby,hB,hBy⟩ := choose b (T.max'_mem hT)
  exact ⟨x, y, bin a, bin b, Finset.filter_subset _ _, Finset.filter_subset _ _,
    (hs x hx).1, (hs y hy).2, by omega, hA, hB, hAx, hBy⟩

end CatalanPair

namespace CatalanPair

/-- Bound the accumulated error over a short block, by Bernoulli on
the reciprocal. -/
lemma small_power (z s : ℕ) (hz : 0 < z) (hs : 200*s ≤ z) :
    (((z:ℝ)+1)/z)^s ≤ 101/100 := by
  have hz' : (0:ℝ)<z := by exact_mod_cast hz
  let u := (z:ℝ)/(z+1)
  have hu : 0 < u := by unfold u; positivity
  have h := one_add_mul_le_pow (show -2 ≤ u-1 by linarith) s
  rw [add_sub_cancel] at h
  have he : (s:ℝ)*(u-1) = -(s:ℝ)/(z+1) := by
    dsimp only [u]
    field_simp
    ring
  rw [he] at h
  have hlo : -(1/200:ℝ) ≤ -(s:ℝ)/(z+1) := by
    rw [le_div_iff₀ (by positivity)]
    have h' : 200*(s:ℝ) ≤ z := by exact_mod_cast hs
    linarith
  rw [show ((z:ℝ)+1)/z = u⁻¹ by simp [u],inv_pow,inv_le_iff_one_le_mul₀ (pow_pos hu _)]
  linarith

lemma wide (t : ℕ) (ht : 3200 ≤ t) : (t+1)^16 ≤ 2*t^16 := by
  have h := small_power t 16 (by omega) (by omega)
  rw [div_pow,div_le_iff₀ (by positivity)] at h
  have h' : ((t:ℝ)+1)^16 ≤ 2*(t:ℝ)^16 := by
    linarith only [h,show 0 ≤ (t:ℝ)^16 by positivity]
  exact_mod_cast h'

lemma ratio_end {r : ℝ} {e E : ℕ} (hr : 1 < r) (hE : 0 < E)
    (he : r^e ≤ 8/5) (hb : r^E ≤ 101/100) : r^(e+E+1) ≤ 7/4 := by
  have h1 : r ≤ 101/100 := (le_self_pow₀ hr.le hE.ne').trans hb
  have h0 : 0 ≤ r := zero_le_one.trans hr.le
  rw [pow_succ,pow_add]
  calc
    r^e * r^E * r ≤ (8/5:ℝ) * (101/100) * (101/100) :=
      mul_le_mul (mul_le_mul he hb (pow_nonneg h0 _) (by norm_num)) h1 h0 (by norm_num)
    _ ≤ _ := by norm_num

lemma upper_ratio (x y t E : ℕ) (xt : 0 < t) (ht : 3200*E ≤ t)
    (hx : t^16 ≤ x) (hy : y < (t+1)^16) : ((y:ℝ)/x)^E ≤ 101/100 := by
  have h : (y:ℝ)/x ≤ (((t:ℝ)+1)/t)^16 := by
    rw [div_pow]
    have h1 : (y:ℝ) ≤ ((t:ℝ)+1)^16 := by exact_mod_cast hy.le
    have h2 : (t:ℝ)^16 ≤ x := by exact_mod_cast hx
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
  calc
    _ ≤ ((((t:ℝ)+1)/t)^16)^E := pow_le_pow_left₀ (by positivity) h E
    _ ≤ _ := by rw [← pow_mul]; exact small_power t _ xt (by omega)

set_option maxHeartbeats 500000 in
/-- Each very short bin has enough primes for a whole multiple of the
totient of the modulus. Choose the multiple by the ratio of the centers. -/
lemma choose_d (E t x y : ℕ) (hE : 0 < E) (ht : 3200*E ≤ t)
    (hx : t^16 ≤ x) (hy : y < (t+1)^16) (hgap : t^13 ≤ 4*(y-x)) :
    ∃ d : ℕ, E ∣ d ∧ 0 < d ∧ d+1 ≤ t^4 ∧
      (8/5:ℝ) ≤ ((y:ℝ)/x)^d ∧ ((y:ℝ)/x)^(d+1) ≤ 7/4 := by
  have ht' : 3200 ≤ t := by omega
  have xt : 0 < t := by omega
  have xx : 0 < x := lt_of_lt_of_le (by positivity) hx
  have xy : x < y := by
    have : 0 < t^13 := by positivity
    omega
  have xx' : (0:ℝ)<x := by exact_mod_cast xx
  let r := (y:ℝ)/x
  have hr : 1 < r := by rw [show r=(y:ℝ)/x from rfl,one_lt_div xx']; exact_mod_cast xy
  have hb : r^E ≤ 101/100 := upper_ratio _ _ _ _ xt ht hx hy
  have hbig : ∃ i : ℕ, 8/5 < r^(E*i) := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (8/5:ℝ) (one_lt_pow₀ hr hE.ne')
    exact ⟨i,by rwa [pow_mul]⟩
  let i := Nat.find hbig
  have hi : 8/5 < r^(E*i) := Nat.find_spec hbig
  have hi0 : 0 < i := by
    by_contra! h
    rw [show i=0 by omega,mul_zero,pow_zero] at hi
    norm_num at hi
  let e := E*(i-1)
  have he : r^e ≤ 8/5 := le_of_not_gt (Nat.find_min hbig (show i-1 < i by omega))
  have hg : e*(y-x) ≤ x := by
    have hn := one_add_mul_le_pow (show -2 ≤ r-1 by linarith only [hr]) e
    rw [add_sub_cancel] at hn
    have hh : (e:ℝ)*(r-1) ≤ 1 := by linarith only [he,hn]
    rw [show r-1 = ((y:ℝ)-x)/x by rw [sub_div,div_self xx'.ne'],← mul_div_assoc,
      div_le_iff₀ xx',one_mul] at hh
    exact_mod_cast (show (e:ℝ)*((y-x:ℕ):ℝ) ≤ x by rwa [Nat.cast_sub xy.le])
  have he' : e ≤ 8*t^3 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < t^13)
    calc
      e*t^13 ≤ e*(4*(y-x)) := Nat.mul_le_mul_left _ hgap
      _ = 4*(e*(y-x)) := by ring
      _ ≤ 4*(2*t^16) := Nat.mul_le_mul_left _ (hg.trans
        (xy.le.trans (hy.le.trans (wide t ht'))))
      _ = 8*t^3*t^13 := by ring
  have hd : E*i = e+E := by
    dsimp only [e]
    rw [← Nat.mul_succ,show (i-1).succ=i by omega]
  refine ⟨E*i,dvd_mul_right _ _,Nat.mul_pos hE hi0,?_,hi.le,?_⟩
  · have h1 : t ≤ t^3 := Nat.le_self_pow (by decide) _
    have h2 : 10*t^3 ≤ t^4 := by
      rw [show t^4=t*t^3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [hd]
    exact ratio_end hr hE he hb

end CatalanPair

namespace CatalanPair

lemma bin_error (t x s : ℕ) (ht : 3200 ≤ t) (hx : t^16 ≤ x) (hs : s ≤ 2*t^4) :
    100*(x+t^8)^s ≤ 101*x^s := by
  have ht' : 0 < t := by omega
  have h4 : 400 ≤ t^4 := by
    have h := Nat.le_self_pow (by decide : 4 ≠ 0) t
    omega
  have h8 : 200*s ≤ t^8 := by
    have h : 400*t^4 ≤ t^4*t^4 := Nat.mul_le_mul_right _ h4
    rw [← pow_add] at h
    norm_num at h
    omega
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have x0' : (0:ℝ)<x := by exact_mod_cast x0
  have hm : (t:ℝ)^8 * (t:ℝ)^8 ≤ (x:ℝ) := by
    rw [← pow_add]
    norm_num
    exact_mod_cast hx
  have h : ((x:ℝ)+t^8)/x ≤ ((t^8:ℕ)+1:ℝ)/(t^8:ℕ) := by
    rw [div_le_div_iff₀ x0' (by positivity)]
    push_cast
    linarith only [hm]
  have he := (pow_le_pow_left₀ (by positivity) h s).trans (small_power _ s (by positivity) h8)
  rw [div_pow,div_le_div_iff₀ (by positivity) (by norm_num)] at he
  rw [mul_comm 100]
  exact_mod_cast he

lemma ratio_nat (d x y : ℕ) (hx : 0 < x) (hxy : x ≤ y)
    (hlo : 8/5 ≤ ((y:ℝ)/x)^d) (hhi : ((y:ℝ)/x)^(d+1) ≤ 7/4) :
    8*x^d ≤ 5*y^d ∧ 4*y^(d+1) ≤ 7*x^(d+1) ∧
    8*x^(d+1) ≤ 5*y^(d+1) ∧ 4*y^d ≤ 7*x^d := by
  have hx' : (0:ℝ)<x := by exact_mod_cast hx
  have hr : 1 ≤ (y:ℝ)/x := (one_le_div hx').mpr (by exact_mod_cast hxy)
  have hh := pow_le_pow_right₀ hr (Nat.le_succ d)
  have hlo' := hlo.trans hh
  have hhi' := hh.trans hhi
  rw [div_pow,div_le_div_iff₀ (by norm_num) (by positivity),mul_comm _ (5:ℝ)] at hlo hlo'
  rw [div_pow,div_le_div_iff₀ (by positivity) (by norm_num),mul_comm _ (4:ℝ)] at hhi hhi'
  exact_mod_cast And.intro hlo (And.intro hhi (And.intro hlo' hhi'))

lemma bin_prod (t x d : ℕ) (ht : 3200 ≤ t) (hx : t^16 ≤ x) (hd : d ≤ t^4)
    (A : Finset ℕ) (hA : A.card=d) (ha : ∀ p ∈ A, x ≤ p ∧ p ≤ x+t^8) :
    x^d ≤ ∏ p ∈ A,p ∧ 100*(∏ p ∈ A,p) ≤ 101*x^d := by
  constructor
  · rw [← hA,← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (ha p hp).1
  · apply le_trans _ (bin_error t x d ht hx (by omega))
    apply Nat.mul_le_mul_left
    rw [← hA,← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (ha p hp).2

end CatalanPair

namespace CatalanPair

lemma carry_of_bounds (P k : ℕ) (h : P ≤ 2*k ∧ 2*k < 2*P ∨
    3*P ≤ 2*k ∧ 2*k < 4*P) : P ≤ 2*(k%P) := by
  rcases h with h|h
  · rw [Nat.mod_eq_of_lt (by omega : k<P)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : P ≤ k),Nat.mod_eq_of_lt (by omega : k-P<P)]
    omega

lemma center_bounds (x y d : ℕ) (hx : 0 < x) (hxy : x ≤ y)
    (hlo : 8/5 ≤ ((y:ℝ)/x)^d) (hhi : ((y:ℝ)/x)^(d+1) ≤ 7/4) :
    let s := 2*d+1
    let T := x^d*y^(d+1)
    8*x^s ≤ 5*T ∧ 4*T ≤ 7*x^s ∧ 8*T ≤ 5*y^s ∧ 4*y^s ≤ 7*T := by
  obtain ⟨h1,h2,h3,h4⟩ := ratio_nat d x y hx hxy hlo hhi
  dsimp only
  rw [show 2*d+1=d+(d+1) by omega,pow_add x d (d+1),pow_add y d (d+1)]
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith only [Nat.mul_le_mul_left (x^d) h3]
  · nlinarith only [Nat.mul_le_mul_left (x^d) h2]
  · nlinarith only [Nat.mul_le_mul_right (y^(d+1)) h1]
  · nlinarith only [Nat.mul_le_mul_right (y^(d+1)) h4]

/-- Every selected prime has a carry at the same position, one for
which the two groups give distinct integral parts of the quotient. -/
theorem cluster_carries (n t x y d : ℕ) (ht : 3200 ≤ t) (hn : 10*n ≤ t)
    (hx : t^16 ≤ x) (hxy : x ≤ y) (hd : d+1 ≤ t^4)
    (hlo : 8/5 ≤ ((y:ℝ)/x)^d) (hhi : ((y:ℝ)/x)^(d+1) ≤ 7/4)
    (A B : Finset ℕ) (ha : A.card=d) (hb : B.card=d+1)
    (hA : ∀ p ∈ A, x ≤ p ∧ p ≤ x+t^8)
    (hB : ∀ p ∈ B, y ≤ p ∧ p ≤ y+t^8)
    (p : ℕ) (hp : p ∈ A ∪ B) :
    p^(2*d+1) ≤ 2*((((∏ q ∈ A,q)*(∏ q ∈ B,q))+n)%p^(2*d+1)) := by
  let s := 2*d+1
  let T := x^d*y^(d+1)
  let m := (∏ q ∈ A,q)*(∏ q ∈ B,q)
  have hs : s ≤ 2*t^4 := by dsimp only [s]; omega
  have xt : t ≤ x := (Nat.le_self_pow (by decide : 16 ≠ 0) _).trans hx
  have hy := hx.trans hxy
  obtain ⟨al,au⟩ := bin_prod t x d ht hx (by omega) A ha hA
  obtain ⟨bl,bu⟩ := bin_prod t y (d+1) ht hy hd B hb hB
  have hlow : T ≤ m := Nat.mul_le_mul al bl
  have hupp : 20*m ≤ 21*T := by
    have h := Nat.mul_le_mul au bu
    rw [mul_mul_mul_comm 100,mul_mul_mul_comm 101] at h
    change 10000*m ≤ 10201*T at h
    omega
  obtain ⟨lx,ux,ly,uy⟩ : 8*x^s ≤ 5*T ∧ 4*T ≤ 7*x^s ∧
      8*T ≤ 5*y^s ∧ 4*y^s ≤ 7*T := center_bounds x y d (by omega) hxy hlo hhi
  apply carry_of_bounds
  have hxs := (Nat.le_self_pow (by dsimp only [s]; omega : s ≠ 0) x)
  have hys := (Nat.le_self_pow (by dsimp only [s]; omega : s ≠ 0) y)
  rcases Finset.mem_union.mp hp with hp|hp
  · obtain ⟨hl,hu⟩ := hA p hp
    have h1 := Nat.pow_le_pow_left hl s
    have h2 := (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hu s)).trans (bin_error t x s ht hx hs)
    change _ ∨ 3*p^s ≤ 2*(m+n) ∧ 2*(m+n)<4*p^s
    right
    omega
  · obtain ⟨hl,hu⟩ := hB p hp
    have h1 := Nat.pow_le_pow_left hl s
    have h2 := (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hu s)).trans (bin_error t y s ht hy hs)
    change p^s ≤ 2*(m+n) ∧ 2*(m+n)<2*p^s ∨ _
    left
    omega

end CatalanPair

namespace CatalanPair

variable {n N : ℕ}

lemma residue_unit (n : ℕ) :
    IsUnit (-((2*n+1:ℕ):ZMod (n^(2*n+4)))) := by
  apply IsUnit.neg
  rw [ZMod.isUnit_iff_coprime,Nat.coprime_pow_right_iff (by omega),
    add_comm,Nat.coprime_add_mul_right_left]
  exact Nat.coprime_one_left _

lemma product_residue {a : ZMod N} (ha : IsUnit a)
    (U : Finset ℕ) (hu : ∀ p ∈ U, (p : ZMod N) = a)
    (d : ℕ) (hd : N.totient ∣ d) (hcard : U.card=2*d+1) :
    ((∏ p ∈ U,p : ℕ) : ZMod N) = a := by
  have hv : a^N.totient=1 := by
    obtain ⟨v,hv⟩ := ha
    rw [← hv,← Units.val_pow_eq_pow_val,ZMod.pow_totient,Units.val_one]
  obtain ⟨e,he⟩ := hd
  rw [Nat.cast_prod,Finset.prod_congr rfl (g := fun _ => a) hu,
    Finset.prod_const,hcard,pow_succ,pow_mul',he,pow_mul,hv,one_pow,one_pow,one_mul]

lemma product_squarefree (U : Finset ℕ) (hu : ∀ p ∈ U, Nat.Prime p) :
    Squarefree (∏ p ∈ U,p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (hu p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hu p hp) (hu q hq)).mpr hpq)

lemma bins_separate (t x y : ℕ) (ht : 100 ≤ t) (hgap : t^13 ≤ 4*(y-x)) :
    x+t^8 < y := by
  have h0 : 0 < t := by omega
  have h1 : 4 < t^5 :=
    lt_of_lt_of_le (by omega : 4<t) (Nat.le_self_pow (by decide) _)
  have h2 := Nat.mul_lt_mul_of_pos_left h1 (by positivity : 0 < t^8)
  rw [← pow_add] at h2
  norm_num at h2
  omega

end CatalanPair


namespace CatalanPair

theorem witness (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime n ∧ m*n ∣ catalan (m+n) := by
  let N := n^(2*n+4)
  let a := -((2*n+1:ℕ):ZMod N)
  have ha : IsUnit a := residue_unit n
  have hN : 0 < N := by dsimp [N]; positivity
  have : NeZero N := ⟨hN.ne'⟩
  let E := N.totient
  have hE : 0 < E := Nat.totient_pos.mpr hN
  obtain ⟨t,ht,hcount⟩ := many_primes a ha (3200*E + 10*n)
  let S := (Finset.Ico (t^16) ((t+1)^16)).filter fun p : ℕ => p.Prime ∧ (p : ZMod N) = a
  have hs (p : ℕ) (hp : p ∈ S) : t^16 ≤ p ∧ p < (t+1)^16 :=
    Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
  have ht' : 3200 ≤ t := by omega
  obtain ⟨x,y,A,B,hA,hB,hx,hy,hgap,hac,hbc,ha',hb'⟩ :=
    clusters t (by omega) S hs (wide t ht') hcount
  have hxy := bins_separate t x y (by omega) hgap
  obtain ⟨d,hdiv,_,hd,hlo,hhi⟩ := choose_d E t x y hE (by omega) hx hy hgap
  obtain ⟨A',haa,hca⟩ := Finset.exists_subset_card_eq (show d ≤ A.card by omega)
  obtain ⟨B',hbb,hcb⟩ := Finset.exists_subset_card_eq (hd.trans hbc)
  have hl (p : ℕ) (hp : p ∈ A') := ha' p (haa hp)
  have hr (p : ℕ) (hp : p ∈ B') := hb' p (hbb hp)
  have hdis : Disjoint A' B' := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have := (hl p hp).2
    have := (hr p hq).1
    omega
  let U := A' ∪ B'
  have hU : U ⊆ S := Finset.union_subset (haa.trans hA) (hbb.trans hB)
  have hpr (p : ℕ) (hp : p ∈ U) : p.Prime := (Finset.mem_filter.mp (hU hp)).2.1
  have hres (p : ℕ) (hp : p ∈ U) : (p : ZMod N)=a := (Finset.mem_filter.mp (hU hp)).2.2
  have hcard : U.card=2*d+1 := by rw [Finset.card_union_of_disjoint hdis,hca,hcb]; omega
  let m := ∏ p ∈ U,p
  have hm : 0 < m := Finset.prod_pos fun p hp => (hpr p hp).pos
  have hfac : m.primeFactors=U := Nat.primeFactors_prod hpr
  refine ⟨m,hm,carries n m hn hm (product_squarefree U hpr) ?_ ?_ ?_⟩
  · rw [Nat.add_assoc]
    change N ∣ m+(2*n+1)
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add]
    have hrm : (m : ZMod N)=a := product_residue ha U hres d hdiv hcard
    rw [hrm,show a = -((2*n+1:ℕ) : ZMod N) by rfl,neg_add_cancel]
  · intro p hp
    rw [hfac] at hp
    have := (hs p (hU hp)).1
    have := Nat.le_self_pow (by decide : 16 ≠ 0) t
    omega
  · intro p hp
    rw [hfac] at hp
    refine ⟨2*d+1,by omega,?_⟩
    dsimp only [m,U]
    rw [Finset.prod_union hdis]
    exact cluster_carries n t x y d ht' (by omega) hx (by omega) hd hlo hhi A' B'
      hca hcb hl hr p hp

end CatalanPair

namespace OpenProblemsAttempt

theorem solution (n : ℕ) (hn : 0 < n) : 0 < OeisA248123.a n := by
  obtain ⟨m,hm,hg,hd⟩ := CatalanPair.witness n hn
  have h : {m : ℕ | 0 < m ∧ Nat.gcd m n = 1 ∧ m*n ∣ catalan (m+n)}.Nonempty :=
    ⟨m,hm,hg.gcd_eq_one,hd⟩
  exact (Nat.sInf_mem h).1

end OpenProblemsAttempt
