import FormalConjectures.OEIS.«69004»

/-!
# A069004 and an elementary upper bound sieve

An earlier disproof by wiseguy325, Formal Conjectures PR 8674, uses a
Selberg sieve and lattice counts. See
https://github.com/google-deepmind/formal-conjectures/pull/8674 .

Here the centered local weights are orthogonal over their common period.
Two convolutions with the character modulo four give lower bounds for
the sieve denominator using only finite harmonic sums. We allow both the
desired multiplicative improvement and the lower cutoff to be arbitrary.
-/

namespace Twin

noncomputable section
open Finset

def modulus (U : Finset ℕ) := ∏ p ∈ U, p

def pool (T : Finset ℕ) (D : ℕ) := T.powerset.filter (fun U => modulus U ≤ D)

def g (p : ℕ) : ℝ := if p%4 = 1 then 2 / (p-2 : ℝ) else 1 / (p-1 : ℝ)

def G (T : Finset ℕ) (D : ℕ) : ℝ := ∑ U ∈ pool T D, ∏ p ∈ U, g p

def weight (n p s : ℕ) : ℝ := if p ∣ n^2+s^2 then -1 else g p

def W (n : ℕ) (U : Finset ℕ) (s : ℕ) : ℝ := ∏ p ∈ U, weight n p s

def Good (n p : ℕ) : Prop :=
  p.Prime ∧ (p%4 = 1 ↔ ¬p ∣ n)

structure Local (n p : ℕ) : Prop where
  prime : p.Prime
  bound : ∀ s, |weight n p s| ≤ 1
  avg : ∑ s ∈ range p, weight n p s = 0
  second : ∑ s ∈ range p, weight n p s * weight n p s = p * g p

end
end Twin

namespace Twin
noncomputable section
open Finset

/- The roots in a complete period are represented by the two signs of x.
   These are allowed to coincide, as they do for x = 0. -/
private lemma roots_pair {n p : ℕ} [Fact p.Prime] (x : ZMod p)
    (hx : x^2 = -(n:ZMod p)^2) :
    ((range p).filter (fun s => p ∣ n^2+s^2)) = {x.val, (-x).val} := by
  have he (s : ℕ) : p ∣ n^2+s^2 ↔ (s:ZMod p) = x ∨ (s:ZMod p) = -x := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow,
      add_comm, add_eq_zero_iff_eq_neg, ← hx, sq_eq_sq_iff_eq_or_eq_neg]
  ext s
  rw [mem_filter, mem_range, he, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hs, heq | heq⟩
    · exact .inl ((ZMod.val_natCast_of_lt hs).symm.trans (congrArg ZMod.val heq))
    · exact .inr ((ZMod.val_natCast_of_lt hs).symm.trans (congrArg ZMod.val heq))
  · rintro (rfl | rfl)
    · exact ⟨x.val_lt, .inl (ZMod.natCast_zmod_val _)⟩
    · exact ⟨(-x).val_lt, .inr (ZMod.natCast_zmod_val _)⟩

private lemma root_count (n p : ℕ) (hp : Good n p) :
    ((range p).filter (fun s => p ∣ n^2+s^2)).card = if p%4=1 then 2 else 1 := by
  have : Fact p.Prime := ⟨hp.1⟩
  by_cases hs : p%4=1
  · have hp5 : 5 ≤ p := by have := hp.1.two_le; omega
    have h2 : (2:ZMod p) ≠ 0 := by
      rw [← Nat.cast_two, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have hn : (n:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp (hp.2.mp hs)
    obtain ⟨w,hw⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
    let x := (n:ZMod p)*w
    have hx : x^2 = -(n:ZMod p)^2 := by
      rw [show x = (n:ZMod p)*w from rfl, mul_pow, sq w, ← hw, mul_neg_one]
    have hne : x.val ≠ (-x).val := by
      intro h
      have hneg : x = -x := by
        simpa only [ZMod.natCast_zmod_val] using congrArg (fun t : ℕ => (t:ZMod p)) h
      have hz : (2:ZMod p)*x = 0 := by rw [two_mul, ← sub_neg_eq_add, ← hneg, sub_self]
      have hx0 := (mul_eq_zero.mp hz).resolve_left h2
      rw [hx0] at hx
      simp [hn] at hx
    rw [roots_pair x hx, if_pos hs, card_insert_of_notMem (by simpa using hne), card_singleton]
  · have hn : (n:ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (by_contra fun h => hs (hp.2.mpr h))
    rw [roots_pair (0:ZMod p) (by simp [hn]), if_neg hs]
    simp

/-- A root has weight −1. The other weight is chosen to center the sum,
    and then the second moment follows from a quadratic identity. -/
theorem weight_local (n p : ℕ) (hp : Good n p) : Local n p := by
  let r : ℝ := if p%4=1 then 2 else 1
  have hg : g p = r / ((p:ℝ)-r) := by unfold g r; split <;> rfl
  have hr : 0 < r ∧ 2*r ≤ (p:ℝ) := by
    have h2 := hp.1.two_le
    unfold r
    split
    · exact ⟨by norm_num, by exact_mod_cast (by omega : 2*2 ≤ p)⟩
    · exact ⟨by norm_num, by exact_mod_cast (by omega : 2*1 ≤ p)⟩
  have hden : 0 < (p:ℝ)-r := by linarith
  have hb (s : ℕ) : |weight n p s| ≤ 1 := by
    unfold weight
    split
    · simp
    · rw [hg, abs_of_pos (div_pos hr.1 hden), div_le_one hden]
      linarith
  have hsum : ∑ s ∈ range p, weight n p s = 0 := by
    have hcard : (((range p).filter (fun s => p ∣ n^2+s^2)).card : ℝ) = r := by
      rw [root_count n p hp]
      unfold r
      split <;> norm_num
    have hw (s : ℕ) :
        weight n p s = g p - if p ∣ n^2+s^2 then 1+g p else 0 := by
      unfold weight
      split <;> ring
    simp_rw [hw]
    rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_range,
      nsmul_eq_mul, nsmul_eq_mul, hcard, hg]
    field_simp
    ring
  refine ⟨hp.1, hb, hsum, ?_⟩
  have hw (s : ℕ) :
      weight n p s * weight n p s = (g p-1)*weight n p s + g p := by
    unfold weight
    split <;> ring
  simp_rw [hw]
  rw [sum_add_distrib, ← mul_sum, hsum, mul_zero, zero_add, sum_const,
    card_range, nsmul_eq_mul]

end
end Twin

namespace Twin
noncomputable section
open Finset

/-- For coprime periods the sum over the joint period factors by CRT. -/
private theorem sum_pair_crt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b)
    (f g : ℕ → ℝ)
    (hf : ∀ x y, x ≡ y [MOD a] → f x = f y)
    (hg : ∀ x y, x ≡ y [MOD b] → g x = g y) :
    (∑ x ∈ range (a * b), f x * g x) = (∑ x ∈ range a, f x) * ∑ y ∈ range b, g y := by
  rw [sum_mul_sum, ← sum_product (range a) (range b) (fun ij => f ij.1 * g ij.2)]
  refine sum_bij (fun x _ => (x % a, x % b)) ?_ ?_ ?_ ?_
  · intro x _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x ha), mem_range.mpr (Nat.mod_lt x hb)⟩
  · intro x hx y hy e
    have hxy : x ≡ y [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    exact hxy.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  · rintro ⟨i, j⟩ hij
    obtain ⟨hi, hj⟩ := mem_product.mp hij
    let x := Nat.chineseRemainder hc i j
    refine ⟨x.val, mem_range.mpr (Nat.chineseRemainder_lt_mul hc i j ha.ne' hb.ne'), ?_⟩
    exact Prod.ext
      ((show x.val % a = i % a from x.property.1).trans (Nat.mod_eq_of_lt (mem_range.mp hi)))
      ((show x.val % b = j % b from x.property.2).trans (Nat.mod_eq_of_lt (mem_range.mp hj)))
  · intro x _
    exact congrArg₂ (· * ·) (hf x _ (Nat.mod_modEq x a).symm) (hg x _ (Nat.mod_modEq x b).symm)

/-- Apply the two-factor identity successively to a set of distinct primes. -/
private theorem sum_factor_crt (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p)
    (F : ℕ → ℕ → ℝ) (hF : ∀ p x y, x ≡ y [MOD p] → F p x = F p y) :
    (∑ x ∈ range (modulus T), ∏ p ∈ T, F p x) =
      ∏ p ∈ T, ∑ y ∈ range p, F p y := by
  induction T using Finset.induction_on with
  | empty => simp [modulus]
  | @insert p T hp ih =>
    have hpr := hT p (mem_insert_self p T)
    have hpr' : ∀ q ∈ T, Nat.Prime q := fun q hq => hT q (mem_insert_of_mem hq)
    have hc : p.Coprime (modulus T) := by
      unfold modulus
      refine Nat.coprime_prod_right_iff.mpr fun q hq => (Nat.coprime_primes hpr (hpr' q hq)).mpr ?_
      exact fun e => hp (e ▸ hq)
    have hm : 0 < modulus T := prod_pos fun q hq => (hpr' q hq).pos
    have he : modulus (insert p T) = p * modulus T := prod_insert hp
    simp only [he, prod_insert hp]
    rw [← ih hpr']
    refine sum_pair_crt hpr.pos hm hc (F p) (fun x => ∏ q ∈ T, F q x) (hF p) ?_
    intro x y h
    exact prod_congr rfl fun q hq => hF q x y (h.of_dvd (dvd_prod_of_mem (fun i => i) hq))

/-- Different products have a factor occurring just once, whose local mean vanishes.
For equal products every prime instead contributes its local second moment. -/
theorem orthogonal (n : ℕ) (U V : Finset ℕ)
    (hp : ∀ p ∈ U ∪ V, Local n p) :
    ∑ s ∈ range (modulus (U ∪ V)), W n U s * W n V s =
      (modulus (U ∪ V) : ℝ) * (if U = V then ∏ p ∈ U, g p else 0) := by
  let F (p s : ℕ) := (if p ∈ U then weight n p s else 1) *
    (if p ∈ V then weight n p s else 1)
  have hF : ∀ p x y, x ≡ y [MOD p] → F p x = F p y := by
    intro p x y h
    have he : weight n p x = weight n p y := by
      simp only [weight, ((h.pow 2).add_left (n ^ 2)).dvd_iff (dvd_refl p)]
    simp only [F, he]
  have hW (s : ℕ) : W n U s * W n V s = ∏ p ∈ U ∪ V, F p s := by
    simp only [F, W, prod_mul_distrib, ← prod_filter, filter_mem_eq_inter,
      inter_eq_right.mpr (subset_union_left (s₁ := U) (s₂ := V)),
      inter_eq_right.mpr (subset_union_right (s₁ := U) (s₂ := V))]
  simp_rw [hW]
  rw [sum_factor_crt _ (fun p h => (hp p h).prime) F hF]
  by_cases e : U = V
  · subst V
    rw [if_pos rfl, union_idempotent, modulus, Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun p h => ?_
    simpa only [F, if_pos h] using (hp p (mem_union_left _ h)).second
  · rw [if_neg e, mul_zero]
    by_cases hsub : U ⊆ V
    · obtain ⟨p, hv, hu⟩ := Finset.not_subset.mp (show ¬ V ⊆ U from
        fun h => e (Subset.antisymm hsub h))
      have h := mem_union_right U hv
      refine prod_eq_zero h ?_
      simpa only [F, if_neg hu, if_pos hv, one_mul] using (hp p h).avg
    · obtain ⟨p, hu, hv⟩ := Finset.not_subset.mp hsub
      have h := mem_union_left V hu
      refine prod_eq_zero h ?_
      simpa only [F, if_neg hv, if_pos hu, mul_one] using (hp p h).avg

end
end Twin

namespace Twin
noncomputable section
open Finset

private theorem pool_info {T U : Finset ℕ} {D : ℕ} (h : U ∈ pool T D) :
    U ⊆ T ∧ modulus U ≤ D := by
  simpa only [pool, mem_filter, mem_powerset] using h

private theorem prime_modulus_pos {n : ℕ} {U : Finset ℕ} (h : ∀ p ∈ U, Local n p) :
    0 < modulus U :=
  prod_pos fun p hp => (h p hp).prime.pos

/-- Distinct sets of primes give distinct positive products. -/
private theorem pool_size {n D : ℕ} {T : Finset ℕ} (hp : ∀ p ∈ T, Local n p) :
    (pool T D).card ≤ D := by
  have localU : ∀ U ∈ pool T D, ∀ p ∈ U, Local n p :=
    fun _ hU p h => hp p ((pool_info hU).1 h)
  have recov : ∀ U ∈ pool T D, (modulus U).primeFactors = U :=
    fun U hU => Nat.primeFactors_prod (fun p h => (localU U hU p h).prime)
  suffices (pool T D).card ≤ (Icc 1 D).card by simpa using this
  apply card_le_card_of_injOn modulus
  · intro U hU
    exact mem_Icc.mpr ⟨prime_modulus_pos (localU U hU), (pool_info hU).2⟩
  · intro U hU V hV e
    exact (recov U hU).symm.trans ((congrArg Nat.primeFactors e).trans (recov V hV))

private theorem period_bound {n D : ℕ} {T U V : Finset ℕ}
    (hp : ∀ p ∈ T, Local n p) (hU : U ∈ pool T D) (hV : V ∈ pool T D) :
    modulus (U ∪ V) ≤ D ^ 2 := by
  have hi : 0 < modulus (U ∩ V) :=
    prime_modulus_pos (fun p h => hp p ((pool_info hU).1 (mem_inter.mp h).1))
  calc
    modulus (U ∪ V) ≤ modulus (U ∪ V) * modulus (U ∩ V) :=
      le_mul_of_one_le_right (Nat.zero_le _) hi
    _ = modulus U * modulus V := prod_union_inter
    _ ≤ D ^ 2 := by rw [sq]; exact Nat.mul_le_mul (pool_info hU).2 (pool_info hV).2

private theorem periodic_weight {U S : Finset ℕ} (n s : ℕ) (h : U ⊆ S) :
    W n U (modulus S + s) = W n U s := by
  apply prod_congr rfl
  intro p hp
  have hd : p ∣ modulus S := dvd_prod_of_mem (fun p => p) (h hp)
  have hm : modulus S + s ≡ s [MOD p] := by
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hd).add_right s
  have he := ((hm.pow 2).add_left (n ^ 2)).dvd_iff (dvd_refl p)
  simp only [weight, he]

private theorem abs_weight_product {n : ℕ} {U : Finset ℕ} (h : ∀ p ∈ U, Local n p) (s : ℕ) :
    |W n U s| ≤ 1 := by
  rw [W, abs_prod]
  exact prod_le_one (fun _ _ => abs_nonneg _) (fun p hp => (h p hp).bound s)

/-- Complete periods give the exact mean. The remaining interval costs at most one period. -/
private theorem periodic_upper {P : ℕ} {f : ℕ → ℝ} {c : ℝ} (hP : 0 < P) (hc : 0 ≤ c)
    (hf : ∀ s, f s ≤ 1) (hper : ∀ s, f (P + s) = f s)
    (hme : ∑ s ∈ range P, f s = (P : ℝ) * c) (N : ℕ) :
    ∑ s ∈ range N, f s ≤ (N : ℝ) * c + P := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < P
    · calc
        _ ≤ ∑ _s ∈ range N, (1 : ℝ) := sum_le_sum fun s _ => hf s
        _ = (N : ℝ) := by simp
        _ ≤ (P : ℝ) := by exact_mod_cast h.le
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · have he : P ≤ N := le_of_not_gt h
      have hs := sum_range_add f P (N - P)
      rw [Nat.add_sub_of_le he, hme] at hs
      simp only [hper] at hs
      have hi := ih (N - P) (Nat.sub_lt (lt_of_lt_of_le hP he) hP)
      rw [Nat.cast_sub he] at hi
      rw [hs]
      linarith

private theorem pair_upper {n D : ℕ} {T U V : Finset ℕ}
    (hp : ∀ p ∈ T, Local n p) (hU : U ∈ pool T D) (hV : V ∈ pool T D) :
    ∑ s ∈ range n, W n U s * W n V s ≤
      (n : ℝ) * (if U = V then ∏ p ∈ U, g p else 0) + (D : ℝ) ^ 2 := by
  have hUV : ∀ p ∈ U ∪ V, Local n p :=
    fun p h => hp p (union_subset (pool_info hU).1 (pool_info hV).1 h)
  have hP := prime_modulus_pos hUV
  have he := orthogonal n U V hUV
  have hc : 0 ≤ (if U = V then ∏ p ∈ U, g p else 0) := by
    by_cases h : U = V
    · subst V
      apply nonneg_of_mul_nonneg_right _ (Nat.cast_pos.mpr hP : (0 : ℝ) < _)
      rw [← he]
      exact sum_nonneg fun s _ => mul_self_nonneg _
    · rw [if_neg h]
  have hb : ∀ s, W n U s * W n V s ≤ 1 := by
    intro s
    apply (le_abs_self _).trans
    rw [abs_mul]
    have hl := abs_weight_product (U := U) (fun p h => hp p ((pool_info hU).1 h)) s
    have hr := abs_weight_product (U := V) (fun p h => hp p ((pool_info hV).1 h)) s
    exact (mul_le_mul hl hr (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hper : ∀ s, W n U (modulus (U ∪ V) + s) * W n V (modulus (U ∪ V) + s) =
      W n U s * W n V s := by
    intro s
    rw [periodic_weight n s subset_union_left, periodic_weight n s subset_union_right]
  refine (periodic_upper (f := fun s => W n U s * W n V s) hP hc hb hper he n).trans ?_
  gcongr
  exact_mod_cast period_bound hp hU hV

/-- At an actual prime all factors in the amplifier take their nonexceptional value. -/
private theorem prime_amplifier {n D s : ℕ} {T : Finset ℕ}
    (hp : ∀ p ∈ T, Local n p) (hDn : D < n) (hs : (n ^ 2 + s ^ 2).Prime) :
    ∑ U ∈ pool T D, W n U s = G T D := by
  apply sum_congr rfl
  intro U hU
  apply prod_congr rfl
  intro p h
  have hpr := (hp p ((pool_info hU).1 h)).prime
  have hU0 : 0 < modulus U :=
    prime_modulus_pos (fun p h => hp p ((pool_info hU).1 h))
  have hlt : p < n ^ 2 + s ^ 2 := by
    calc
      p ≤ modulus U := Nat.le_of_dvd hU0 (dvd_prod_of_mem (fun p => p) h)
      _ ≤ D := (pool_info hU).2
      _ < n := hDn
      _ ≤ n ^ 2 := Nat.le_self_pow (by decide) n
      _ ≤ _ := Nat.le_add_right _ _
  have hd : ¬ p ∣ n ^ 2 + s ^ 2 :=
    fun hd => hlt.ne ((Nat.dvd_prime_two_le hs hpr.two_le).mp hd)
  exact if_neg hd

private theorem amplifier_lower {n D : ℕ} {T : Finset ℕ}
    (hp : ∀ p ∈ T, Local n p) (hDn : D < n) :
    (OeisA69004.a n : ℝ) * G T D ^ 2 ≤
      ∑ s ∈ range n, (∑ U ∈ pool T D, W n U s) ^ 2 := by
  rw [OeisA69004.a, Nat.cast_sum, sum_mul]
  calc
    _ ≤ ∑ s ∈ Ico 1 n, (∑ U ∈ pool T D, W n U s) ^ 2 := by
      apply sum_le_sum
      intro s _
      by_cases hs : (n ^ 2 + s ^ 2).Prime
      · rw [if_pos hs, Nat.cast_one, one_mul, prime_amplifier hp hDn hs]
      · rw [if_neg hs, Nat.cast_zero, zero_mul]
        exact sq_nonneg _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_range.mpr (mem_Ico.mp h).2) (fun _ _ _ => sq_nonneg _)

private theorem amplifier_upper {n D : ℕ} {T : Finset ℕ} (hp : ∀ p ∈ T, Local n p) :
    ∑ s ∈ range n, (∑ U ∈ pool T D, W n U s) ^ 2 ≤
      (n : ℝ) * G T D + (D : ℝ) ^ 4 := by
  calc
    _ = ∑ U ∈ pool T D, ∑ V ∈ pool T D, ∑ s ∈ range n, W n U s * W n V s := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ U ∈ pool T D, ∑ V ∈ pool T D,
        ((n : ℝ) * (if U = V then ∏ p ∈ U, g p else 0) + (D : ℝ) ^ 2) :=
      sum_le_sum fun _ hU => sum_le_sum fun _ hV => pair_upper hp hU hV
    _ = ∑ U ∈ pool T D, ((n : ℝ) * (∏ p ∈ U, g p) +
        ((pool T D).card : ℝ) * (D : ℝ) ^ 2) := by
      apply sum_congr rfl
      intro U hU
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      simp [hU]
    _ = (n : ℝ) * G T D + ((pool T D).card : ℝ) ^ 2 * (D : ℝ) ^ 2 := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, G,
        sq ((pool T D).card : ℝ), mul_assoc]
    _ ≤ _ := by
      have hc : ((pool T D).card : ℝ) ≤ D := by exact_mod_cast pool_size (D := D) hp
      have he : ((pool T D).card : ℝ) ^ 2 * (D : ℝ) ^ 2 ≤
          (D : ℝ) ^ 2 * (D : ℝ) ^ 2 := by gcongr
      rw [show (D : ℝ) ^ 4 = (D : ℝ) ^ 2 * (D : ℝ) ^ 2 by ring]
      exact add_le_add_right he _

theorem sieve_bound (n D : ℕ) (T : Finset ℕ) (hD : 1 ≤ D) (hDn : D < n)
    (hp : ∀ p ∈ T, Local n p) (hG : 1 ≤ G T D) :
    (OeisA69004.a n : ℝ) * G T D ≤ (n : ℝ) + 2 * (D : ℝ) ^ 4 := by
  have hG0 : 0 < G T D := lt_of_lt_of_le zero_lt_one hG
  have hD0 : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  apply le_of_mul_le_mul_right _ hG0
  rw [mul_assoc, ← sq]
  refine (amplifier_lower hp hDn).trans ((amplifier_upper (D := D) hp).trans ?_)
  rw [add_mul]
  have he := mul_le_mul_of_nonneg_left hG (pow_nonneg hD0.le 4)
  linarith only [he, pow_nonneg hD0.le 4]

end
end Twin

namespace Twin
noncomputable section
open Finset ArithmeticFunction

def chi : ArithmeticFunction ℝ :=
  ⟨fun n => if n%4 = 1 then 1 else if n%4 = 3 then -1 else 0, rfl⟩

lemma chi_apply (n : ℕ) : chi n = if n%4 = 1 then 1 else if n%4 = 3 then -1 else 0 := rfl

lemma chi_mul (a b : ℕ) : chi (a*b) = chi a * chi b := by
  rw [chi_apply, chi_apply, chi_apply, Nat.mul_mod]
  have ha : a%4 < 4 := Nat.mod_lt _ (by decide)
  have hb : b%4 < 4 := Nat.mod_lt _ (by decide)
  generalize a%4 = x at *
  generalize b%4 = y at *
  interval_cases x <;> interval_cases y <;> norm_num

lemma chi_mult : chi.IsMultiplicative := ⟨by norm_num [chi_apply], fun _ => chi_mul _ _⟩

lemma chi_pow (a k : ℕ) : chi (a^k) = chi a ^ k := by
  induction k with
  | zero => simp [chi_mult.map_one]
  | succ k ih => rw [pow_succ,chi_mul,ih,pow_succ]

def z : ArithmeticFunction ℝ := (ArithmeticFunction.zeta : ArithmeticFunction ℕ)
def A := z * chi
def B := prodPrimeFactors (fun p => 1-chi p)

lemma z_mult : z.IsMultiplicative := isMultiplicative_zeta.natCast

lemma zval {m : ℕ} (hm : m ≠ 0) : z m = 1 := by
  rw [z, natCoe_apply, zeta_apply_ne hm, Nat.cast_one]

lemma A_mult : A.IsMultiplicative := z_mult.mul chi_mult
lemma B_mult : B.IsMultiplicative := IsMultiplicative.prodPrimeFactors _

lemma A_succ (p k : ℕ) (hp : p.Prime) : A (p^(k+1)) = 1 + chi p * A (p^k) := by
  unfold A z
  rw [coe_zeta_mul_apply, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp,
    Nat.sum_divisors_prime_pow hp, sum_range_succ', pow_zero, chi_mult.map_one, add_comm,
    mul_sum]
  simp_rw [pow_succ', chi_mul]

lemma A_bound (p k : ℕ) (hp : p.Prime) : 0 ≤ A (p^k) ∧ A (p^k) ≤ k+1 ∧
    (p%4 ≠ 1 → A (p^k) ≤ 1) := by
  induction k with
  | zero => simp [A_mult.map_one]
  | succ k ih =>
    rw [A_succ _ _ hp,chi_apply,Nat.cast_succ]
    split_ifs with h1 h2
    · simp [h1]; constructor <;> linarith [ih.1,ih.2.1]
    · have hh := ih.2.2 h1
      constructor
      · linarith
      constructor
      · linarith [ih.1]
      · intro _
        linarith [ih.1]
    · simp; positivity

lemma A_nonneg (n : ℕ) : 0 ≤ A n := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p k hp
    exact (A_bound p k hp).1
  · intro x y hx hy hxy ihx ihy
    rw [A_mult.map_mul_of_coprime hxy]
    exact mul_nonneg ihx ihy

lemma B_nonneg (n : ℕ) : 0 ≤ B n := by
  by_cases h : n = 0
  · simp [h]
  rw [B,prodPrimeFactors_apply h]
  exact prod_nonneg fun p _ => by rw [chi_apply]; split_ifs <;> norm_num

lemma B_succ (p k : ℕ) (hp : p.Prime) : B (p^(k+1)) = 1-chi p := by
  rw [B,prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp, prod_singleton]

lemma B_mul_chi : B * chi = z := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (B_mult.mul chi_mult) _ z_mult).mpr
  intro p k hp
  rw [zval (pow_ne_zero _ hp.ne_zero)]
  induction k with
  | zero => simp [(B_mult.mul chi_mult).map_one]
  | succ k ih =>
    rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun d e => B d * chi e),
      Nat.sum_divisors_prime_pow hp] at ih ⊢
    rw [sum_range_succ, Nat.div_self (pow_pos hp.pos _),chi_mult.map_one,mul_one,B_succ _ _ hp]
    have hh : (∑ i ∈ range (k+1), B (p^i) * chi (p^(k+1)/p^i)) = chi p * 1 := by
      rw [← ih,mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hd := Nat.pow_dvd_pow p (Nat.le_of_lt_succ (mem_range.mp hi))
      rw [pow_succ', Nat.mul_div_assoc _ hd, chi_mul]
      ring
    rw [hh]
    ring

end
end Twin

namespace Twin
noncomputable section
open Finset ArithmeticFunction

def H (f : ArithmeticFunction ℝ) (N : ℕ) := ∑ i ∈ Icc 1 N, f i / i

lemma H_z (N : ℕ) : H z N = harmonic N := by
  rw [H,harmonic_eq_sum_Icc,Rat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [zval (Nat.ne_of_gt (mem_Icc.mp hi).1),one_div,Rat.cast_inv,Rat.cast_natCast]

lemma H_conv (f h : ArithmeticFunction ℝ) (N : ℕ) :
    H (f * h) N = ∑ i ∈ Icc 1 N, f i / i * H h (N/i) := by
  simp only [H,mul_apply,sum_div,mul_sum]
  rw [sum_sigma' (σ:=fun _ => ℕ × ℕ) (Icc 1 N) (fun i => i.divisorsAntidiagonal)
      (fun i r => f r.1 * h r.2 / i),
    sum_sigma' (σ:=fun _ => ℕ) (Icc 1 N) (fun i => Icc 1 (N/i))
      (fun i r => f i / i * (h r / r))]
  refine sum_bij (fun r _ => ⟨r.2.1,r.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,x,y⟩ hi
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at hi ⊢
    obtain ⟨⟨hi,hN⟩,rfl,_⟩ := hi
    have hx : 0 < x := Nat.pos_of_ne_zero (left_ne_zero_of_mul (Nat.ne_of_gt hi))
    have hy : 0 < y := Nat.pos_of_ne_zero (right_ne_zero_of_mul (Nat.ne_of_gt hi))
    exact ⟨⟨hx,(Nat.le_mul_of_pos_right _ hy).trans hN⟩,hy,
      (Nat.le_div_iff_mul_le hx).mpr (by rw [mul_comm]; exact hN)⟩
  · rintro ⟨i,x,y⟩ hi ⟨j,w,v⟩ hj h
    simp only [mem_sigma,Nat.mem_divisorsAntidiagonal] at hi hj
    obtain ⟨_,rfl,_⟩ := hi
    obtain ⟨_,rfl,_⟩ := hj
    have he := congrArg (fun u : Σ _ : ℕ, ℕ => (u.1,u.2)) h
    change (x,y)=(w,v) at he
    cases he
    rfl
  · rintro ⟨x,y⟩ h
    simp only [mem_sigma,mem_Icc] at h
    refine ⟨⟨x*y,x,y⟩,?_,rfl⟩
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal]
    have hxy := Nat.mul_pos h.1.1 h.2.1
    have hx := (Nat.le_div_iff_mul_le h.1.1).mp h.2.2
    exact ⟨⟨hxy,by rwa [mul_comm]⟩,trivial,Nat.ne_of_gt hxy⟩
  · rintro ⟨i,x,y⟩ h
    rw [← (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp h).2).1]
    simp only [Nat.cast_mul, div_mul_div_comm]

lemma H_succ (f : ArithmeticFunction ℝ) (N : ℕ) :
    H f (N+1) = H f N + f (N+1) / (N+1 : ℕ) := by
  rw [H,H,sum_Icc_succ_top (by omega : 1 ≤ N+1)]

lemma chi_step (k : ℕ) :
    H chi (4*k+2) = H chi (4*k+1) ∧
    H chi (4*k+3) = H chi (4*k+1) - 1/(4*k+3 : ℕ) ∧
    H chi (4*k+4) = H chi (4*k+3) ∧
    H chi (4*(k+1)+1) = H chi (4*k+3) + 1/(4*k+5 : ℕ) := by
  have c2 : chi (4*k+2) = 0 := by rw [chi_apply]; split_ifs <;> first | omega | rfl
  have c3 : chi (4*k+3) = -1 := by rw [chi_apply]; split_ifs <;> first | omega | rfl
  have c4 : chi (4*k+4) = 0 := by rw [chi_apply]; split_ifs <;> first | omega | rfl
  have c5 : chi (4*k+5) = 1 := by rw [chi_apply]; split_ifs <;> first | omega | rfl
  have h2 : H chi (4*k+2) = H chi (4*k+1) := by rw [H_succ chi (4*k+1),c2,zero_div,add_zero]
  have h4 : H chi (4*k+4) = H chi (4*k+3) := by rw [H_succ chi (4*k+3),c4,zero_div,add_zero]
  refine ⟨h2,?_,h4,?_⟩
  · rw [H_succ chi (4*k+2), c3,h2,neg_div,sub_eq_add_neg]
  · rw [show 4*(k+1)+1 = 4*k+5 by omega, H_succ chi (4*k+4), c5,h4]

lemma chi_pairs (k : ℕ) : 1/2 ≤ H chi (4*k+3) ∧ H chi (4*k+1) ≤ 1 := by
  induction k with
  | zero =>
    rw [(chi_step 0).2.1]
    norm_num [H,chi_apply]
  | succ k ih =>
    have h1 : (1 : ℝ)/(4*k+5 : ℕ) ≤ 1/(4*k+3 : ℕ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 4*k+3 ≤ 4*k+5 by omega))
    have h2 : (1 : ℝ)/(4*(k+1)+3 : ℕ) ≤ 1/(4*k+5 : ℕ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show 4*k+5 ≤ 4*(k+1)+3 by omega))
    rw [(chi_step (k+1)).2.1, (chi_step k).2.2.2]
    constructor <;> linarith [ih.1,ih.2,(chi_step k).2.1]

lemma chi_bounds (m : ℕ) (hm : 0 < m) : 1/2 ≤ H chi m ∧ H chi m ≤ 1 := by
  let k := (m-1)/4
  obtain ⟨he,ht,hf,_⟩ := chi_step k
  obtain ⟨hl,hu⟩ := chi_pairs k
  have hp : 0 < (1:ℝ)/(4*k+3 : ℕ) := by positivity
  have h : m = 4*k+1 ∨ m = 4*k+2 ∨ m = 4*k+3 ∨ m = 4*k+4 := by unfold k; omega
  rcases h with h|h|h|h <;> rw [h] <;> constructor <;> linarith

lemma A_lower (N : ℕ) : (harmonic N : ℝ) / 2 ≤ H A N := by
  rw [← H_z,A,H_conv,H,sum_div]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_Icc.mp hi
  have hk := (chi_bounds (N/i) (Nat.div_pos hi'.2 hi'.1)).1
  rw [zval (Nat.ne_of_gt hi'.1), ← mul_one_div]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

lemma B_lower (N : ℕ) : (harmonic N : ℝ) ≤ H B N := by
  rw [← H_z,← B_mul_chi,H_conv]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_Icc.mp hi
  have hk := (chi_bounds (N/i) (Nat.div_pos hi'.2 hi'.1)).2
  exact mul_le_of_le_one_right (div_nonneg (B_nonneg i) (by positivity)) hk

end
end Twin

namespace Twin
noncomputable section
open Finset ArithmeticFunction

def box (T : Finset ℕ) (N : ℕ) := (Icc 1 N).filter (· ∈ Nat.factoredNumbers T)

lemma in_box (T : Finset ℕ) (N m : ℕ) :
    m ∈ box T N ↔ m ∈ Nat.factoredNumbers T ∧ m ≤ N := by
  simp only [box,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨Nat.one_le_iff_ne_zero.mpr h.1.1,h.2⟩,h.1⟩⟩

def F (f : ArithmeticFunction ℝ) (T : Finset ℕ) (N : ℕ) := ∑ i ∈ box T N, f i / i

lemma F_primes (f : ArithmeticFunction ℝ) (N : ℕ) : F f N.primesLE N = H f N := by
  have h : box N.primesLE N = Icc 1 N := by
    apply filter_true_of_mem
    intro m hm
    rw [Nat.mem_factoredNumbers_iff_forall_le]
    exact ⟨Nat.ne_of_gt (mem_Icc.mp hm).1,fun _ ha hp _ =>
      Nat.mem_primesLE.mpr ⟨ha.trans (mem_Icc.mp hm).2,hp⟩⟩
  rw [F,H,h]

lemma F_nonneg (f : ArithmeticFunction ℝ) (hf : ∀ i, 0 ≤ f i)
    (T : Finset ℕ) (N : ℕ) : 0 ≤ F f T N :=
  sum_nonneg fun i _ => div_nonneg (hf i) (by positivity)

lemma F_mono (f : ArithmeticFunction ℝ) (hf : ∀ i, 0 ≤ f i)
    (T : Finset ℕ) {N M : ℕ} (hle : N ≤ M) : F f T N ≤ F f T M := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => div_nonneg (hf i) (by positivity))
  intro i hi
  rw [in_box] at hi ⊢
  exact ⟨hi.1,hi.2.trans hle⟩

lemma F_insert (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    {T : Finset ℕ} {p : ℕ} (hp : p.Prime) (hx : p ∉ T) (N : ℕ) :
    F f (insert p T) N = ∑ k ∈ range (N+1), f (p^k) / (p^k : ℕ) * F f T (N/p^k) := by
  unfold F
  simp only [mul_sum]
  rw [sum_sigma' (σ:=fun _ => ℕ) (range (N+1)) (fun k => box T (N/p^k))
    (fun k m => f (p^k) / (p^k : ℕ) * (f m / m))]
  symm
  let E := Nat.equivProdNatFactoredNumbers hp hx
  refine sum_bij (fun r _ => p^r.1*r.2) ?_ ?_ ?_ ?_
  · rintro ⟨k,m⟩ h
    simp only [mem_sigma,in_box] at h ⊢
    rw [mul_comm,← Nat.le_div_iff_mul_le (pow_pos hp.pos _)] -- clear the bound
    exact ⟨by rw [mul_comm]; exact Nat.pow_mul_mem_factoredNumbers hp k h.2.1, h.2.2⟩
  · rintro ⟨k,m⟩ h ⟨j,v⟩ h' he
    simp only [mem_sigma,in_box] at h h'
    have he' : E (k,⟨m,h.2.1⟩) = E (j,⟨v,h'.2.1⟩) := Subtype.ext he
    have hkv := E.injective he'
    obtain ⟨rfl,hv⟩ := Prod.mk.inj hkv
    have hm : m = v := congrArg Subtype.val hv
    subst v
    rfl
  · intro m hm
    rw [in_box] at hm
    obtain ⟨⟨k,⟨v,hv⟩⟩,he⟩ := E.surjective ⟨m,hm.1⟩
    have he' : p^k * v = m := congrArg Subtype.val he
    refine ⟨⟨k,v⟩,?_,he'⟩
    simp only [mem_sigma,mem_range,in_box]
    have hk := (show k < 2^k from Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp.two_le k)
    have hl := Nat.le_mul_of_pos_right (p^k) (Nat.pos_of_ne_zero hv.1)
    have hu : p^k * v ≤ N := he'.trans_le hm.2
    exact ⟨by omega,hv,(Nat.le_div_iff_mul_le (pow_pos hp.pos _)).mpr (by rwa [mul_comm])⟩
  · rintro ⟨k,m⟩ h
    simp only [mem_sigma,in_box] at h
    rw [hf.map_mul_of_coprime ((hp.factoredNumbers_coprime hx h.2.1).pow_left k),
      Nat.cast_mul,div_mul_div_comm]

lemma F_insert_le (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative) (hn : ∀ i, 0 ≤ f i)
    {T : Finset ℕ} {p : ℕ} (hp : p.Prime) (hx : p ∉ T) (N : ℕ) :
    F f (insert p T) N ≤ F f T N +
      (∑ k ∈ range N, f (p^(k+1)) / (p^(k+1) : ℕ)) * F f T (N/p) := by
  rw [F_insert f hf hp hx, sum_range_succ', pow_zero, hf.map_one, Nat.cast_one, div_one, one_mul,
    Nat.div_one,add_comm,sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
    (div_nonneg (hn _) (by positivity)))
  apply F_mono _ hn
  exact Nat.div_le_div_left (Nat.le_self_pow (Nat.succ_ne_zero _) p) hp.pos

end
end Twin

namespace Twin
noncomputable section
open Finset ArithmeticFunction

lemma geo_le {p r : ℝ} (hr : 0 < r) (hp : r < p) (N : ℕ) :
    (∑ k ∈ range N, (r/p)^(k+1)) ≤ r/(p-r) := by
  have hp0 : 0 < p := hr.trans hp
  have hd := sub_pos.mpr hp
  induction N with
  | zero => simpa using (show 0 ≤ r/(p-r) by positivity)
  | succ n ih =>
    rw [sum_range_succ',pow_one]
    calc
      _ = (∑ k ∈ range n, (r/p)^(k+1)) * (r/p) + r/p := by
        rw [sum_mul]
        exact congrArg (· + r/p) (sum_congr rfl fun k _ => pow_succ _ _)
      _ ≤ r/(p-r)*(r/p) + r/p := by gcongr
      _ = _ := by field_simp; ring

def tail (f : ArithmeticFunction ℝ) (p N : ℕ) :=
  ∑ k ∈ range N, f (p^(k+1)) / (p^(k+1) : ℕ)

lemma tail_le_const (f : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (N : ℕ)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ k : ℕ, f (p^(k+1)) ≤ a) :
    tail f p N ≤ a/(p-1 : ℝ) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  calc
    _ ≤ ∑ k ∈ range N, a * (1/(p:ℝ))^(k+1) := by
      refine sum_le_sum fun k _ => ?_
      rw [Nat.cast_pow,div_pow,one_pow,mul_one_div]
      exact div_le_div_of_nonneg_right (h k) (by positivity)
    _ ≤ a * (1/(p-1 : ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geo_le zero_lt_one h1 N) ha
    _ = _ := mul_one_div _ _

lemma split_tail {p : ℕ} (hp : p.Prime) (hs : p%4 = 1) (N : ℕ) :
    tail A p N ≤ g p := by
  have hp2 : (2:ℝ) < p := by
    have := hp.two_le
    exact_mod_cast (show 2 < p by omega)
  rw [g,if_pos hs]
  refine le_trans ?_ (geo_le (by norm_num : (0 : ℝ) < 2) hp2 N)
  refine sum_le_sum fun k _ => ?_
  rw [div_pow,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (A_bound _ _ hp).2.1.trans
  exact_mod_cast (show k+1+1 ≤ 2^(k+1) from Nat.lt_two_pow_self)

def loss (p : ℕ) : ℝ :=
  if p%4 = 1 then 1 else if p=2 then 2 else 1+1/((p:ℝ)*(p-1))

lemma loss_ge {p : ℕ} (h : 2 ≤ p) : 1 ≤ loss p := by
  have h1 : 0 < (p:ℝ)-1 := by have : (2:ℝ) ≤ p := by exact_mod_cast h
                              linarith
  rw [loss]
  split_ifs <;> norm_num
  positivity

lemma inert_tail {p : ℕ} (hp : p.Prime) (hs : p%4 ≠ 1) (N : ℕ) :
    1 + tail A p N ≤ loss p := by
  rw [loss,if_neg hs]
  have hq : ∀ k : ℕ, A (p^(k+1)) ≤ 1 := fun k => (A_bound p (k+1) hp).2.2 hs
  have h := fun n => tail_le_const A hp n 1 zero_le_one hq
  by_cases he : p = 2
  · rw [if_pos he]
    have := h N
    norm_num [he] at this ⊢
    linarith
  rw [if_neg he]
  apply add_le_add le_rfl
  have h3 : p%4 = 3 := by
    have hp' := hp.odd_of_ne_two he
    obtain ⟨b,hb⟩ := hp'
    omega
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0:ℝ) < p := by positivity
  have hd := sub_pos.mpr hp1
  have hA : A (p^(0+1)) = 0 := by
    rw [A_succ p 0 hp,chi_apply,if_neg hs,if_pos h3,pow_zero,A_mult.map_one]
    norm_num
  cases N with
  | zero => rw [tail,range_zero,sum_empty]; positivity
  | succ n =>
    rw [tail,sum_range_succ',hA,zero_div,add_zero]
    calc
      _ ≤ (∑ k ∈ range n, (1/(p:ℝ))^(k+1)) * (1/p : ℝ) := by
        rw [sum_mul]
        refine sum_le_sum fun k _ => ?_
        rw [← pow_succ,div_pow,one_pow,Nat.cast_pow]
        exact div_le_div_of_nonneg_right (hq _) (by positivity)
      _ ≤ (1/(p-1 : ℝ))*(1/p : ℝ) :=
        mul_le_mul_of_nonneg_right (geo_le zero_lt_one hp1 n) (by positivity)
      _ = _ := by field_simp

lemma prod_loss (N : ℕ) (hN : 2 ≤ N) :
    (∏ p ∈ Icc 2 N, loss p) ≤ 4 * (N-1 : ℝ) / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [loss]
  | succ n hn ih =>
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hm : 0 < (n:ℝ)-1 := by linarith
    have hn0 : 0 < (n:ℝ) := by positivity
    have hp : loss (n+1) ≤ 1+1/(((n:ℝ)+1)*n) := by
      rw [loss,if_neg (by omega : n+1 ≠ 2),Nat.cast_succ,add_sub_cancel_right]
      split_ifs
      · have : 0 ≤ 1/(((n:ℝ)+1)*n) := by positivity
        linarith
      exact le_rfl
    rw [prod_Icc_succ_top (by omega : 2 ≤ n+1),Nat.cast_succ,add_sub_cancel_right]
    refine le_trans (mul_le_mul ih hp (le_trans zero_le_one (loss_ge (by omega))) (by positivity)) ?_
    field_simp
    nlinarith

lemma loss_bound (N : ℕ) (hN : 2 ≤ N) :
    (∏ p ∈ N.primesLE, loss p) ≤ 4 := by
  have hn : 0 < (N:ℝ) := by positivity
  calc
    _ ≤ ∏ p ∈ Icc 2 N, loss p := by
      refine prod_le_prod_of_subset_of_one_le ?_ ?_ ?_
      · intro p hp
        exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩
      · intro p hp
        exact zero_le_one.trans (loss_ge (Nat.mem_primesLE.mp hp).2.two_le)
      · intro p hp _
        exact loss_ge (mem_Icc.mp hp).1
    _ ≤ _ := (prod_loss N hN).trans ((div_le_iff₀ hn).mpr (by linarith))

end
end Twin

namespace Twin
noncomputable section
open Finset

def Primes (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p

def splitSet (S : Finset ℕ) := S.filter (fun p => p%4 = 1)
def other (S : Finset ℕ) := S.filter (fun p => p%4 ≠ 1)

lemma g_pos {p : ℕ} (hp : p.Prime) : 0 < g p := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [g]
  split_ifs with h
  · have hn := hp.two_le
    have hp2 : (2:ℝ) < p := by exact_mod_cast (show 2 < p by omega)
    exact div_pos (by norm_num) (sub_pos.mpr hp2)
  exact div_pos zero_lt_one (sub_pos.mpr hp1)

lemma G_pos {T : Finset ℕ} (ht : Primes T) (D : ℕ) : 0 ≤ G T D := by
  refine sum_nonneg fun U hU => prod_nonneg fun p hp => (g_pos (ht p ?_)).le
  exact mem_powerset.mp (mem_filter.mp hU).1 hp

lemma G_mono {T : Finset ℕ} (ht : Primes T) {N M : ℕ} (h : N ≤ M) : G T N ≤ G T M := by
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro U hU
    obtain ⟨hU,hUN⟩ := mem_filter.mp hU
    exact mem_filter.mpr ⟨hU,hUN.trans h⟩
  · intro U hU _
    exact prod_nonneg fun p hp => (g_pos (ht p (mem_powerset.mp (mem_filter.mp hU).1 hp))).le

lemma G_one {T : Finset ℕ} (ht : Primes T) {N : ℕ} (h : 1 ≤ N) : 1 ≤ G T N := by
  have he : ∅ ∈ pool T N := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [modulus]⟩
  calc
    _ = ∏ p ∈ (∅ : Finset ℕ), g p := (prod_empty).symm
    _ ≤ G T N := single_le_sum (fun U hU => prod_nonneg fun p hp =>
      (g_pos (ht p (mem_powerset.mp (mem_filter.mp hU).1 hp))).le) he

lemma G_insert {p : ℕ} {T : Finset ℕ} (hp : p.Prime) (hx : p ∉ T) (N : ℕ) :
    G (insert p T) N = G T N + g p * G T (N/p) := by
  simp only [G,pool,sum_filter]
  rw [sum_powerset_insert hx,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun U hU => ?_)
  have hx' : p ∉ U := fun h => hx (mem_powerset.mp hU h)
  rw [modulus,prod_insert hx',prod_insert hx',modulus,mul_comm p]
  simp only [Nat.le_div_iff_mul_le hp.pos]
  split_ifs <;> simp

def amp (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 + g p)

lemma amplify {S T : Finset ℕ} (hs : Primes S) (ht : Primes T)
    (hd : Disjoint S T) (N : ℕ) :
    amp S * G T N ≤ G (S ∪ T) (modulus S * N) := by
  induction S using Finset.induction_on with
  | empty => simp [amp,modulus]
  | @insert p S hx ih =>
    rw [disjoint_insert_left] at hd
    have hp := hs p (mem_insert_self _ _)
    have hs' : Primes S := fun q hq => hs q (mem_insert_of_mem hq)
    have hu : Primes (S ∪ T) := by
      intro q hq
      exact (mem_union.mp hq).elim (hs' q) (ht q)
    have hx' : p ∉ S ∪ T := fun h => (mem_union.mp h).elim hx hd.1
    have hi := ih hs' hd.2
    rw [insert_union,G_insert hp hx',amp,prod_insert hx,modulus,prod_insert hx,
      mul_assoc p, Nat.mul_div_cancel_left _ hp.pos]
    change (1 + g p) * amp S * G T N ≤
      G (S ∪ T) (p * (modulus S * N)) + g p * G (S ∪ T) (modulus S * N)
    rw [mul_assoc,add_mul,one_mul]
    exact add_le_add (hi.trans (G_mono hu (Nat.le_mul_of_pos_left _ hp.pos)))
      (mul_le_mul_of_nonneg_left hi (g_pos hp).le)

end
end Twin

namespace Twin
noncomputable section
open Finset ArithmeticFunction

lemma F_empty {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) (N : ℕ) :
    F f ∅ N = if 1 ≤ N then 1 else 0 := by
  have h : box ∅ N = if 1 ≤ N then {1} else ∅ := by
    ext m
    rw [in_box,Nat.factoredNumbers_empty,Set.mem_singleton_iff]
    split_ifs <;> simp <;> omega
  rw [F,h]
  split_ifs <;> simp [hf.map_one]

lemma F_other (f : ArithmeticFunction ℝ) (hf : f.IsMultiplicative)
    (hn : ∀ i, 0 ≤ f i) {T : Finset ℕ} {p : ℕ} (hp : p.Prime) (hx : p ∉ T) (N : ℕ) :
    F f (insert p T) N ≤ (1+tail f p N) * F f T N := by
  rw [add_mul,one_mul]
  refine (F_insert_le f hf hn hp hx N).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (F_mono _ hn _ (Nat.div_le_self _ _))
    (sum_nonneg fun i _ => div_nonneg (hn _) (by positivity))

lemma A_upper (T : Finset ℕ) (ht : Primes T) (N : ℕ) :
    F A T N ≤ (∏ p ∈ T, loss p) * G (splitSet T) N := by
  induction T using Finset.induction_on generalizing N with
  | empty =>
    rw [F_empty A_mult]
    by_cases hn : 1 ≤ N <;> simp [G,pool,splitSet,modulus,sum_filter,hn]
  | @insert p S hx ih =>
    have hp := ht p (mem_insert_self _ _)
    have hs : Primes S := fun q hq => ht q (mem_insert_of_mem hq)
    have hi := ih hs N
    rw [prod_insert hx]
    by_cases h : p%4 = 1
    · have he : splitSet (insert p S) = insert p (splitSet S) := by
        simp [splitSet,filter_insert,h]
      rw [he, G_insert hp (show p ∉ splitSet S from fun h => hx (mem_filter.mp h).1),
        show loss p = 1 by simp [loss,h],one_mul,mul_add,mul_left_comm _ (g p)]
      refine (F_insert_le A A_mult A_nonneg hp hx N).trans (add_le_add hi ?_)
      exact mul_le_mul (split_tail hp h N) (ih hs (N/p)) (F_nonneg _ A_nonneg _ _) (g_pos hp).le
    · have he : splitSet (insert p S) = splitSet S := by simp [splitSet,filter_insert,h]
      rw [he,mul_assoc]
      exact (F_other A A_mult A_nonneg hp hx N).trans
        (mul_le_mul (inert_tail hp h N) hi (F_nonneg _ A_nonneg _ _)
          (zero_le_one.trans (loss_ge hp.two_le)))

lemma B_upper (T : Finset ℕ) (ht : Primes T) (N : ℕ) :
    F B T N ≤ (amp (other T))^2 := by
  induction T using Finset.induction_on with
  | empty =>
    rw [F_empty B_mult]
    split_ifs <;> simp [amp,other]
  | @insert p S hx ih =>
    have hp := ht p (mem_insert_self _ _)
    have hs : Primes S := fun q hq => ht q (mem_insert_of_mem hq)
    have hi := ih hs
    by_cases h : p%4 = 1
    · have he : other (insert p S) = other S := by simp [other,filter_insert,h]
      have ht0 : tail B p N = 0 := by simp [tail,B_succ p _ hp,chi_apply,h]
      rw [he]
      refine (F_other B B_mult B_nonneg hp hx N).trans ?_
      rwa [ht0,add_zero,one_mul]
    · have he : other (insert p S) = insert p (other S) := by simp [other,filter_insert,h]
      have ht : tail B p N ≤ 2/(p-1 : ℝ) := by
        apply tail_le_const B hp N 2 (by norm_num)
        intro k
        rw [B_succ p k hp,chi_apply,if_neg h]
        split_ifs <;> norm_num
      have ht' : 1 + tail B p N ≤ (1 + g p)^2 := by
        have hg : 2/(p-1 : ℝ) = 2 * g p := by rw [g,if_neg h]; ring
        nlinarith [sq_nonneg (g p)]
      rw [he,amp,prod_insert (show p ∉ other S from fun h => hx (mem_filter.mp h).1),mul_pow]
      exact (F_other B B_mult B_nonneg hp hx N).trans
        (mul_le_mul ht' hi (F_nonneg _ B_nonneg _ _) (sq_nonneg _))

end
end Twin

namespace Twin
noncomputable section
open Finset

lemma primes_all (N : ℕ) : Primes N.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2

lemma amp_nonneg {S : Finset ℕ} (hs : Primes S) : 0 ≤ amp S :=
  prod_nonneg fun p hp => add_nonneg zero_le_one (g_pos (hs p hp)).le

lemma amp_le {S : Finset ℕ} (hs : Primes S) (ho : ∀ p ∈ S, p%4 ≠ 1) :
    amp S ≤ modulus S := by
  rw [modulus,Nat.cast_prod]
  refine prod_le_prod (fun p hp => add_nonneg zero_le_one (g_pos (hs p hp)).le) ?_
  intro p hp
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).two_le
  have h1 : (1:ℝ) ≤ p-1 := by linarith
  rw [g,if_neg (ho p hp)]
  have hb := one_div_le_one_div_of_le zero_lt_one h1
  linarith

lemma choose_set (C : ℕ) : ∃ S : Finset ℕ, Primes S ∧ (∀ p ∈ S, p%4 ≠ 1) ∧
    1000000*C ≤ amp S ∧ 1000000*C ≤ modulus S := by
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.exp (((1000000:ℝ)*C)^2))
  have hN' : Real.exp (((1000000:ℝ)*C)^2) < ((N+1 : ℕ) : ℝ) := by push_cast; linarith
  have h₁ : ((1000000:ℝ)*C)^2 < harmonic N :=
    (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < ((N+1:ℕ):ℝ))).mpr hN'
      |>.trans_le (log_add_one_le_harmonic N)
  let S := other N.primesLE
  have hs : Primes S := fun _ hp => primes_all N _ (mem_filter.mp hp).1
  have ho : ∀ p ∈ S, p%4 ≠ 1 := fun _ hp => (mem_filter.mp hp).2
  have h₂ : ((1000000:ℝ)*C)^2 < (amp S)^2 := by
    refine (h₁.trans_le (B_lower N)).trans_le ?_
    rw [← F_primes]
    exact B_upper _ (primes_all _) _
  have h₃ : 1000000*C ≤ amp S := by nlinarith [amp_nonneg hs, Nat.cast_nonneg (α:=ℝ) C]
  have h₄ := h₃.trans (amp_le hs ho)
  exact ⟨S,hs,ho,h₃,by exact_mod_cast h₄⟩

lemma split_main (M : ℕ) (hm : 2 ≤ M) :
    (harmonic M : ℝ) ≤ 8 * G (splitSet M.primesLE) M := by
  have hA := A_lower M
  rw [← F_primes] at hA
  have hs : Primes (splitSet M.primesLE) := fun _ hp => primes_all M _ (mem_filter.mp hp).1
  have h₁ := hA.trans (A_upper _ (primes_all M) _)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (loss_bound M hm) (G_pos hs M))
  linarith

lemma main_estimate (C : ℕ) (hc : 1 ≤ C) : ∃ (M : ℕ) (T : Finset ℕ), 1000000*C ≤ M ∧
    (∀ p ∈ T, Good (M^40) p) ∧
    1 ≤ G T (M^2) ∧ 100000 * C * (harmonic M : ℝ) ≤ G T (M^2) := by
  obtain ⟨S,hs,ho,ha,hm⟩ := choose_set C
  let M := modulus S
  change 1000000*C ≤ M at hm
  let U := splitSet M.primesLE
  have hu : Primes U := fun _ hp => primes_all M _ (mem_filter.mp hp).1
  have he : ∀ p ∈ U, p%4 = 1 := fun _ hp => (mem_filter.mp hp).2
  have hd : Disjoint S U := disjoint_left.mpr fun p hp h => ho p hp (he p h)
  have hT : Primes (S ∪ U) := fun p hp => (mem_union.mp hp).elim (hs p) (hu p)
  have hM : 0 < M := by omega
  refine ⟨M,S ∪ U,hm,?_,G_one hT (Nat.one_le_pow _ _ hM),?_⟩
  · intro p hp
    have hp' := hT p hp
    have heq : p ∈ S ↔ p ∣ M := by
      have pf : M.primeFactors = S := Nat.primeFactors_prod hs
      rw [← pf, Nat.mem_primeFactors]
      simp [hp',hM.ne']
    refine ⟨hp',?_⟩
    constructor
    · exact fun h h' => ho p (heq.mpr (hp'.dvd_of_dvd_pow h')) h
    intro h
    rcases mem_union.mp hp with h'|h'
    · exact (h (dvd_pow (heq.mp h') (by decide : (40 : ℕ) ≠ 0))).elim
    exact he p h'
  · have hA := amplify hs hu hd M
    rw [sq]
    refine le_trans ?_ hA
    have h₁ : (harmonic M : ℝ) ≤ 8*G U M := split_main M (by omega)
    have h₂ := mul_le_mul_of_nonneg_right ha (G_pos hu M)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) C)
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) (G_pos hu M)]

end
end Twin

namespace Twin

/-- The harmonic factor from the sieve dominates the logarithmic loss in
Chebyshev's lower bound for the number of primes. -/
theorem finish (M a : ℕ) (G : ℝ) (hm : 1000000 ≤ M) (hG : 100000 * (harmonic M : ℝ) ≤ G)
    (ha : (a : ℝ) * G ≤ ((M^40 : ℕ) : ℝ) + 2 * ((M^2 : ℕ) : ℝ)^4) :
    5*a < Nat.primeCounting (M^40) := by
  have hM : (1000000 : ℝ) ≤ M := by exact_mod_cast hm
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have h2 : (M : ℝ)^2 ≤ (M : ℝ)^40 := pow_le_pow_right₀ hM1 (by decide)
  have h8 : (M : ℝ)^8 ≤ (M : ℝ)^40 := pow_le_pow_right₀ hM1 (by decide)
  have hN : 1000000 * (M : ℝ) ≤ (M : ℝ)^40 := by
    rw [sq] at h2
    exact (mul_le_mul_of_nonneg_right hM hM0.le).trans h2
  have hN2 : (2 : ℝ) ≤ (M : ℝ)^40 := by linarith only [hN, hM1]
  have hH : Real.log M ≤ (harmonic M : ℝ) := by
    simpa using log_le_harmonic_floor (M : ℝ) hM0.le
  have hAG := mul_le_mul_of_nonneg_left
    (show 100000 * Real.log M ≤ G by linarith only [hG, hH]) (Nat.cast_nonneg (α := ℝ) a)
  rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul] at ha
  have hErr : Real.log ((M : ℝ)^40 + 1) ≤ 80 * M := by
    have hs : (M : ℝ)^40 + 1 ≤ ((M : ℝ)^40)^2 := by nlinarith only [hN2]
    refine (Real.log_le_log (by positivity) hs).trans ?_
    rw [Real.log_pow, Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos hM0]
  have hLog : (1 : ℝ) / 2 < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hLower := mul_lt_mul_of_pos_left hLog (show (0 : ℝ) < (M : ℝ)^40 by positivity)
  suffices (5 : ℝ) * a < (Nat.primeCounting (M^40) : ℝ) by exact_mod_cast this
  refine lt_of_lt_of_le ?_ (Chebyshev.pi_ge (M^40))
  rw [Nat.cast_pow, lt_div_iff₀ (Real.log_pos (by linarith only [hN2])), Real.log_pow]
  norm_num
  linear_combination hAG / 500 + ha / 500 + h8 / 250 + hLower + hErr +
    247 / 500 * hN + 493920 * hM0

end Twin

namespace Twin

/-- Arbitrarily far out, the ratio a(n)/π(n) beats any fixed positive threshold. -/
theorem arbitrarily_small (R B : ℕ) :
    ∃ n : ℕ, R < n ∧ B * OeisA69004.a n < Nat.primeCounting n := by
  let c := R + B + 1
  have hc : 0 < c := by unfold c; omega
  obtain ⟨M,T,hm,hT,hG,hG'⟩ := main_estimate c hc
  have hM : 1000000 ≤ M := by omega
  have hM' : 1 < M := by omega
  have hD : M^2 < M^40 := Nat.pow_lt_pow_right hM' (by decide)
  have hMR : R < M := by unfold c at hm; omega
  have hR : R < M^40 := hMR.trans_le (Nat.le_self_pow (by decide : (40:ℕ) ≠ 0) M)
  have hS := sieve_bound (M^40) (M^2) T (Nat.one_le_pow _ _ (by omega)) hD
    (fun p hp => weight_local _ _ (hT p hp)) hG
  have hc' : (0:ℝ) < c := by positivity
  have hL : 100000 * (harmonic M : ℝ) ≤ G T (M^2) / c := by
    rw [le_div_iff₀ hc']
    linarith
  have he : ((c * OeisA69004.a (M^40) : ℕ) : ℝ) * (G T (M^2) / c) =
      (OeisA69004.a (M^40) : ℝ) * G T (M^2) := by
    rw [Nat.cast_mul]
    field_simp
  have hπ := finish M (c * OeisA69004.a (M^40)) _ hM hL (he.trans_le hS)
  refine ⟨M^40,hR,lt_of_le_of_lt ?_ hπ⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by unfold c; omega)

end Twin

namespace OpenProblemsAttempt

open OeisA69004

theorem solution : ¬ (
    (∀ n : ℕ, 1 < n → 5 * a n ≥ Nat.primeCounting n) ∧
    Nat.primeCounting 2 = a 2 ∧
    Nat.primeCounting 10 = a 10 ∧
    5 * a 12 = Nat.primeCounting 12) := by
  intro h
  obtain ⟨n,hn,hπ⟩ := Twin.arbitrarily_small 1 5
  exact hπ.not_ge (h.1 n hn)

end OpenProblemsAttempt
