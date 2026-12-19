import FormalConjectures.OEIS.«251758»

/-!
# A251758, the least input giving 8

Reversing the divisors by complementary division changes the ratio
to the reciprocal of a sum of reciprocal adjacent products. If the
floor is eight, all prime divisors are at least 11. Below the proposed
least input this leaves at most seven distinct primes.

We bound the first seven adjacent products using the smallest possible
prime divisors, then bound the remaining reciprocal mass by counting
factorizations of composite divisors. At the candidate itself the first
eight products already give the required strict lower bound.
-/

open OeisA251758
open Nat List

namespace Consecutive

def ds (n : ℕ) : List ℕ := (List.range (n+1)).filter (· ∣ n)

def sigma (l : List ℕ) : ℚ :=
  ((l.zip l.tail).map (fun p => 1 / ((p.1:ℚ) * p.2))).sum

@[simp] theorem sigma_nil : sigma [] = 0 := by simp [sigma]

@[simp] theorem sigma_single (x : ℕ) : sigma [x] = 0 := by simp [sigma]

@[simp] theorem sigma_cons (x y : ℕ) (l : List ℕ) :
    sigma (x :: y :: l) = 1 / ((x:ℚ) * y) + sigma (y :: l) := by
  simp [sigma]

def comps (n : ℕ) : Finset ℕ := n.divisors.filter (fun d => 1 < d ∧ ¬ d.Prime)

def wt (d : ℕ) : ℚ := 1 / (d:ℚ)^2

def S (n : ℕ) : ℚ := ∑ p ∈ n.primeFactors, wt p
def T (n : ℕ) : ℚ := ∑ p ∈ n.primeFactors, 1 / (p:ℚ)^4
def U (n : ℕ) : ℚ := ∑ d ∈ comps n, wt d

end Consecutive

namespace Consecutive

theorem ds_sorted (n : ℕ) : (ds n).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem ds_mem {n d : ℕ} (hn : 2 ≤ n) : d ∈ ds n ↔ d ∈ n.divisors := by
  simp only [ds, List.mem_filter, List.mem_range, decide_eq_true_eq, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2, by omega⟩, fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h.1), h.1⟩⟩

lemma ds_dvd {n d : ℕ} (hn : 2 ≤ n) : d ∈ ds n ↔ d ∣ n := by
  rw [ds_mem hn, Nat.mem_divisors, and_iff_left (by omega : n ≠ 0)]

/- Complementary divisors reverse the ordered list. -/
lemma ds_complements {n : ℕ} (hn : 2 ≤ n) :
    ((ds n).map (fun d => n / d)).reverse = ds n := by
  have hn' : n ≠ 0 := by omega
  refine List.Pairwise.eq_of_mem_iff ?_ (ds_sorted n) ?_
  · rw [List.pairwise_reverse, List.pairwise_map]
    refine (ds_sorted n).imp_of_mem ?_
    intro x y hx hy hxy
    exact (Nat.div_lt_div_left hn' ((ds_dvd hn).mp hy) ((ds_dvd hn).mp hx)).mpr hxy
  · intro d
    rw [List.mem_reverse, List.mem_map, ds_dvd hn]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Nat.div_dvd_of_dvd ((ds_dvd hn).mp hx)
    · intro hd
      exact ⟨n / d, (ds_dvd hn).mpr (Nat.div_dvd_of_dvd hd), Nat.div_div_self hd hn'⟩

def adjSum (l : List ℕ) : ℕ :=
  ((l.zip l.tail).map (fun p : ℕ × ℕ => p.fst * p.snd)).sum

lemma adj_cons (x y : ℕ) (l : List ℕ) :
    adjSum (x :: y :: l) = x*y + adjSum (y :: l) := by
  simp only [adjSum, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]

lemma adj_snoc (l : List ℕ) (x y : ℕ) :
    adjSum (l ++ [x,y]) = adjSum (l ++ [x]) + x*y := by
  induction l with
  | nil => simp [adjSum]
  | cons z l ih =>
    cases l with
    | nil => simp [adj_cons, show adjSum [y] = 0 by rfl, show adjSum [x] = 0 by rfl]
    | cons w l =>
      simp only [List.cons_append, adj_cons] at ih ⊢
      omega

lemma adj_reverse (l : List ℕ) : adjSum l.reverse = adjSum l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      rw [List.reverse_cons] at ih
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        adj_snoc, ih, adj_cons, Nat.mul_comm, Nat.add_comm]

lemma adj_quotient {n : ℕ} (hn : 2 ≤ n) (l : List ℕ) (h : ∀ d ∈ l, d ∣ n) :
    (adjSum (l.map (fun d => n / d)) : ℚ) = (n:ℚ)^2 * sigma l := by
  induction l with
  | nil => simp [adjSum]
  | cons x l ih =>
    cases l with
    | nil => simp [adjSum]
    | cons y l =>
      have hx := h x (by simp)
      have hy := h y (by simp)
      have hxt : (0:ℚ) < x := by exact_mod_cast Nat.pos_of_dvd_of_pos hx (by omega : 0 < n)
      have hyt : (0:ℚ) < y := by exact_mod_cast Nat.pos_of_dvd_of_pos hy (by omega : 0 < n)
      have hx' : ((n / x : ℕ):ℚ) * x = n := by exact_mod_cast Nat.div_mul_cancel hx
      have hy' : ((n / y : ℕ):ℚ) * y = n := by exact_mod_cast Nat.div_mul_cancel hy
      rw [List.map_cons, List.map_cons, adj_cons, Nat.cast_add, Nat.cast_mul,
        sigma_cons, mul_add]
      rw [List.map_cons] at ih
      rw [ih (fun d hd => h d (List.mem_cons_of_mem _ hd))]
      congr 1
      rw [← mul_div_assoc, mul_one]
      apply (eq_div_iff (mul_pos hxt hyt).ne').mpr
      rw [mul_mul_mul_comm, hx', hy', sq]

lemma adj_sigma {n : ℕ} (hn : 2 ≤ n) :
    (adjSum (ds n) : ℚ) = (n:ℚ)^2 * sigma (ds n) := by
  have h := adj_quotient hn (ds n) (fun _ => (ds_dvd hn).mp)
  rw [← adj_reverse (_ : List ℕ), ds_complements hn] at h
  exact h

lemma floor_eight (N s : ℕ) (r : ℚ) (hN : 0 < N) (hr : (s:ℚ) = N * r) :
    (if s = 0 then 0 else N / s) = 8 ↔ 1 / 9 < r ∧ r ≤ 1 / 8 := by
  have hdiv : ((if s = 0 then 0 else N / s) = 8) ↔ N < 9 * s ∧ 8 * s ≤ N := by
    by_cases hs : s = 0
    · simp [hs]
    · rw [if_neg hs, Nat.div_eq_iff (by omega : 0 < s)]
      omega
  have hcast : (N < 9 * s ∧ 8 * s ≤ N) ↔ ((N:ℚ) < 9 * s ∧ 8 * (s:ℚ) ≤ N) := by
    norm_cast
  have hN' : (0:ℚ) < N := by exact_mod_cast hN
  have hq : r = s / (N : ℚ) := (eq_div_iff hN'.ne').mpr (by rw [mul_comm, ← hr])
  rw [hdiv, hcast, hq, div_lt_div_iff₀ (by norm_num) hN', div_le_div_iff₀ hN' (by norm_num)]
  rw [one_mul, mul_comm (s:ℚ) 9, mul_comm (s:ℚ) 8]

theorem sigma_eq {n : ℕ} (hn : 2 ≤ n) :
    a n = 8 ↔ 1/9 < sigma (ds n) ∧ sigma (ds n) ≤ 1/8 := by
  apply floor_eight (n^2) (adjSum (ds n)) (sigma (ds n)) (pow_pos (by omega) _)
  rw [Nat.cast_pow]
  exact adj_sigma hn
end Consecutive

namespace Consecutive
open Finset

/- Adding the transposed sum counts each ordered pair once and each
   diagonal pair one extra time. -/
private lemma pair_triangle (P : Finset ℕ) (f : ℕ → ℚ) :
    (∑ a ∈ (P ×ˢ P).filter (fun a => a.1 ≤ a.2), f a.1 * f a.2) =
      ((∑ p ∈ P, f p) * (∑ p ∈ P, f p) + ∑ p ∈ P, f p ^ 2) / 2 := by
  rw [eq_div_iff (by norm_num : (2:ℚ) ≠ 0), mul_two, Finset.sum_filter, Finset.sum_product]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_ite_eq_of_mem P i (fun _ => f i ^ 2) hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _hj => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h.le, h.not_ge, h.ne]
  · simp [sq]
  · simp [h.le, h.not_ge, h.ne', mul_comm]

private lemma wt_mul (i j : ℕ) : wt (i*j) = wt i * wt j := by
  simp only [wt, Nat.cast_mul, mul_pow, one_div, mul_inv_rev, mul_comm]

private def factor_pair (d : ℕ) : ℕ × ℕ := (d.minFac, d / d.minFac)

private lemma factor_pair_prod (d : ℕ) : (factor_pair d).1 * (factor_pair d).2 = d :=
  Nat.mul_div_cancel' d.minFac_dvd

private lemma factor_pair_inj : Function.Injective factor_pair := by
  intro a b hab
  calc
    a = (factor_pair a).1 * (factor_pair a).2 := (factor_pair_prod a).symm
    _ = b := by rw [hab, factor_pair_prod]

private lemma factor_pair_mem {n d : ℕ} (hle_n : 2 ≤ n) (hd : d ∈ comps n) :
    factor_pair d ∈ (n.primeFactors ×ˢ n.primeFactors).filter (fun a => a.1 ≤ a.2)
      ∪ (n.primeFactors ×ˢ comps n) := by
  obtain ⟨hd', hgt, hnp⟩ := Finset.mem_filter.mp hd
  have hdn := Nat.dvd_of_mem_divisors hd'
  have hn : n ≠ 0 := by omega
  have hp := Nat.minFac_prime hgt.ne'
  have hpm := hp.mem_primeFactors (d.minFac_dvd.trans hdn) hn
  have hqd := (Nat.div_dvd_of_dvd d.minFac_dvd).trans hdn
  have hle := Nat.minFac_le_div (by omega : 0 < d) hnp
  apply Finset.mem_union.mpr
  by_cases hq : (d / d.minFac).Prime
  · exact Or.inl (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hpm, hq.mem_primeFactors hqd hn⟩, hle⟩)
  · exact Or.inr (Finset.mem_product.mpr
      ⟨hpm, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hqd,hn⟩, hp.one_lt.trans_le hle, hq⟩⟩)

/- Every composite divisor has an injective representative (p,q)
   with p prime and p ≤ q.  Separate q prime from q composite. -/
theorem composite_bound {n : ℕ} (hn : 2 ≤ n) :
    U n ≤ (S n * S n + T n) / 2 + S n * U n := by
  let A := (n.primeFactors ×ˢ n.primeFactors).filter (fun a => a.1 ≤ a.2)
  let B := n.primeFactors ×ˢ comps n
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hq := (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).2
    have hc := (Finset.mem_product.mp hb).2
    exact (Finset.mem_filter.mp hc).2.2 (Nat.prime_of_mem_primeFactors hq)
  have hs : (comps n).image factor_pair ⊆ A ∪ B := by
    intro a ha
    obtain ⟨d,hd',rfl⟩ := Finset.mem_image.mp ha
    exact factor_pair_mem hn hd'
  have ht : (∑ p ∈ n.primeFactors, wt p ^ 2) = T n := by
    unfold T
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [wt, div_pow, one_pow, ← pow_mul]
  calc
    U n = ∑ a ∈ (comps n).image factor_pair, wt a.1 * wt a.2 := by
      rw [U, Finset.sum_image factor_pair_inj.injOn]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← wt_mul, factor_pair_prod]
    _ ≤ ∑ a ∈ A ∪ B, wt a.1 * wt a.2 := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hs fun a _ _ => ?_
      unfold wt
      positivity
    _ = (S n * S n + T n) / 2 + S n * U n := by
      rw [Finset.sum_union hd, pair_triangle, ht, Finset.sum_product, S, U]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

end Consecutive

namespace Consecutive

private lemma lower_nonneg (l : List ℕ) : 0 ≤ sigma l := by
  induction l with
  | nil => simp [sigma]
  | cons x l ih =>
    cases l with
    | nil => simp [sigma]
    | cons y l =>
      rw [sigma_cons]
      exact add_nonneg (by positivity) ih

private lemma lower_head {x y : ℕ} {l : List ℕ}
    (hs : (x :: l).Pairwise (· < ·)) (hy : y ∈ x :: l) : x ≤ y := by
  rcases List.mem_cons.mp hy with rfl | h
  · exact le_rfl
  · exact (List.pairwise_cons.mp hs).1 y h |>.le

/- If a sorted list contains all the terms of another sorted list,
   then each of its first terms is at most the corresponding target.
   Compare the consecutive products in order. -/
private lemma lower_subset {l t : List ℕ}
    (hs : l.Pairwise (· < ·)) (hpos : ∀ x ∈ l, 0 < x)
    (ht : t.Pairwise (· < ·)) (h : ∀ x ∈ t, x ∈ l) : sigma t ≤ sigma l := by
  induction t generalizing l with
  | nil => simpa using lower_nonneg l
  | cons a t ih =>
    cases t with
    | nil => simpa using lower_nonneg l
    | cons b t =>
      cases l with
      | nil => exact False.elim (List.not_mem_nil (h a List.mem_cons_self))
      | cons x l =>
        have hxa := lower_head hs (h a List.mem_cons_self)
        have hsub : ∀ y ∈ b :: t, y ∈ l := by
          intro y hy
          have hxy := hxa.trans_lt ((List.pairwise_cons.mp ht).1 y hy)
          exact (List.mem_cons.mp (h y (List.mem_cons_of_mem _ hy))).resolve_left hxy.ne'
        have hs' := (List.pairwise_cons.mp hs).2
        have hpos' : ∀ y ∈ l, 0 < y := fun y hy => hpos y (List.mem_cons_of_mem _ hy)
        have htail := ih hs' hpos' (List.pairwise_cons.mp ht).2 hsub
        cases l with
        | nil => exact False.elim (List.not_mem_nil (hsub b List.mem_cons_self))
        | cons y l =>
          have hyb := lower_head hs' (hsub b List.mem_cons_self)
          have hx := hpos x List.mem_cons_self
          have hy := hpos' y List.mem_cons_self
          rw [sigma_cons, sigma_cons]
          refine add_le_add (one_div_le_one_div_of_le (by positivity) ?_) htail
          exact_mod_cast Nat.mul_le_mul hxa hyb

theorem lower_sigma {l : List ℕ} (hs : l.Pairwise (· < ·)) (hpos : ∀ x ∈ l, 0 < x)
    (h : ∀ x ∈ ([1,11,13,17,19,23,29,31,37] : List ℕ), x ∈ l) : 1/9 < sigma l := by
  exact lt_of_lt_of_le (by norm_num) (lower_subset hs hpos (by decide) h)

end Consecutive

namespace Consecutive

private def firstSeven : Finset ℕ := {11, 13, 17, 19, 23, 29, 31}

private def firstEight : Finset ℕ := insert 37 firstSeven

/-- Compare a set of primes with a short initial segment by removing their intersection.
The remaining terms all lie on opposite sides of the cutoff. -/
private theorem inv_sum_bound {s t : Finset ℕ} {c : ℕ} (hc : 0 < c)
    (ht : ∀ x ∈ t, 0 < x ∧ x ≤ c) (hs : ∀ x ∈ s \ t, c ≤ x)
    (hcard : s.card ≤ t.card) (r : ℕ) :
    ∑ x ∈ s, 1 / (x : ℚ)^r ≤ ∑ x ∈ t, 1 / (x : ℚ)^r := by
  have hcard' : (s \ t).card ≤ (t \ s).card := by
    have hs' := Finset.card_sdiff_add_card_inter s t
    have ht' := Finset.card_sdiff_add_card_inter t s
    rw [Finset.inter_comm] at ht'
    omega
  have hmono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
      1 / (b : ℚ)^r ≤ 1 / (a : ℚ)^r :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast hab) _)
  rw [← Finset.sum_inter_add_sum_sdiff s t, ← Finset.sum_inter_add_sum_sdiff t s,
    Finset.inter_comm t s]
  apply add_le_add_right
  calc
    _ ≤ (s \ t).card • (1 / (c : ℚ)^r) :=
      Finset.sum_le_card_nsmul _ _ _ fun x hx => hmono hc (hs x hx)
    _ ≤ (t \ s).card • (1 / (c : ℚ)^r) := nsmul_le_nsmul_left (by positivity) hcard'
    _ ≤ _ := Finset.card_nsmul_le_sum _ _ _ fun x hx => by
      obtain ⟨hx₀, hxc⟩ := ht x (Finset.mem_sdiff.mp hx).1
      exact hmono hx₀ hxc

theorem prime_bounds {n : ℕ} (hn : 2 ≤ n) (hl : n ≤ 35336848261)
    (hmin : ∀ p ∈ n.primeFactors, 11 ≤ p) :
    n.primeFactors.card ≤ 8 ∧ S n ≤ 26/1000 ∧ T n ≤ 132/1000000 ∧
    (n < 35336848261 → n.primeFactors.card ≤ 7 ∧ S n ≤ 25/1000) := by
  let s := n.primeFactors
  have h8 : ∀ x ∈ firstEight, 0 < x ∧ x ≤ 37 := by decide +kernel
  have hs8 : ∀ x ∈ s \ firstEight, 37 ≤ x := by
    intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_sdiff.mp hx
    by_contra! h
    have hpr : ∀ i : Fin 37, 11 ≤ i.val → i.val.Prime → i.val ∈ firstEight :=
      by decide +kernel
    exact hx' (hpr ⟨x, h⟩ (hmin x hx) (Nat.mem_primeFactors.mp hx).1)
  have hi : 0 < ∏ x ∈ s ∩ firstEight, x :=
    Finset.prod_pos fun x hx => (h8 x (Finset.mem_inter.mp hx).2).1
  have hlow : (∏ x ∈ s ∩ firstEight, x) * 37 ^ (s \ firstEight).card ≤ n := by
    have h : 37 ^ (s \ firstEight).card ≤ ∏ x ∈ s \ firstEight, x := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hs8
    refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [Finset.prod_inter_mul_prod_sdiff]
    exact Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have hupp : 35336848261 ≤ (∏ x ∈ s ∩ firstEight, x) * 37 ^ (firstEight \ s).card := by
    have h : (∏ x ∈ firstEight \ s, x) ≤ 37 ^ (firstEight \ s).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun x hx => (h8 x (Finset.mem_sdiff.mp hx).1).2)
    refine le_trans ?_ (Nat.mul_le_mul_left _ h)
    rw [Finset.inter_comm, Finset.prod_inter_mul_prod_sdiff]
    decide +kernel
  have hsc := Finset.card_sdiff_add_card_inter s firstEight
  have htc := Finset.card_sdiff_add_card_inter firstEight s
  rw [Finset.inter_comm] at htc
  have hc8 : firstEight.card = 8 := by decide +kernel
  have hc : s.card ≤ 8 := by
    have h := (pow_le_pow_iff_right₀ (by decide : 1 < (37:ℕ))).mp
      ((mul_le_mul_iff_right₀ hi).mp (hlow.trans (hl.trans hupp)))
    omega
  have hbound := inv_sum_bound (by decide) h8 hs8 (hc.trans hc8.ge)
  refine ⟨hc, (hbound 2).trans ?_, (hbound 4).trans ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  intro hn'
  have hc' : s.card ≤ 7 := by
    have h := (pow_lt_pow_iff_right₀ (by decide : 1 < (37:ℕ))).mp
      ((mul_lt_mul_iff_right₀ hi).mp (lt_of_le_of_lt hlow (lt_of_lt_of_le hn' hupp)))
    omega
  have h7 : ∀ x ∈ firstSeven, 0 < x ∧ x ≤ 31 := by decide +kernel
  have hs7 : ∀ x ∈ s \ firstSeven, 31 ≤ x := by
    intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_sdiff.mp hx
    by_contra! h
    have hpr : ∀ i : Fin 31, 11 ≤ i.val → i.val.Prime → i.val ∈ firstSeven :=
      by decide +kernel
    exact hx' (hpr ⟨x, h⟩ (hmin x hx) (Nat.mem_primeFactors.mp hx).1)
  refine ⟨hc', (inv_sum_bound (by decide) h7 hs7 (hc'.trans (by decide +kernel)) 2).trans ?_⟩
  decide +kernel

theorem primorial_eval :
    Nat.kthPrimorial 12 / Nat.kthPrimorial (Nat.primeCounting' 8) = 35336848261 := by
  rw [show Nat.primeCounting' 8 = 4 by decide +kernel]
  norm_num [Nat.kthPrimorial, Finset.prod_range_succ]

end Consecutive

namespace Consecutive

lemma weight_nonnegative (x : ℕ) : 0 ≤ wt x := by unfold wt; positivity

lemma weight_antitone {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : wt y ≤ wt x := by
  unfold wt
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

lemma sigma_weight {l : List ℕ} (hs : l.Pairwise (· < ·)) (hp : ∀ d ∈ l, 0 < d) :
    sigma l ≤ l.toFinset.sum wt := by
  rw [List.sum_toFinset _ hs.nodup]
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hp⟩ := List.forall_mem_cons.mp hp
    obtain ⟨hab,hs⟩ := List.pairwise_cons.mp hs
    specialize ih hs hp
    cases l with
    | nil => simpa using weight_nonnegative a
    | cons b l =>
      rw [sigma_cons, List.map_cons, List.sum_cons]
      apply add_le_add _ ih
      unfold wt
      apply one_div_le_one_div_of_le (by positivity)
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hab b (by simp)).le) (by positivity)

lemma composite_nonnegative (n : ℕ) : 0 ≤ U n :=
  Finset.sum_nonneg (fun i _ => weight_nonnegative i)

lemma prime_nonnegative (n : ℕ) : 0 ≤ S n :=
  Finset.sum_nonneg (fun i _ => weight_nonnegative i)

lemma composite_mass {n : ℕ} (hs : S n ≤ 26/1000) (ht : T n ≤ 132/1000000)
    (hb : U n ≤ (S n * S n + T n) / 2 + S n * U n) :
    U n ≤ 42/100000 := by
  have h0 := prime_nonnegative n
  have h1 := composite_nonnegative n
  have h2 := mul_le_mul hs hs h0 (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right hs h1
  linarith

lemma composite_mass_small {n : ℕ} (hs : S n ≤ 25/1000) (ht : T n ≤ 132/1000000)
    (hb : U n ≤ (S n * S n + T n) / 2 + S n * U n) :
    U n ≤ 39/100000 := by
  have h0 := prime_nonnegative n
  have h1 := composite_nonnegative n
  have h2 := mul_le_mul hs hs h0 (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right hs h1
  linarith

/-- The prime divisors in the tail can be paired with larger reciprocal
weights of composite divisors in the prefix. -/
lemma remainder_mass {A B P C : Finset ℕ} {t : ℚ} (ht : 0 ≤ t)
    (hd : Disjoint A B) (hcard : P.card ≤ A.card)
    (ha : ∀ x ∈ A, t ≤ wt x) (hb : ∀ x ∈ B, wt x ≤ t)
    (hc : ∀ x ∈ A ∪ B, x ∉ P → x ∈ C) :
    B.sum wt ≤ C.sum wt := by
  have hsub : B ∩ P ⊆ P \ A := by
    intro x h
    obtain ⟨hx,hp⟩ := Finset.mem_inter.mp h
    exact Finset.mem_sdiff.mpr ⟨hp,fun h => Finset.disjoint_left.mp hd h hx⟩
  have hcard' : (B ∩ P).card ≤ (A \ P).card := by
    have h1 := Finset.card_sdiff_add_card_inter P A
    rw [Finset.inter_comm] at h1
    have h2 := Finset.card_sdiff_add_card_inter A P
    have h3 := Finset.card_le_card hsub
    omega
  have hsum : (B ∩ P).sum wt ≤ (A \ P).sum wt := by
    calc
      _ ≤ (B ∩ P).card • t := Finset.sum_le_card_nsmul _ _ _
        (fun x hx => hb x (Finset.mem_inter.mp hx).1)
      _ ≤ (A \ P).card • t := by
        simp only [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard') ht
      _ ≤ _ := Finset.card_nsmul_le_sum _ _ _
        (fun x hx => ha x (Finset.mem_sdiff.mp hx).1)
  have hsub' : (A \ P) ∪ (B \ P) ⊆ C := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx|hx
    · obtain ⟨hx,h⟩ := Finset.mem_sdiff.mp hx
      exact hc x (Finset.mem_union_left _ hx) h
    · obtain ⟨hx,h⟩ := Finset.mem_sdiff.mp hx
      exact hc x (Finset.mem_union_right _ hx) h
  have hd' : Disjoint (A \ P) (B \ P) :=
    hd.mono Finset.sdiff_subset Finset.sdiff_subset
  rw [← Finset.sum_inter_add_sum_sdiff B P wt]
  refine (add_le_add_left hsum _).trans ?_
  rw [← Finset.sum_union hd']
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun x _ _ => weight_nonnegative x)

lemma nontrivial_composite {d n : ℕ} (hd : d ∈ n.divisors) (h1 : 1 < d)
    (hp : d ∉ n.primeFactors) : d ∈ comps n := by
  obtain ⟨hdv, hn⟩ := Nat.mem_divisors.mp hd
  exact Finset.mem_filter.mpr ⟨hd,h1,fun h => hp (Nat.mem_primeFactors.mpr ⟨h,hdv,hn⟩)⟩

lemma rough_divisor {d n : ℕ} (hmin : ∀ p ∈ n.primeFactors, 11 ≤ p)
    (hd : d ∈ n.divisors) (h1 : 1 < d) :
    11 ≤ d ∧ (d < 121 → d ∈ n.primeFactors) := by
  obtain ⟨hdv, hn⟩ := Nat.mem_divisors.mp hd
  have hp := hmin d.minFac (Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),dvd_trans (Nat.minFac_dvd d) hdv,hn⟩)
  refine ⟨hp.trans (Nat.minFac_le (by omega)), fun h => ?_⟩
  refine Nat.mem_primeFactors.mpr ⟨?_, hdv, hn⟩
  by_contra h'
  have hh := Nat.minFac_sq_le_self (by omega : 0 < d) h'
  nlinarith

lemma full_mass {n : ℕ} {l : List ℕ} (hs : l.Pairwise (· < ·))
    (hd : ∀ d ∈ l, d ∈ n.divisors ∧ 1 < d) :
    sigma l ≤ S n + U n := by
  have hsub : l.toFinset ⊆ n.primeFactors ∪ comps n := by
    intro x hx
    apply Finset.mem_union.mpr
    exact or_iff_not_imp_left.mpr (fun hp => nontrivial_composite
      (hd x (List.mem_toFinset.mp hx)).1 (hd x (List.mem_toFinset.mp hx)).2 hp)
  have hdis : Disjoint n.primeFactors (comps n) := by
    refine Finset.disjoint_left.mpr fun x hp hc => ?_
    exact (Finset.mem_filter.mp hc).2.2 (Nat.mem_primeFactors.mp hp).1
  refine (sigma_weight hs (fun d h => Nat.pos_of_mem_divisors (hd d h).1)).trans ?_
  unfold S U
  rw [← Finset.sum_union hdis]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => weight_nonnegative x)

end Consecutive

namespace Consecutive

/-- After the first seven nontrivial divisors each divisor is at least 121,
and the remaining weight is bounded by the total composite weight. -/
lemma tail_seven {l : List ℕ} {n : ℕ} (hs : l.Pairwise (· < ·))
    (hd : ∀ d ∈ l, d ∈ n.divisors ∧ 1 < d)
    (hmin : ∀ p ∈ n.primeFactors, 11 ≤ p)
    (hc : n.primeFactors.card ≤ 7) :
    (∀ y ∈ l.drop 7, 121 ≤ y) ∧ sigma (l.drop 7) ≤ U n := by
  generalize hdrop : l.drop 7 = b
  cases b with
  | nil => simpa using composite_nonnegative n
  | cons y b =>
    let a := l.take 7
    have hal : a ++ y :: b = l := by
      rw [← hdrop]
      exact List.take_append_drop _ _
    have hlen : a.length = 7 := by
      have hh := congrArg List.length hdrop
      rw [List.length_drop, List.length_cons] at hh
      rw [show a = l.take 7 from rfl, List.length_take]
      omega
    rw [← hal] at hs hd
    obtain ⟨ha,hb,hab⟩ := List.pairwise_append.mp hs
    have hac : a.toFinset.card = 7 := (List.toFinset_card_of_nodup ha.nodup).trans hlen
    have hya : ∀ d ∈ a, d < y := fun d hd => hab d hd y List.mem_cons_self
    have hyb : ∀ d ∈ y :: b, y ≤ d := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hb).1 d hd).le
    have hy : 121 ≤ y := by
      by_contra! hy
      have hsub : insert y a.toFinset ⊆ n.primeFactors := by
        intro x hx
        have h1 : x ∈ a ++ y :: b ∧ x ≤ y := by
          rcases Finset.mem_insert.mp hx with rfl|hx
          · exact ⟨List.mem_append_right _ List.mem_cons_self,le_rfl⟩
          · exact ⟨List.mem_append_left _ (List.mem_toFinset.mp hx),
              (hya _ (List.mem_toFinset.mp hx)).le⟩
        obtain ⟨hdv,hgt⟩ := hd x h1.1
        exact (rough_divisor hmin hdv hgt).2 (h1.2.trans_lt hy)
      have hn : y ∉ a.toFinset := fun h => (hya y (List.mem_toFinset.mp h)).false
      have hh := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hn, hac] at hh
      omega
    refine ⟨fun d hd => hy.trans (hyb d hd), ?_⟩
    refine (sigma_weight hb (fun d hd => lt_of_lt_of_le (by omega : 0 < y) (hyb d hd))).trans ?_
    have hdis : Disjoint a.toFinset (y :: b).toFinset := by
      refine Finset.disjoint_left.mpr fun d hd hd' => ?_
      exact (hab d (List.mem_toFinset.mp hd) d (List.mem_toFinset.mp hd')).false
    refine remainder_mass (weight_nonnegative y) hdis (hc.trans hac.ge) ?_ ?_ ?_
    · intro d hm
      have ha := List.mem_toFinset.mp hm
      exact weight_antitone (Nat.pos_of_mem_divisors (hd d (List.mem_append_left _ ha)).1)
        (hya _ ha).le
    · intro d hm
      exact weight_antitone (by omega) (hyb d (List.mem_toFinset.mp hm))
    · intro d hm hp
      rw [← List.toFinset_append, List.mem_toFinset] at hm
      exact nontrivial_composite (hd d hm).1 (hd d hm).2 hp

lemma recip_pair_le {x y a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hx : a ≤ x) (hy : b ≤ y) :
    1 / ((x:ℚ) * y) ≤ 1 / ((a:ℚ) * b) := by
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.mul_le_mul hx hy

/-- Compare two increasing prefixes by deleting the first entries at
the same time. The larger list may stop early. The reference list ends
at 31, and 121 is the first possible entry beyond it. -/
lemma prefix_compare {l r : List ℕ} {x a : ℕ} {w : ℚ}
    (hw : 0 ≤ w) (ha : 0 < a) (hx : a ≤ x)
    (hl : (x :: l).Pairwise (· < ·)) (hr : (a :: r).Pairwise (· < ·))
    (hm : ∀ d ∈ l, d ∈ r ∨ 31 ≤ d)
    (he : 31 ∈ a :: r) (hmax : ∀ d ∈ r, d ≤ 31)
    (hd : ∀ d ∈ l.drop r.length, 121 ≤ d) (ht : sigma (l.drop r.length) ≤ w) :
    sigma (x :: l) ≤ sigma (a :: r) + (1 / (31 * 121) + w) := by
  induction r generalizing a x l with
  | nil =>
    simp only [List.mem_singleton] at he
    cases l with
    | nil => simp only [sigma_single]; linarith
    | cons y l =>
      simp only [List.length_nil, List.drop_zero] at hd ht
      rw [sigma_cons, sigma_single, zero_add]
      have h := recip_pair_le (by decide : 0 < 31) (by decide : 0 < 121)
        (he ▸ hx : 31 ≤ x) (hd y List.mem_cons_self)
      simp only [Nat.cast_ofNat] at h
      exact _root_.add_le_add h ht
  | cons b r ih =>
    cases l with
    | nil =>
      rw [sigma_single]
      exact add_nonneg (lower_nonneg _) (add_nonneg (by norm_num) hw)
    | cons y l =>
      have hy : b ≤ y := by
        rcases hm y List.mem_cons_self with hy|hy
        · exact lower_head (List.pairwise_cons.mp hr).2 hy
        · exact (hmax b List.mem_cons_self).trans hy
      have hab := (List.pairwise_cons.mp hr).1 b List.mem_cons_self
      have he' : 31 ∈ b :: r := (List.mem_cons.mp he).resolve_left (by
        have hb := hmax b List.mem_cons_self
        omega)
      have hm' : ∀ d ∈ l, d ∈ r ∨ 31 ≤ d := by
        intro d h
        rcases hm d (List.mem_cons_of_mem _ h) with hm | hm
        · have hy' := (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1 d h
          exact Or.inl ((List.mem_cons.mp hm).resolve_left (by omega))
        · exact Or.inr hm
      rw [List.length_cons, List.drop_succ_cons] at hd ht
      rw [sigma_cons, sigma_cons, add_assoc]
      exact add_le_add (recip_pair_le ha (ha.trans hab) hx hy)
        (ih (ha.trans hab) hy (List.pairwise_cons.mp hl).2 (List.pairwise_cons.mp hr).2
          hm' he' (fun d h => hmax d (List.mem_cons_of_mem _ h)) hd ht)

lemma upper_prefix {n : ℕ} {l : List ℕ} (hs : (1 :: l).Pairwise (· < ·))
    (hd : ∀ d ∈ l, d ∈ n.divisors ∧ 1 < d)
    (hmin : ∀ p ∈ n.primeFactors, 11 ≤ p) (hc : n.primeFactors.card ≤ 7)
    (hu : U n ≤ 39/100000) : sigma (1 :: l) < 1/9 := by
  have hsmall : ∀ z : Fin 31, 11 ≤ z.val → z.val.Prime →
      z.val ∈ ([11,13,17,19,23,29,31] : List ℕ) := by decide
  have hm : ∀ d ∈ l, d ∈ ([11,13,17,19,23,29,31] : List ℕ) ∨ 31 ≤ d := by
    intro d h
    by_cases h31 : 31 ≤ d
    · exact Or.inr h31
    · obtain ⟨h1,hp⟩ := rough_divisor hmin (hd d h).1 (hd d h).2
      exact Or.inl (hsmall ⟨d,by omega⟩ h1 (Nat.mem_primeFactors.mp (hp (by omega))).1)
  obtain ⟨hd,ht⟩ := tail_seven (List.pairwise_cons.mp hs).2 hd hmin hc
  have h := prefix_compare (by norm_num : (0:ℚ) ≤ 39/100000) (by decide : 0 < 1) le_rfl hs
    (by decide) hm (by decide) (by simp) hd (ht.trans hu)
  exact h.trans_lt (by norm_num)

end Consecutive

namespace Consecutive

lemma ds_positive {n : ℕ} (hn : 2 ≤ n) : ∀ d ∈ ds n, 0 < d :=
  fun _ hd => Nat.pos_of_mem_divisors ((ds_mem hn).mp hd)

lemma ds_first {n : ℕ} (hn : 2 ≤ n) :
    ∃ l : List ℕ, ds n = 1 :: l ∧ (1 :: l).Pairwise (· < ·) ∧
      ∀ d ∈ l, d ∈ n.divisors ∧ 1 < d := by
  have h1 := (ds_dvd hn).mpr (one_dvd n)
  have hs := ds_sorted n
  have hp := ds_positive hn
  have hd : ∀ d ∈ ds n, d ∈ n.divisors := fun _ h => (ds_mem hn).mp h
  obtain ⟨x,l,h⟩ := List.exists_cons_of_ne_nil (show ds n ≠ [] from by
    intro e
    rw [e] at h1
    exact List.not_mem_nil h1)
  rw [h] at h1 hs hp hd
  have hx : x = 1 := le_antisymm (lower_head hs h1) (hp x List.mem_cons_self)
  subst x
  exact ⟨l,h,hs,fun d hm => ⟨hd d (List.mem_cons_of_mem _ hm),
    (List.pairwise_cons.mp hs).1 d hm⟩⟩

lemma prime_minimum {n : ℕ} (hn : 2 ≤ n) (hs : sigma (ds n) ≤ 1/8) :
    ∀ p ∈ n.primeFactors, 11 ≤ p := by
  intro p hp
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  have hsub : ∀ d ∈ ([1,p] : List ℕ), d ∈ ds n := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro d (rfl|rfl)
    · exact (ds_dvd hn).mpr (one_dvd _)
    · exact (ds_dvd hn).mpr hpd
  have h : 1 / (p:ℚ) ≤ 1/8 := by
    simpa using (lower_subset (ds_sorted n) (ds_positive hn) (by simp [hpr.one_lt]) hsub).trans hs
  have h8 : 8 ≤ p := by
    have hh := (div_le_iff₀ (Nat.cast_pos.mpr hpr.pos : (0:ℚ) < p)).mp h
    exact_mod_cast (show (8:ℚ) ≤ p by linarith)
  by_contra! h11
  have he : ∀ z : Fin 11, 8 ≤ z.val → ¬ z.val.Prime := by decide
  exact he ⟨p,h11⟩ h8 hpr

lemma candidate_upper {n : ℕ} (hn : 2 ≤ n) (hl : n ≤ 35336848261)
    (hmin : ∀ p ∈ n.primeFactors, 11 ≤ p) : sigma (ds n) ≤ 1/8 := by
  obtain ⟨_,hs,ht,_⟩ := prime_bounds hn hl hmin
  have hu := composite_mass hs ht (composite_bound hn)
  obtain ⟨l,he,hord,hd⟩ := ds_first hn
  rw [he]
  cases l with
  | nil => norm_num
  | cons x l =>
    have h := (full_mass (List.pairwise_cons.mp hord).2 hd).trans (_root_.add_le_add hs hu)
    obtain ⟨hdv, hgt⟩ := hd x List.mem_cons_self
    have hx : 11 ≤ x := (rough_divisor hmin hdv hgt).1
    rw [sigma_cons]
    have h1 := recip_pair_le (by decide : 0 < 1) (by decide : 0 < 11) le_rfl hx
    exact (_root_.add_le_add h1 h).trans (by norm_num)

lemma candidate : a 35336848261 = 8 := by
  have hn : 2 ≤ 35336848261 := by decide
  apply (sigma_eq hn).mpr
  constructor
  · apply lower_sigma (ds_sorted _) (ds_positive hn)
    have hd : ∀ d ∈ ([1,11,13,17,19,23,29,31,37] : List ℕ), d ∣ 35336848261 := by
      decide +kernel
    exact fun d h => (ds_dvd hn).mpr (hd d h)
  · apply candidate_upper hn le_rfl
    intro p hp
    by_contra! h
    have hm : ∀ z : Fin 11, z.val.Prime → ¬ z.val ∣ 35336848261 := by decide +kernel
    exact hm ⟨p,h⟩ (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1

lemma minimal {n : ℕ} (hn : 2 ≤ n) (h : a n = 8) : 35336848261 ≤ n := by
  by_contra! hl
  obtain ⟨hlo,hhi⟩ := (sigma_eq hn).mp h
  have hp := prime_minimum hn hhi
  obtain ⟨_,_,ht,hc⟩ := prime_bounds hn hl.le hp
  obtain ⟨hc,hs⟩ := hc hl
  have hu := composite_mass_small hs ht (composite_bound hn)
  obtain ⟨l,he,hord,hd⟩ := ds_first hn
  rw [he] at hlo
  exact (upper_prefix hord hd hp hc hu).not_ge hlo.le

end Consecutive

namespace OpenProblemsAttempt

theorem solution : IsLeast {x : ℕ | 2 ≤ x ∧ a x = 8}
      (Nat.kthPrimorial 12 / Nat.kthPrimorial (Nat.primeCounting' 8)) := by
  rw [Consecutive.primorial_eval]
  exact ⟨⟨by decide,Consecutive.candidate⟩, fun _ h => Consecutive.minimal h.1 h.2⟩

end OpenProblemsAttempt

