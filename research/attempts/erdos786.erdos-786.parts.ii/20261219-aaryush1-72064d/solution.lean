import FormalConjectures.ErdosProblems.«786»

/-!
# Products of different cardinalities in dense sets

At arbitrarily large cutoffs N a fixed positive fraction of [1,N]
must be missing if equal products of distinct elements always have
equal lengths. This gives a common obstruction to both questions
in Erdős 786.

A prime is good when nearly all of its multiples belong to the set.
Cauchy–Schwarz bounds the reciprocal mass of the bad primes, and
likewise for primes extending a good multiplier. A sequence of eight
extensions gives a member with only small good prime factors.

For each factor, reduce its ratio to one by adding two auxiliary
primes from intervals of comparable logarithmic width. This produces
an equality of products with one extra factor. We keep the elements
of each product distinct by avoiding every previously used element.
-/

open Erdos786
open Erdos786.erdos_786
open Erdos786.erdos_786.parts
open Filter Real
open scoped Topology

namespace OpenProblemsAttempt

open Finset
set_option maxHeartbeats 1500000

private noncomputable def miss786 (A : Set ℕ) (N a : ℕ) : ℕ := by
  classical
  exact ((Icc 1 (N/a)).filter fun n => a*n ∉ A).card

private def Good786 (A : Set ℕ) (N K a : ℕ) : Prop := K*a*miss786 A N a ≤ N

private def bin786 (j : ℕ) : Finset ℕ :=
  (Ioc (16^j) (16^(j+1))).filter Nat.Prime

private noncomputable def weight786 (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1/(p:ℝ)

private def Ratio786 (A : Set ℕ) (T a b l : ℕ) : Prop :=
  ∀ F : Finset ℕ, F.card + 2*l ≤ T →
    ∃ S U : Finset ℕ, (S : Set ℕ) ⊆ A ∧ (U : Set ℕ) ⊆ A ∧
      Disjoint F S ∧ Disjoint F U ∧ S.card = U.card ∧ S.card ≤ l ∧
        a*S.prod id = b*U.prod id

/- ## Pairing prime intervals outside a small exceptional set -/

/-- The underlying tolerance decreases quadratically when the index rises. -/
private noncomputable def K786 : ℕ → ℕ :=
  Nat.rec (10^6) (fun _ K => 10^10*K^2)

private theorem Kstep786 (i : ℕ) : K786 (i+1) = 10^10*(K786 i)^2 := rfl

private theorem Kpos786 (i : ℕ) : 0 < K786 i := by
  induction i with
  | zero => exact (show 0 < 10^6 by decide)
  | succ i ih => rw [Kstep786]; positivity

private theorem Kmono786 : Monotone K786 := by
  apply monotone_nat_of_le_succ
  intro i
  rw [Kstep786, sq]
  have := Kpos786 i
  exact (Nat.le_mul_of_pos_right _ this).trans (Nat.le_mul_of_pos_left _ (by decide))

private theorem loosen786 {A : Set ℕ} {N a K L : ℕ}
    (h : Good786 A N K a) (hl : L ≤ K) : Good786 A N L a :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)).trans h

private def Mass786 (h : ℕ) : Prop :=
  ∀ j : ℕ, h ≤ j → j < 10*h → 1 ≤ 1000000*(h:ℝ)*weight786 (bin786 j)

private theorem weight_mono786 {P S : Finset ℕ} (hp : P ⊆ S) :
    weight786 P ≤ weight786 S :=
  sum_le_sum_of_subset_of_nonneg hp (fun _ _ _ => by positivity)

private theorem weight_union786 (P S : Finset ℕ) :
    weight786 (P ∪ S) ≤ weight786 P + weight786 S := by
  unfold weight786
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => by positivity))

private theorem spent786 (h : ℕ) (P J : Finset ℕ) (hm : Mass786 h)
    (f : ℕ → ℕ) (hf : StrictMono f) (hf' : ∀ j ∈ J, h ≤ f j ∧ f j < 10*h)
    (hblocked : ∀ j ∈ J, bin786 (f j) ⊆ P) :
    (J.card : ℝ) ≤ 1000000*(h:ℝ)*weight786 P := by
  let s (j : ℕ) := bin786 (f j)
  have hd : (J : Set ℕ).PairwiseDisjoint s := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hi hj
    obtain ⟨hi, hi'⟩ := mem_Ioc.mp (mem_filter.mp hi).1
    obtain ⟨hj, hj'⟩ := mem_Ioc.mp (mem_filter.mp hj).1
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj.not_ge (hi'.trans (Nat.pow_le_pow_right (by decide) (hf h)))
    · exact hi.not_ge (hj'.trans (Nat.pow_le_pow_right (by decide) (hf h)))
  have hsub : J.biUnion s ⊆ P := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
    exact hblocked j hj hx
  calc
    (J.card : ℝ) = ∑ _ ∈ J, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ J, 1000000*(h:ℝ)*weight786 (s j) :=
      sum_le_sum (fun j hj => hm _ (hf' j hj).1 (hf' j hj).2)
    _ = 1000000*(h:ℝ)*weight786 (J.biUnion s) := by
      rw [← mul_sum]
      unfold weight786
      rw [sum_biUnion hd]
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_mono786 hsub) (by positivity)

/-- A small exceptional prime mass cannot spoil every pair of bins with
a fixed offset. The offset zero case takes the same prime twice. -/
private theorem pick786 (h u d : ℕ) (hh : 0 < h) (hu : h ≤ u)
    (ht : u+h+d ≤ 10*h) (hm : Mass786 h) (P : Finset ℕ)
    (hp : 10000000*weight786 P ≤ 1) :
    ∃ j ∈ Ico u (u+h), ∃ q ∈ bin786 j, q ∉ P ∧
      ∃ r ∈ bin786 (j+d), r ∉ P ∧ q ≤ r := by
  classical
  let J := Ico u (u+h)
  let F := J.filter fun j => bin786 j ⊆ P
  by_contra hx
  have hF := spent786 h P F hm id strictMono_id (by
    intro j hj
    obtain ⟨hj, hj'⟩ := mem_Ico.mp (mem_filter.mp hj).1
    simp only [id_eq]
    omega) (fun _ hj => (mem_filter.mp hj).2)
  have hG := spent786 h P (J \ F) hm (fun j => j+d) (by
    intro i j h
    exact Nat.add_lt_add_right h d) (by
    intro j hj
    obtain ⟨hj, hj'⟩ := mem_Ico.mp (mem_sdiff.mp hj).1
    omega) (by
    intro j hj
    obtain ⟨hj, hj'⟩ := mem_sdiff.mp hj
    have he : ¬ bin786 j ⊆ P := fun h => hj' (mem_filter.mpr ⟨hj, h⟩)
    obtain ⟨q, hq, hq'⟩ := not_subset.mp he
    intro r hr
    by_contra hr'
    apply hx
    refine ⟨j, hj, q, hq, hq', ?_⟩
    by_cases hz : d = 0
    · exact ⟨q, by simpa [hz] using hq, hq', le_rfl⟩
    · have hqj := (mem_Ioc.mp (mem_filter.mp hq).1).2
      have hrj := (mem_Ioc.mp (mem_filter.mp hr).1).1
      exact ⟨r, hr, hr', hqj.trans ((Nat.pow_le_pow_right (by decide)
        (show j+1 ≤ j+d by omega)).trans hrj.le)⟩)
  have he : ((J \ F).card : ℝ) + F.card = h := by
    have hcard := card_sdiff_add_card_eq_card (show F ⊆ J from filter_subset _ _)
    have hc : #J = h := by simp [J]
    exact_mod_cast hcard.trans hc
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  nlinarith only [hF, hG, he, hh', mul_le_mul_of_nonneg_left hp hh'.le]

/- ## Chebyshev estimates -/

/-- Chebyshev's lower bound yields a linear lower bound at large integral arguments. -/
private theorem thetaLarge786 :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / 4 ≤ Chebyshev.theta n := by
  have hlog : ∀ᶠ x : ℝ in atTop, log x ≤ (1 / 16) * √x := by
    filter_upwards [(isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
      (show (0 : ℝ) < 1 / 16 by norm_num)] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg _)] at hx
    exact (le_abs_self _).trans hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlog, eventually_ge_atTop 2] with n hn h2
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
  have hnext : log ((n : ℝ) + 1) ≤ 2 * log n := by
    have h := log_le_log (by positivity : 0 < (n : ℝ) + 1)
      (show (n : ℝ) + 1 ≤ (n : ℝ)^2 by nlinarith only [hn2])
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by linarith only [hn2])
  have hl : log n ≤ √(n : ℝ) * log n := le_mul_of_one_le_left (Real.log_natCast_nonneg _) hs
  have hsmall := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (n : ℝ))
  have hc : 1 / 2 ≤ log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]
  have hn0 : (0 : ℝ) ≤ n := by positivity
  apply le_trans _ (Chebyshev.theta_ge n)
  linarith only [mul_le_mul_of_nonneg_left hc hn0, hnext, hl, hsmall, Real.sq_sqrt hn0]

private theorem thetaBin786 (j : ℕ) :
    Chebyshev.theta (↑(16^j : ℕ)) + (∑ p ∈ bin786 j, log p) =
      Chebyshev.theta (↑(16^(j+1) : ℕ)) := by
  simp only [Chebyshev.theta, Nat.floor_natCast, bin786, sum_filter]
  exact Finset.sum_Ioc_consecutive _ (Nat.zero_le _)
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))

private theorem bins786 :
    ∀ᶠ h : ℕ in atTop, ∀ j : ℕ, h ≤ j → j < 10*h →
      1 ≤ 1000000*(h:ℝ)*weight786 (bin786 j) := by
  have hlarge : ∀ᶠ j : ℕ in atTop, (16 : ℝ)^j / 4 ≤ Chebyshev.theta ((16 : ℝ)^j) := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
      (show (1 : ℕ) < 16 by norm_num)).eventually thetaLarge786] with j hj
    push_cast at hj
    exact hj
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hlarge
  filter_upwards [eventually_ge_atTop J] with h hh
  intro j hj hj'
  have hx : 0 < (16 : ℝ)^j := by positivity
  have hl := hJ (j + 1) (by omega)
  have hu := Chebyshev.theta_le_log4_mul_x hx.le
  have ht := thetaBin786 j
  push_cast at ht
  have h4 : log 4 ≤ 3 := by linarith only [log_le_sub_one_of_pos (x := 4) (by norm_num)]
  -- For x = 16^j the two estimates give θ(16x) ≥ 4x and θ(x) ≤ 3x.
  have hsum : (16 : ℝ)^j ≤ ∑ p ∈ bin786 j, log p := by
    rw [pow_succ] at hl ht
    linarith only [hl, hu, ht, mul_le_mul_of_nonneg_right h4 hx.le]
  have hlog : log ((16 : ℝ)^(j+1)) ≤ 150 * h := by
    rw [Real.log_pow]
    have hh1 : ((j+1 : ℕ) : ℝ) ≤ 10 * h := by exact_mod_cast Nat.succ_le_of_lt hj'
    have h16 := log_le_sub_one_of_pos (x := 16) (by norm_num)
    linarith only [hh1, mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg (α := ℝ) (j+1))]
  -- Each p in the bin satisfies p log p ≤ 2400 h x.
  apply (mul_le_mul_iff_right₀ hx).mp
  rw [mul_one, ← mul_assoc, weight786, mul_sum]
  apply hsum.trans
  refine sum_le_sum fun p hp => ?_
  have hpos : (0 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
  have hp' : (p : ℝ) ≤ (16 : ℝ)^(j+1) := by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hp).1).2
  rw [mul_one_div, le_div_iff₀ hpos]
  calc
    _ ≤ 150 * h * ((16 : ℝ)^(j+1)) :=
      mul_le_mul ((log_le_log hpos hp').trans hlog) hp' hpos.le (by positivity)
    _ ≤ _ := by
      rw [pow_succ]
      linarith only [show 0 ≤ (h : ℝ) * 16^j by positivity]

/- ## A second moment bound for missing multiples -/

private noncomputable def skips786 (A : Set ℕ) (N a : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 (N/a)).filter fun n => a*n ∉ A

private noncomputable def hits786 (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, if p ∣ n then 1 else 0

private theorem countMul786 (N a d : ℕ) (hd : 0 < d)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 (N/a)) :
    (a : ℝ) * (∑ n ∈ S, if d ∣ n then (1 : ℝ) else 0) ≤ N * (1/(d : ℝ)) := by
  have hc : (S.filter fun n => d ∣ n).card ≤ N/a/d := by
    rw [← Nat.Ioc_filter_dvd_card_eq_div]
    apply card_le_card
    intro n hn
    obtain ⟨hnS, hdvd⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Ioc.mpr (mem_Icc.mp (hS hnS)), hdvd⟩
  rw [sum_boole, ← mul_div_assoc, mul_one, le_div_iff₀ (by exact_mod_cast hd)]
  norm_cast
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left a ((Nat.le_div_iff_mul_le hd).mp hc)).trans (Nat.mul_div_le N a)

-- Multiplication by p injects the misses for ap into the misses for a divisible by p.
private theorem badPrime786 (A : Set ℕ) (N K a p : ℕ) (hp : 0 < p)
    (hb : ¬ Good786 A N K (a*p)) :
    (N : ℝ) * (1/(p : ℝ)) ≤ K * (a : ℝ) *
      (∑ n ∈ skips786 A N a, if p ∣ n then (1 : ℝ) else 0) := by
  classical
  have hc : miss786 A N (a*p) ≤ ((skips786 A N a).filter fun n => p ∣ n).card := by
    unfold miss786
    refine card_le_card_of_injOn (fun n => p*n) ?_ ?_
    · intro n hn
      obtain ⟨hi, hA⟩ := mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hi
      rw [← Nat.div_div_eq_div_mul] at hn₂
      refine mem_filter.mpr ⟨?_, Nat.dvd_mul_right p n⟩
      unfold skips786
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hn₁, ?_⟩, ?_⟩
      · change p*n ≤ N/a
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hp).mp hn₂
      · rwa [← Nat.mul_assoc]
    · exact fun _ _ _ _ heq => Nat.mul_left_cancel hp heq
  rw [sum_boole, ← mul_div_assoc, mul_one, div_le_iff₀ (by exact_mod_cast hp)]
  norm_cast
  unfold Good786 at hb
  exact (le_of_not_ge hb).trans ((Nat.mul_le_mul_left (K * (a*p)) hc).trans_eq (by ring))

private theorem badFirst786 (A : Set ℕ) (N K a : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime) (hb : ∀ p ∈ P, ¬ Good786 A N K (a*p)) :
    (N : ℝ) * weight786 P ≤ K * (a : ℝ) * ∑ n ∈ skips786 A N a, hits786 P n := by
  unfold hits786 weight786
  rw [sum_comm, mul_sum, mul_sum]
  exact sum_le_sum fun p hP => badPrime786 A N K a p (hp p hP).pos (hb p hP)

-- On the diagonal use the exact single-prime count. Off it use coprimality.
private theorem countPair786 (N a p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 (N/a)) :
    (a : ℝ) * (∑ n ∈ S, (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then 1 else 0)) ≤
      (N : ℝ) * ((if p = q then 1/(q : ℝ) else 0) + 1/(p : ℝ) * (1/(q : ℝ))) := by
  simp only [ite_mul, one_mul, zero_mul, ← ite_and]
  by_cases he : p = q
  · subst q
    simp only [and_self, if_true]
    exact (countMul786 N a p hp.pos S hS).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  · have hd : ∀ n : ℕ, (p ∣ n ∧ q ∣ n) ↔ p*q ∣ n := by
      intro n
      exact ⟨fun h => ((Nat.coprime_primes hp hq).mpr he).mul_dvd_of_dvd_of_dvd h.1 h.2,
        fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩⟩
    simp only [hd, if_neg he, zero_add, one_div_mul_one_div, ← Nat.cast_mul]
    exact countMul786 N a (p*q) (Nat.mul_pos hp.pos hq.pos) S hS

private theorem badSecond786 (N a : ℕ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (S : Finset ℕ) (hS : S ⊆ Icc 1 (N/a)) :
    (a : ℝ) * (∑ n ∈ S, hits786 P n ^ 2) ≤ (N : ℝ) * (weight786 P + weight786 P ^ 2) := by
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, (a : ℝ) * (∑ n ∈ S,
          (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then 1 else 0)) := by
        simp only [hits786, sq, sum_mul]
        simp only [mul_sum]
        rw [sum_comm (s := S)]
        exact sum_congr rfl fun p _ => sum_comm
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (N : ℝ) *
          ((if p = q then 1/(q : ℝ) else 0) + 1/(p : ℝ) * (1/(q : ℝ))) :=
        sum_le_sum fun p h₁ => sum_le_sum fun q h₂ =>
          countPair786 N a p q (hp p h₁) (hp q h₂) S hS
    _ = (N : ℝ) * (∑ p ∈ P, (1/(p : ℝ) + 1/(p : ℝ) * weight786 P)) := by
        rw [mul_sum]
        refine sum_congr rfl fun p hP => ?_
        rw [← mul_sum, sum_add_distrib, sum_ite_eq, if_pos hP, ← mul_sum]
        rfl
    _ = _ := by rw [sum_add_distrib, ← sum_mul, sq]; rfl

private theorem bad786 (A : Set ℕ) (N K a : ℕ) (hN : 0 < N) (hK : 0 < K) (ha : 0 < a)
    (h : Good786 A N (10^10*K^2) a)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (hb : ∀ p ∈ P, ¬ Good786 A N K (a*p)) :
    100000000 * weight786 P ≤ 1 := by
  classical
  let S := skips786 A N a
  let Y := weight786 P
  have hS : S ⊆ Icc 1 (N/a) := filter_subset _ _
  have h₁ : (N : ℝ) * Y ≤ K * (a : ℝ) * ∑ n ∈ S, hits786 P n :=
    badFirst786 A N K a P hp hb
  have h₂ : (a : ℝ) * (∑ n ∈ S, hits786 P n ^ 2) ≤ N * (Y + Y ^ 2) :=
    badSecond786 N a P hp S hS
  have h₃ : (10 : ℝ)^10 * (K : ℝ)^2 * a * S.card ≤ N := by
    change (10 : ℝ)^10 * (K : ℝ)^2 * a * miss786 A N a ≤ N
    unfold Good786 at h
    exact_mod_cast h
  have h₄ : (∑ n ∈ S, hits786 P n)^2 ≤ (S.card : ℝ) * ∑ n ∈ S, hits786 P n ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (hits786 P)
  change 100000000 * Y ≤ 1
  by_contra! hy
  have hy₀ : 0 < Y := by linarith only [hy]
  -- The two factors of a cancel the two normalizations for the size N/a.
  have hu : (10 : ℝ)^10 * Y^2 ≤ Y + Y^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (N : ℝ)^2 by positivity)
    calc
      _ = (10 : ℝ)^10 * (N * Y)^2 := by ring
      _ ≤ (10 : ℝ)^10 * (K * (a : ℝ) * (∑ n ∈ S, hits786 P n))^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ _) (by positivity)
      _ = (10 : ℝ)^10 * (K * (a : ℝ))^2 * (∑ n ∈ S, hits786 P n)^2 := by ring
      _ ≤ (10 : ℝ)^10 * (K * (a : ℝ))^2 *
            (S.card * (∑ n ∈ S, hits786 P n ^ 2)) :=
        mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ = ((10 : ℝ)^10 * (K : ℝ)^2 * a * S.card) *
            (a * (∑ n ∈ S, hits786 P n ^ 2)) := by ring
      _ ≤ (N : ℝ) * (N * (Y + Y^2)) := mul_le_mul h₃ h₂ (by positivity) (by positivity)
      _ = _ := by ring
  linarith only [hu, mul_lt_mul_of_pos_right hy hy₀, sq_nonneg Y]

/- ## The finite exceptional sets -/

private noncomputable def forbidden786 (A : Set ℕ) (N a i : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 N).filter fun p => p.Prime ∧ ¬Good786 A N (K786 i) (a*p)

private def Small786 (A : Set ℕ) (N : ℕ) : Prop :=
  ∀ a i : ℕ, 0 < a → Good786 A N (K786 (i+1)) a →
    100000000 * weight786 (forbidden786 A N a i) ≤ 1

private theorem small786 (A : Set ℕ) (N : ℕ) (hN : 0 < N) :
    Small786 A N := by
  classical
  intro a i ha hg
  apply bad786 A N (K786 i) a hN (Kpos786 i) ha hg
  · exact fun _ hp => (mem_filter.mp hp).2.1
  · exact fun _ hp => (mem_filter.mp hp).2.2

/- ## Matching ratios in two intervals -/

private theorem usable786 {A : Set ℕ} {N a i p : ℕ}
    (hp : p.Prime) (hl : p ≤ N) (hn : p ∉ forbidden786 A N a i) :
    Good786 A N (K786 i) (a*p) := by
  classical
  by_contra h
  exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos, hl⟩, hp, h⟩)

private theorem one786 {A : Set ℕ} {N i p : ℕ}
    (hp : p.Prime) (hl : p ≤ N) (hn : p ∉ forbidden786 A N 1 i) :
    Good786 A N (K786 i) p := by
  simpa only [one_mul] using usable786 hp hl hn

private theorem bridge786 (A : Set ℕ) (N h : ℕ) (hh : 0 < h) (hm : Mass786 h)
    (hN : 16^(10*h) ≤ N) (hs : Small786 A N) (hA : Good786 A N (K786 2) 1)
    (i : ℕ) (hi : 1 ≤ i) (hi' : i < 8*h) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (_ha' : a ≤ 16^(10*h)) (_hb' : b ≤ 16^(10*h))
    (hga : Good786 A N (10^22) a) (hgb : Good786 A N (10^22) b) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q ≤ 16^(10*h) ∧ r ≤ 16^(10*h) ∧
      Good786 A N (10^22) q ∧ Good786 A N (10^22) r ∧
      Good786 A N (10^6) (a*q) ∧ Good786 A N (10^6) (b*r) ∧
      q ≤ r ∧ r ≤ 16^i*q ∧ 16^i*q ≤ 256*r := by
  let F := forbidden786 A N 1 1
  let G := forbidden786 A N a 0
  let H := forbidden786 A N b 0
  have hF : 100000000*weight786 F ≤ 1 := hs 1 1 one_pos hA
  have hG : 100000000*weight786 G ≤ 1 := hs a 0 ha hga
  have hH : 100000000*weight786 H ≤ 1 := hs b 0 hb hgb
  have hp : 10000000*weight786 ((F ∪ G) ∪ H) ≤ 1 := by
    linarith [weight_union786 F G, weight_union786 (F ∪ G) H]
  obtain ⟨j, hj, q, hq, hq', r, hr, hr', hqr⟩ :=
    pick786 h h (i-1) hh le_rfl (by omega) hm _ hp
  obtain ⟨_, hj'⟩ := mem_Ico.mp hj
  obtain ⟨hq, hqp⟩ := mem_filter.mp hq
  obtain ⟨hr, hrp⟩ := mem_filter.mp hr
  obtain ⟨hqlo, hqhi⟩ := mem_Ioc.mp hq
  obtain ⟨hrlo, hrhi⟩ := mem_Ioc.mp hr
  have hqm : q ≤ 16^(10*h) := hqhi.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hrm : r ≤ 16^(10*h) := hrhi.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hqN := hqm.trans hN
  have hrN := hrm.trans hN
  refine ⟨q, r, hqp.pos, hrp.pos, hqm, hrm, ?_, ?_, ?_, ?_, hqr, ?_, ?_⟩
  · exact one786 (A := A) (i := 1) hqp hqN
      (fun x => hq' (mem_union_left _ (mem_union_left _ x)))
  · exact one786 (A := A) (i := 1) hrp hrN
      (fun x => hr' (mem_union_left _ (mem_union_left _ x)))
  · exact usable786 (A := A) (i := 0) hqp hqN
      (fun x => hq' (mem_union_left _ (mem_union_right _ x)))
  · exact usable786 (A := A) (i := 0) hrp hrN (fun x => hr' (mem_union_right _ x))
  · apply hrhi.trans
    rw [show j+(i-1)+1 = i+j by omega, pow_add]
    exact Nat.mul_le_mul_left _ hqlo.le
  · refine (Nat.mul_le_mul_left (16^i) hqhi).trans ?_
    rw [← pow_add, show 256 = 16^2 by decide, show i+(j+1) = 2+(j+(i-1)) by omega,
      pow_add (16:ℕ) 2]
    exact Nat.mul_le_mul_left _ hrlo.le

/- ## A product of eight good primes -/

/-- Every prime factor is small enough to use the ratio bridge, and is
itself a good multiplier. -/
private def Smooth786 (A : Set ℕ) (N h y : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ y → p ≤ 16^(8*h) ∧ Good786 A N (K786 1) p

private theorem smooth_step786 (A : Set ℕ) (N h : ℕ) (hh : 0 < h) (hm : Mass786 h)
    (hN : 16^(8*h) ≤ N) (hs : Small786 A N) (hA : Good786 A N (K786 2) 1)
    (a i : ℕ) (ha : 0 < a) (hg : Good786 A N (K786 (i+1)) a) :
    ∃ p : ℕ, p.Prime ∧ 16^(7*h) ≤ p ∧ p ≤ 16^(8*h) ∧
      Good786 A N (K786 1) p ∧ Good786 A N (K786 i) (a*p) := by
  let F := forbidden786 A N 1 1
  let G := forbidden786 A N a i
  have hF : 100000000*weight786 F ≤ 1 := hs 1 1 one_pos hA
  have hG : 100000000*weight786 G ≤ 1 := hs a i ha hg
  have hp : 10000000*weight786 (F ∪ G) ≤ 1 := by
    linarith [weight_union786 F G]
  obtain ⟨j, hj, p, hp, hp', _⟩ :=
    pick786 h (7*h) 0 hh (by omega) (by omega) hm _ hp
  obtain ⟨hj, hj'⟩ := mem_Ico.mp hj
  obtain ⟨hp, hpp⟩ := mem_filter.mp hp
  obtain ⟨hplo, hphi⟩ := mem_Ioc.mp hp
  have hl : p ≤ 16^(8*h) := hphi.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hpN := hl.trans hN
  exact ⟨p, hpp, (Nat.pow_le_pow_right (by decide) hj).trans hplo.le, hl,
    one786 hpp hpN (fun h => hp' (mem_union_left _ h)),
    usable786 hpp hpN (fun h => hp' (mem_union_right _ h))⟩

private theorem smooth_prefix786 (A : Set ℕ) (N h : ℕ) (hh : 0 < h) (hm : Mass786 h)
    (hN : 16^(8*h) ≤ N) (hs : Small786 A N) (hA : Good786 A N (K786 10) 1) :
    ∃ a : ℕ, 16^(56*h) ≤ a ∧ a ≤ 16^(64*h) ∧
      Smooth786 A N h a ∧ Good786 A N (K786 2) a := by
  have hbuild (k : ℕ) (hk : k ≤ 8) :
      ∃ a : ℕ, 16^(k*(7*h)) ≤ a ∧ a ≤ 16^(k*(8*h)) ∧
        Smooth786 A N h a ∧ Good786 A N (K786 (10-k)) a := by
    induction k with
    | zero =>
      refine ⟨1, by simp, by simp, ?_, hA⟩
      exact fun p hp h => absurd (Nat.eq_one_of_dvd_one h) hp.ne_one
    | succ k ih =>
      obtain ⟨a, ha, ha', hsm, hg⟩ := ih (by omega)
      have hpos : 0 < a := lt_of_lt_of_le (by positivity) ha
      have hA' := loosen786 hA (Kmono786 (show 2 ≤ 10 by decide))
      rw [show 10-k = 10-(k+1)+1 by omega] at hg
      obtain ⟨p, hp, hpl, hpr, hgp, hgap⟩ :=
        smooth_step786 A N h hh hm hN hs hA' a _ hpos hg
      refine ⟨a*p, ?_, ?_, ?_, hgap⟩
      · rw [Nat.succ_mul, pow_add]
        exact Nat.mul_le_mul ha hpl
      · rw [Nat.succ_mul, pow_add]
        exact Nat.mul_le_mul ha' hpr
      · intro q hq hqa
        rcases hq.dvd_mul.mp hqa with h | h
        · exact hsm q hq h
        · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
          exact ⟨hpr, hgp⟩
  have hresult := hbuild 8 le_rfl
  rw [show 8*(7*h) = 56*h by ring, show 8*(8*h) = 64*h by ring] at hresult
  exact hresult

/- ## Completing the product with a smooth cofactor -/

private theorem residual786 (A : Set ℕ) (N a : ℕ) (ha : 0 < a) (hle : a ≤ N)
    (hs : Small786 A N) (hA : Good786 A N (K786 2) 1)
    (hg : Good786 A N (K786 2) a) :
    ∃ m ∈ Icc 1 (N/a), a*m ∈ A ∧ ∀ p : ℕ, p.Prime → p ∣ m → Good786 A N (K786 1) p := by
  classical
  let M := N/a
  let P := forbidden786 A N 1 1
  let U := (Icc 1 M).filter fun n => a*n ∉ A
  let V (p : ℕ) := (Ioc 0 M).filter fun n => p ∣ n
  have hm : 0 < M := (Nat.le_div_iff_mul_le ha).mpr (by simpa using hle)
  have hmiss : 2*U.card ≤ M := by
    have hk : 4 ≤ K786 2 :=
      le_trans (show 4 ≤ K786 0 from (show 4 ≤ 10^6 by decide)) (Kmono786 (by decide))
    have hmx : 4*a*U.card ≤ N := loosen786 hg hk
    have hdiv : N < a*(M+1) := Nat.lt_mul_div_succ N ha
    have haux : 4*U.card < M+1 := by
      apply Nat.lt_of_mul_lt_mul_left (a := a)
      rw [← mul_assoc, mul_comm a]
      exact hmx.trans_lt hdiv
    omega
  have hcount : ((P.biUnion V).card : ℝ) ≤ (M:ℝ)*weight786 P := by
    calc
      ((P.biUnion V).card : ℝ) ≤ (↑(∑ p ∈ P, (V p).card) : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := P) (t := V))
      _ = ∑ p ∈ P, (↑(M/p) : ℝ) := by simp [V, Nat.Ioc_filter_dvd_card_eq_div]
      _ ≤ ∑ p ∈ P, (M:ℝ) / p := sum_le_sum (fun _ _ => Nat.cast_div_le)
      _ = (M:ℝ)*weight786 P := by
        unfold weight786
        rw [mul_sum]
        simp [div_eq_mul_inv]
  have hlt : 2*(P.biUnion V).card < M := by
    have hp : 100000000*weight786 P ≤ 1 := hs 1 1 one_pos hA
    have hm' : 0 < (M : ℝ) := by exact_mod_cast hm
    have hx := mul_le_mul_of_nonneg_left hp hm'.le
    have : 2*((P.biUnion V).card : ℝ) < M := by linarith
    exact_mod_cast this
  have hsize : #(U ∪ P.biUnion V) < #(Icc 1 M) := by
    have := card_union_le U (P.biUnion V)
    rw [Nat.card_Icc]
    omega
  obtain ⟨m, hm', hnot⟩ := exists_mem_notMem_of_card_lt_card hsize
  have hmA : a*m ∈ A := by
    by_contra h
    exact hnot (mem_union_left _ (mem_filter.mpr ⟨hm', h⟩))
  refine ⟨m, hm', hmA, ?_⟩
  intro p hp hd
  have hpm := Nat.le_of_dvd (show 0 < m from (mem_Icc.mp hm').1) hd
  have hpn : p ≤ N := hpm.trans ((mem_Icc.mp hm').2.trans (Nat.div_le_self _ _))
  apply one786 hp hpn
  intro hf
  exact hnot (mem_union_right _ (mem_biUnion.mpr ⟨p, hf,
    mem_filter.mpr ⟨mem_Ioc.mpr (mem_Icc.mp hm'), hd⟩⟩))

private theorem smooth_member786 (A : Set ℕ) (N h : ℕ) (hh : 0 < h) (hm : Mass786 h)
    (hN : N = 16^(64*h)) (hs : Small786 A N) (hA : Good786 A N (K786 10) 1) :
    ∃ y ∈ A, 0 < y ∧ y ≤ N ∧ Smooth786 A N h y := by
  have hle : 16^(8*h) ≤ N := hN ▸ Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨a, ha, ha', hsm, hg⟩ := smooth_prefix786 A N h hh hm hle hs hA
  have hap : 0 < a := lt_of_lt_of_le (by positivity) ha
  obtain ⟨m, hm, hmA, hgood⟩ := residual786 A N a hap (ha'.trans_eq hN.symm)
    hs (loosen786 hA (Kmono786 (by decide))) hg
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm
  have hprod := (Nat.le_div_iff_mul_le hap).mp hhi
  have hmp : m ≤ 16^(8*h) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 16^(56*h) by positivity)
    rw [← pow_add, show 8*h+56*h = 64*h by omega, ← hN]
    exact (Nat.mul_le_mul_left _ ha).trans hprod
  refine ⟨a*m, hmA, Nat.mul_pos hap hlo, by rwa [mul_comm], ?_⟩
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact hsm p hp h
  · exact ⟨(Nat.le_of_dvd hlo h).trans hmp, hgood p hp h⟩

/- ## Representing ratios while avoiding previously used terms -/

private theorem compose786 {A : Set ℕ} {T a b c d l k : ℕ}
    (hab : Ratio786 A T a b l) (hcd : Ratio786 A T c d k) :
    Ratio786 A T (a*c) (b*d) (l+k) := by
  intro F hF
  obtain ⟨S, U, hS, hU, hFS, hFU, hSU, hl, hp⟩ := hab F (by omega)
  have hG : (F ∪ S ∪ U).card + 2*k ≤ T := by
    have h₁ := card_union_le F S
    have h₂ := card_union_le (F ∪ S) U
    omega
  obtain ⟨V, W, hV, hW, hGV, hGW, hVW, hk, hp'⟩ := hcd _ hG
  rw [disjoint_union_left, disjoint_union_left] at hGV hGW
  refine ⟨S ∪ V, U ∪ W, ?_, ?_, disjoint_union_right.mpr ⟨hFS, hGV.1.1⟩,
    disjoint_union_right.mpr ⟨hFU, hGW.1.1⟩, ?_, ?_, ?_⟩
  · rw [coe_union]
    exact Set.union_subset hS hV
  · rw [coe_union]
    exact Set.union_subset hU hW
  · rw [card_union_of_disjoint hGV.1.2, card_union_of_disjoint hGW.2, hSU, hVW]
  · rw [card_union_of_disjoint hGV.1.2]
    exact Nat.add_le_add hl hk
  · rw [prod_union hGV.1.2, prod_union hGW.2]
    calc
      _ = (a*S.prod id) * (c*V.prod id) := by ac_rfl
      _ = (b*U.prod id) * (d*W.prod id) := by rw [hp, hp']
      _ = _ := by ac_rfl

/-- When the multipliers are comparable, one common index suffices. -/
private theorem ratioClose786 {A : Set ℕ} {N T M a b : ℕ}
    (hT : 1 ≤ T) (hN : 100*T*M^2 ≤ N) (hb : 0 < b) (hba : b ≤ a)
    (haM : a ≤ M^2) (hab : a ≤ 4096*b)
    (hga : Good786 A N (10^6) a) (hgb : Good786 A N (10^6) b) :
    Ratio786 A T a b 1 := by
  classical
  intro F hF
  suffices ∃ n : ℕ, b*n ∈ A ∧ a*n ∈ A ∧ b*n ∉ F ∧ a*n ∉ F by
    obtain ⟨n, hbn, han, hbF, haF⟩ := this
    refine ⟨{b*n}, {a*n}, ?_, ?_, disjoint_singleton_right.mpr hbF,
      disjoint_singleton_right.mpr haF, rfl, le_rfl, ?_⟩
    · simpa only [coe_singleton, Set.singleton_subset_iff] using hbn
    · simpa only [coe_singleton, Set.singleton_subset_iff] using han
    · simp only [prod_singleton, id_eq]
      ac_rfl
  by_contra h
  let D (x : ℕ) := (Icc 1 (N/x)).filter fun n => x*n ∉ A
  let R (x : ℕ) := (Icc 1 (N/x)).filter fun n => x*n ∈ F
  have hout {x n : ℕ} (hx : n ∈ Icc 1 (N/x)) (hn : n ∉ D x ∪ R x) :
      x*n ∈ A ∧ x*n ∉ F := by
    simpa [D, R, hx] using hn
  have hcover : Icc 1 (N/a) ⊆ (D a ∪ R a) ∪ (D b ∪ R b) := by
    intro n hn
    have hnb : n ∈ Icc 1 (N/b) :=
      mem_Icc.mpr ⟨(mem_Icc.mp hn).1, (mem_Icc.mp hn).2.trans (Nat.div_le_div_left hba hb)⟩
    by_contra hno
    rw [mem_union, not_or] at hno
    obtain ⟨han, haF⟩ := hout hn hno.1
    obtain ⟨hbn, hbF⟩ := hout hnb hno.2
    exact h ⟨n, hbn, han, hbF, haF⟩
  have hbound (x : ℕ) (hx : 0 < x) : (D x ∪ R x).card ≤ miss786 A N x + F.card := by
    refine (card_union_le _ _).trans (Nat.add_le_add (le_refl _) ?_)
    apply card_le_card_of_injOn (x * ·)
    · exact fun _ hn => (mem_filter.mp hn).2
    · exact fun _ _ _ _ he => Nat.mul_left_cancel hx he
  have ha := hb.trans_le hba
  have hcount : N/a ≤ miss786 A N a + miss786 A N b + 2*T := by
    have hc := (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (hbound a ha) (hbound b hb)))
    rw [Nat.card_Icc] at hc
    omega
  have hbig := (Nat.lt_mul_div_succ N ha).trans_le
    (Nat.mul_le_mul_left a (Nat.add_le_add_right hcount 1))
  unfold Good786 at hga hgb
  linarith only [hbig, hga, hgb, Nat.mul_le_mul_right (miss786 A N b) hab,
    Nat.le_mul_of_pos_right a hT, Nat.mul_le_mul_right T haM, hN]

private theorem ratioExtend786 {A : Set ℕ} {T a b l k : ℕ}
    (h : Ratio786 A T a b l) (hl : l ≤ k) : Ratio786 A T a b k := by
  intro F hF
  obtain ⟨S, U, hS, hU, hFS, hFU, hSU, hc, hp⟩ := h F (by omega)
  exact ⟨S, U, hS, hU, hFS, hFU, hSU, hc.trans hl, hp⟩

private theorem ratio786 (A : Set ℕ) (N T M : ℕ) (hT : 1 ≤ T) (hM : 0 < M)
    (hN : 100*T*M^2 ≤ N) (L : ℕ)
    (hbridge : ∀ i : ℕ, 1 ≤ i → i < L → ∀ a b : ℕ, 0 < a → 0 < b → a ≤ M → b ≤ M →
      Good786 A N (10^22) a → Good786 A N (10^22) b →
      ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ q ≤ M ∧ r ≤ M ∧
        Good786 A N (10^22) q ∧ Good786 A N (10^22) r ∧
        Good786 A N (10^6) (a*q) ∧ Good786 A N (10^6) (b*r) ∧
        q ≤ r ∧ r ≤ 16^i*q ∧ 16^i*q ≤ 256*r) :
    ∀ i ≤ L, ∀ a b : ℕ, 0 < b → b ≤ a → a ≤ M → a ≤ 16^i*b →
      Good786 A N (10^22) a → Good786 A N (10^22) b →
      Ratio786 A T a b (i+1) := by
  have weaken {x : ℕ} (h : Good786 A N (10^22) x) : Good786 A N (10^6) x :=
    (Nat.mul_le_mul_right (miss786 A N x)
      (Nat.mul_le_mul_right x (show (10:ℕ)^6 ≤ 10^22 by norm_num))).trans h
  have hMM : M ≤ M^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right M hM
  intro i
  induction i with
  | zero =>
    intro _ a b hb hba haM hab hga hgb
    simp only [pow_zero, one_mul] at hab
    exact ratioClose786 hT hN hb hba (haM.trans hMM) (by omega) (weaken hga) (weaken hgb)
  | succ i ih =>
    intro hi a b hb hba haM hab hga hgb
    by_cases hi0 : i = 0
    · subst i
      simp only [zero_add, pow_one] at hab
      exact ratioExtend786 (ratioClose786 hT hN hb hba (haM.trans hMM)
        (by omega) (weaken hga) (weaken hgb)) (by omega)
    by_cases hshort : a ≤ 16^i*b
    · exact ratioExtend786 (ih (by omega) a b hb hba haM hshort hga hgb) (by omega)
    obtain ⟨q, r, hq, hr, hqM, hrM, hgq, hgr, hgaq, hgbr, hqr, hrq, hscale⟩ :=
      hbridge i (by omega) hi a b (hb.trans_le hba) hb haM (hba.trans haM) hga hgb
    have hlo : b*r ≤ a*q := calc
      b*r ≤ b*(16^i*q) := Nat.mul_le_mul_left b hrq
      _ = 16^i*b*q := by ac_rfl
      _ ≤ a*q := Nat.mul_le_mul_right q (by omega)
    have hhi : a*q ≤ 4096*(b*r) := calc
      a*q ≤ (16^(i+1)*b)*q := Nat.mul_le_mul_right q hab
      _ = 16*b * (16^i*q) := by rw [pow_succ]; ac_rfl
      _ ≤ 16*b * (256*r) := Nat.mul_le_mul_left _ hscale
      _ = 4096*(b*r) := by ring
    have hsize : a*q ≤ M^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul haM hqM
    have h₁ := ratioClose786 hT hN (Nat.mul_pos hb hr) hlo hsize hhi hgaq hgbr
    have h₂ := ih (by omega) r q hq hqr hrM hrq hgr hgq
    intro F hF
    obtain ⟨S, U, hS, hU, hFS, hFU, hSU, hc, hp⟩ := compose786 h₁ h₂ F (by omega)
    refine ⟨S, U, hS, hU, hFS, hFU, hSU, by omega, ?_⟩
    apply Nat.mul_left_cancel (Nat.mul_pos hq hr)
    calc
      _ = (a*q*r)*S.prod id := by ac_rfl
      _ = (b*r*q)*U.prod id := hp
      _ = _ := by ac_rfl

/- ## A uniform obstruction at geometric cutoffs -/

private theorem product786 (A : Set ℕ) (N h T : ℕ)
    (hpr : ∀ p : ℕ, 0 < p → p ≤ 16^(8*h) → Good786 A N (K786 1) p →
      Ratio786 A T p 1 (8*h+1))
    (k y : ℕ) (hy : 0 < y) (hle : y ≤ 2^k) (hs : Smooth786 A N h y) :
    Ratio786 A T y 1 (k*(8*h+1)) := by
  induction k generalizing y with
  | zero =>
    have he : y = 1 := by simp only [pow_zero] at hle; omega
    subst y
    intro F _
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp, rfl, by simp, rfl⟩
  | succ k ih =>
    by_cases he : y = 1
    · subst y
      intro F _
      exact ⟨∅, ∅, by simp, by simp, by simp, by simp, rfl, by simp, rfl⟩
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨h₁, h₂⟩ := hs p hp hd
    obtain ⟨z, rfl⟩ := hd
    have hz : 0 < z := Nat.pos_of_ne_zero (by rintro rfl; simp at hy)
    have hz' : z ≤ 2^k := by
      have hsz := (Nat.mul_le_mul_right z hp.two_le).trans hle
      rw [pow_succ'] at hsz
      exact Nat.le_of_mul_le_mul_left hsz (by decide)
    have hsz : Smooth786 A N h z := fun q hq hd =>
      hs q hq (dvd_mul_of_dvd_right hd _)
    have hx := compose786 (hpr p hp.pos h₁ h₂) (ih z hz hz' hsz)
    rw [one_mul, add_comm, ← Nat.succ_mul] at hx
    exact hx

private theorem capacity786 (h : ℕ) (hh : 0 < h) :
    1+2*(256*h*(8*h+1)) ≤ 16^(20*h) := by
  have hp : h ≤ 16^h := (Nat.lt_pow_self (by decide : 1 < 16)).le
  calc
    1+2*(256*h*(8*h+1)) ≤ 16^4*(h*h) := by nlinarith
    _ ≤ 16^4*(16^h * 16^h) := by gcongr
    _ = 16^(4+(h+h)) := by rw [pow_add, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

private theorem obstruction786 (A : Set ℕ) (N h : ℕ) (hh : 0 < h) (hm : Mass786 h)
    (hN : N = 16^(64*h)) (hs : Small786 A N) (hA : Good786 A N (K786 10) 1) :
    ¬ Erdos786.Set.IsMulCardSet A := by
  intro hbad
  let T := 16^(20*h)
  let M := 16^(10*h)
  have hT : 1 ≤ T := by change 0 < T; unfold T; positivity
  have hM : 0 < M := by unfold M; positivity
  have hsize : 100*T*M^2 ≤ N := by
    unfold T M
    rw [hN, ← pow_mul, mul_assoc, ← pow_add]
    refine (Nat.mul_le_mul_right _ (show 100 ≤ 16^2 by decide)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hMN : M ≤ N := by rw [hN]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hbr := bridge786 A N h hh hm hMN hs (loosen786 hA (Kmono786 (by decide)))
  have hra := ratio786 A N T M hT hM hsize (8*h) hbr
  have hpr (p : ℕ) (hp : 0 < p) (hpl : p ≤ 16^(8*h)) (hpg : Good786 A N (K786 1) p) :
      Ratio786 A T p 1 (8*h+1) := by
    apply hra _ le_rfl _ _ one_pos hp
    · exact hpl.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rwa [mul_one]
    · exact hpg
    · exact loosen786 hA (Kmono786 (show 1 ≤ 10 by decide))
  obtain ⟨y, hyA, hy, hle, hsm⟩ := smooth_member786 A N h hh hm hN hs hA
  have hpow : N = 2^(256*h) := by
    rw [hN, show (16 : ℕ) = 2^4 by decide, ← pow_mul, show 4*(64*h) = 256*h by omega]
  have hrel := product786 A N h T hpr (256*h) y hy (hle.trans_eq hpow) hsm
  obtain ⟨S, U, hS, hU, hd, _, he, _, hp⟩ := hrel {y} (by
    rw [card_singleton]
    exact capacity786 _ hh)
  have hyS : y ∉ S := disjoint_singleton_left.mp hd
  have hh' : (↑(insert y S) : Set ℕ) ⊆ A := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hyA
    · exact hS hx
  have hprod : (insert y S).prod id = U.prod id := by
    rw [prod_insert hyS]
    rwa [one_mul] at hp
  have he' := hbad (insert y S) U hh' hU hprod
  rw [card_insert_of_notMem hyS] at he'
  omega

private theorem subsequence786 :
    ∀ᶠ h : ℕ in atTop, ∀ A : Set ℕ, Good786 A (16^(64*h)) (K786 10) 1 →
      ¬ Erdos786.Set.IsMulCardSet A := by
  filter_upwards [bins786, eventually_ge_atTop 1] with h hm hh
  intro A hA
  exact obstruction786 A _ h hh hm rfl (small786 A _ (by positivity)) hA

/- ## Passing to cardinalities -/

private theorem count786 (A : Set ℕ) (N : ℕ) :
    miss786 A N 1 + (A ∩ Set.Icc 1 N).ncard = N := by
  classical
  have hset : A ∩ Set.Icc 1 N = ↑((Icc 1 N).filter fun n => n ∈ A) := by
    ext n
    exact ⟨fun h => mem_filter.mpr ⟨mem_Icc.mpr h.2, h.1⟩,
      fun h => ⟨(mem_filter.mp h).2, mem_Icc.mp (mem_filter.mp h).1⟩⟩
  rw [hset, Set.ncard_coe_finset]
  unfold miss786
  simp only [Nat.div_one, one_mul]
  rw [add_comm, card_filter_add_card_filter_not, Nat.card_Icc]
  omega

private theorem dense786 (A : Set ℕ) (N K : ℕ) (hK : 0 < K) (hN : 2*K ≤ N)
    (hc : (1 - 1/(2*(K:ℝ)))*N ≤ ((A ∩ Set.Icc 1 N).ncard:ℝ)+1) :
    Good786 A N K 1 := by
  let X := miss786 A N 1
  let Y := (A ∩ Set.Icc 1 N).ncard
  have he : (X:ℝ)+Y = N := by exact_mod_cast (count786 A N)
  have hp : 0 < (K:ℝ) := by exact_mod_cast hK
  have hN' : 2*(K:ℝ) ≤ N := by exact_mod_cast hN
  have h : (1 - 1/(2*(K:ℝ)))*N ≤ (Y:ℝ)+1 := hc
  have hh : (X:ℝ)-1 ≤ (N:ℝ)/(2*K) := by
    rw [div_eq_mul_one_div]
    nlinarith
  have hg : (K:ℝ)*X ≤ (N:ℝ) := by
    have hm := (le_div_iff₀ (by positivity : 0 < 2*(K:ℝ))).mp hh
    nlinarith
  unfold Good786
  rw [mul_one]
  exact_mod_cast hg

private theorem threshold786 {K : ℕ} (hk : 0 < K)
    (hf : ∀ᶠ h : ℕ in atTop, ∀ A : Set ℕ, Good786 A (16^(64*h)) K 1 →
      ¬ Erdos786.Set.IsMulCardSet A)
    (hg : ∀ᶠ N : ℕ in atTop, ∃ A : Set ℕ, Erdos786.Set.IsMulCardSet A ∧
      (1 - 1/(2*(K:ℝ)))*N ≤ ((A ∩ Set.Icc 1 N).ncard:ℝ)+1) : False := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hg.and (eventually_ge_atTop (2*K)))
  obtain ⟨h, hh, hh'⟩ := (hf.and (eventually_ge_atTop M)).exists
  have hle : M ≤ 16^(64*h) :=
    hh'.trans ((show h ≤ 64*h by omega).trans (Nat.lt_pow_self (by decide : 1 < 16)).le)
  obtain ⟨⟨A, hA, hcount⟩, hN⟩ := hM _ hle
  exact hh A (dense786 A _ _ hk hN hcount) hA

private theorem finite786 {K : ℕ} (hk : 0 < K)
    (hf : ∀ᶠ h : ℕ in atTop, ∀ A : Set ℕ, Good786 A (16^(64*h)) K 1 →
      ¬ Erdos786.Set.IsMulCardSet A) :
    ¬ (∃ (A : ℕ → Set ℕ) (f : ℕ → ℝ) (_ : f =o[atTop] (1 : ℕ → ℝ)),
      ∀ N, A N ⊆ Set.Icc 1 (N + 1) ∧ (1 - f N) * N ≤ (A N).ncard ∧
      Erdos786.Set.IsMulCardSet (A N)) := by
  rintro ⟨A, f, hlim, hA⟩
  have hkp : 0 < (K:ℝ) := by exact_mod_cast hk
  have he : 0 < 1/(2*(K:ℝ)) := by positivity
  have ht : Tendsto f atTop (𝓝 0) := (Asymptotics.isLittleO_one_iff ℝ).mp hlim
  apply threshold786 hk hf
  filter_upwards [ht.eventually (gt_mem_nhds he)] with N hN
  obtain ⟨hsub, hcard, hm⟩ := hA N
  refine ⟨A N, hm, ?_⟩
  have hi : A N ⊆ (A N ∩ Set.Icc 1 N) ∪ {N+1} := by
    intro x hx
    obtain ⟨hx', hx''⟩ := hsub hx
    rcases Nat.eq_or_lt_of_le hx'' with h | h
    · exact Or.inr h
    · exact Or.inl ⟨hx, hx', Nat.le_of_lt_succ h⟩
  have hc : (A N).ncard ≤ (A N ∩ Set.Icc 1 N).ncard + 1 := by
    apply (Set.ncard_le_ncard hi).trans
    simpa only [Set.ncard_singleton] using (Set.ncard_union_le (A N ∩ Set.Icc 1 N) {N+1})
  have hh : f N < 1/(2*(K:ℝ)) := hN
  refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hh.le 1) (Nat.cast_nonneg N)).trans
    (hcard.trans ?_)
  exact_mod_cast hc

theorem solution : ¬ (∃ (A : ℕ → Set ℕ) (f : ℕ → ℝ) (_ : f =o[atTop] (1 : ℕ → ℝ)),
    ∀ N, A N ⊆ Set.Icc 1 (N + 1) ∧ (1 - f N) * N ≤ (A N).ncard ∧ (A N).IsMulCardSet) := by
  exact finite786 (Kpos786 10) subsequence786

end OpenProblemsAttempt
