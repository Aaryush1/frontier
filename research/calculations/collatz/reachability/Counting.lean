import MergeBarrier
import Sparse

/-! Exact parity block statistics, weighted binomial estimates and affine corrections. -/

section Stats

/-
# Exact parity and correction statistics on a complete dyadic interval

The integer affine correction has total t·4^t/4. This controls collision
multiplicity for paths with prescribed odd count by a simple counting
estimate, without any probabilistic independence assumption.
-/
open Finset
namespace CollatzVisits
noncomputable section

def level (t a b : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range (2^t), f (a*i+b)

lemma pair_nat (f : ℕ → ℕ) (N : ℕ) :
    ∑ n ∈ range (2*N), f n = ∑ n ∈ range N, (f (2*n)+f (2*n+1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,show 2*N+2=2*N+1+1 by omega,sum_range_succ,sum_range_succ _ (2*N),
      ih,sum_range_succ,add_assoc]

lemma level_split {t a b : ℕ} (ha : Odd a) (f E O : ℕ → ℕ)
    (he : ∀ n, Even n → f n = E (T n)) (ho : ∀ n, ¬Even n → f n = O (T n))
    {x y : ℕ} (he' : ∀ u v, Odd u → level t u v E = x)
    (ho' : ∀ u v, Odd u → level t u v O = y) :
    level (t+1) a b f = x+y := by
  have aux (d : ℕ) : ∑ n ∈ range (2^t), f (2*(a*n)+d) = if Even d then x else y := by
    by_cases hd : Even d
    · rw [if_pos hd,← he' a (T d) ha]
      refine sum_congr rfl (fun i _ ↦ ?_)
      have hp : Even (2*(a*i)+d) := by rw [Nat.even_iff] at hd ⊢; omega
      rw [he _ hp,show T (2*(a*i)+d) = a*i+T d by
        have := peel_even hd;have := peel_even hp;omega]
    rw [if_neg hd,← ho' (3*a) (T d) (Odd.mul (by decide) ha)]
    refine sum_congr rfl (fun i _ ↦ ?_)
    have hp : ¬Even (2*(a*i)+d) := by rw [Nat.even_iff] at hd ⊢;omega
    rw [ho _ hp,show T (2*(a*i)+d)=3*a*i+T d by
      rw [mul_assoc];have := peel_odd hd;have := peel_odd hp;omega]
  rw [level,pow_succ' 2,pair_nat, sum_add_distrib]
  simp only [show ∀ i, a*(2*i)+b=2*(a*i)+b by intro i; ring,
    show ∀ i, a*(2*i+1)+b=2*(a*i)+(a+b) by intro i;ring,aux]
  rw [Nat.odd_iff] at ha
  by_cases hb : Even b
  · rw [if_pos hb,if_neg (show ¬ Even (a+b) by rw [Nat.even_iff] at hb ⊢;omega)]
  rw [if_neg hb,if_pos (show Even (a+b) by rw [Nat.even_iff] at hb ⊢;omega),add_comm]

lemma multiplier_mass (t a b : ℕ) (ha : Odd a) :
    level t a b (fun n ↦ 3^(odds t n)) = 4^t := by
  induction t generalizing a b with
  | zero => simp [level]
  | succ t ih =>
    rw [show 4^(t+1) = 4^t + 3*4^t by ring]
    refine level_split ha _ (fun n ↦ 3^(odds t n)) (fun n ↦ 3*3^(odds t n)) ?_ ?_ ih ?_
    · intro n h;rw [odds_succ,if_pos h,add_zero]
    · intro n h;rw [odds_succ,if_neg h,pow_succ']
    intro u v hu
    rw [← ih u v hu,level,level,mul_sum]

lemma parity_count (t q a b : ℕ) (ha : Odd a) :
    level t a b (fun n ↦ if odds t n = q then 1 else 0) = t.choose q := by
  induction t generalizing a b q with
  | zero => cases q <;> simp [level]
  | succ t ih =>
    cases q with
    | zero =>
      rw [show (t+1).choose 0 = t.choose 0 + 0 by simp]
      refine level_split ha _ (fun n ↦ if odds t n = 0 then 1 else 0) (fun _ ↦ 0)
        ?_ ?_ (ih 0) ?_
      · intro n h;rw [odds_succ,if_pos h,add_zero]
      · intro n h;simp [odds_succ, h]
      intro u v hu;simp [level]
    | succ q =>
      rw [Nat.choose_succ_succ,add_comm (t.choose q)]
      refine level_split ha _ (fun n ↦ if odds t n = q+1 then 1 else 0)
        (fun n ↦ if odds t n = q then 1 else 0) ?_ ?_ (ih _) (ih _)
      · intro n h;rw [odds_succ,if_pos h,add_zero]
      intro n h;simp [odds_succ,h]

def liftError (t n : ℕ) := 2^t*T^[t] n - 3^(odds t n)*n

lemma lift_error_id (t n : ℕ) :
    liftError t n + 3^(odds t n)*n = 2^t*T^[t] n :=
  Nat.sub_add_cancel (lower _ _)

lemma lift_error_even (t n : ℕ) (h : Even n) :
    liftError (t+1) n = 2*liftError t (T n) := by
  apply Nat.add_right_cancel (m:=3^(odds (t+1) n)*n)
  rw [lift_error_id,pow_succ',mul_assoc,Function.iterate_succ_apply,← lift_error_id,
    mul_add,odds_succ,if_pos h,add_zero,mul_left_comm 2 (3^_),peel_even h]

lemma lift_error_odd (t n : ℕ) (h : ¬Even n) :
    liftError (t+1) n = 2*liftError t (T n) + 3^(odds t (T n)) := by
  apply Nat.add_right_cancel (m:=3^(odds (t+1) n)*n)
  rw [lift_error_id,pow_succ',mul_assoc,Function.iterate_succ_apply,← lift_error_id,
    mul_add,odds_succ,if_neg h,mul_left_comm 2 (3^_),peel_odd h,pow_succ]
  ring

theorem lift_error_mass (t a b : ℕ) (ha : Odd a) :
    level t a b (fun n ↦ 4*liftError t n) = t*4^t := by
  induction t generalizing a b with
  | zero => simp [level,liftError]
  | succ t ih =>
    rw [show (t+1)*4^(t+1) = 2*(t*4^t) + (2*(t*4^t)+4*4^t) by ring]
    refine level_split ha _ (fun n ↦ 2*(4*liftError t n))
      (fun n ↦ 2*(4*liftError t n)+4*3^(odds t n)) ?_ ?_ ?_ ?_
    · intro n h;rw [lift_error_even _ _ h];ring
    · intro n h;rw [lift_error_odd _ _ h];ring
    · intro u v hu;rw [← ih u v hu,level,level,mul_sum]
    intro u v hu
    rw [← ih u v hu,← multiplier_mass t u v hu,level,level,level,
      sum_add_distrib,mul_sum,mul_sum]

def exactCount (t q : ℕ) := (range (2^t)).filter (fun n ↦ odds t n = q)

lemma exact_count_card (t q : ℕ) : (exactCount t q).card = t.choose q := by
  simpa [level,exactCount] using parity_count t q 1 0 (by decide)

def budget (t : ℕ) := t*(t+1)

def lowError (t q : ℕ) :=
  (exactCount t q).filter (fun n ↦ liftError t n < budget t * 3^q)

def residues (t q : ℕ) :=
  (lowError t q).image (fun n ↦ T^[t] n % 3^q)

lemma low_error_count {t q : ℕ} (ht : 0 < t)
    (hw : 4^t ≤ (t+1)*t.choose q*3^q) :
    t.choose q ≤ 2*(lowError t q).card := by
  let B := exactCount t q \ lowError t q
  have hc : B.card * (4*(budget t*3^q)) ≤ t*4^t := by
    calc
      _ = ∑ _ ∈ B, 4*(budget t*3^q) := by simp
      _ ≤ ∑ n ∈ B, 4*liftError t n := by
        refine sum_le_sum (fun n hn ↦ Nat.mul_le_mul_left _ (le_of_not_gt (fun h ↦ ?_)))
        exact (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨(mem_sdiff.mp hn).1,h⟩)
      _ ≤ ∑ n ∈ range (2^t), 4*liftError t n :=
        sum_le_sum_of_subset (fun _ hn ↦ (mem_filter.mp (mem_sdiff.mp hn).1).1)
      _ = _ := by simpa [level] using lift_error_mass t 1 0 (by decide)
  have hu : 4*B.card ≤ t.choose q := by
    have hp : 0 < budget t * 3^q := by unfold budget;positivity
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = B.card * (4*(budget t*3^q)) := by ring
      _ ≤ t*((t+1)*t.choose q*3^q) := hc.trans (Nat.mul_le_mul_left _ hw)
      _ = _ := by unfold budget;ring
  have he : B.card + (lowError t q).card = t.choose q :=
    (card_sdiff_add_card_eq_card (show lowError t q ⊆ exactCount t q
      from filter_subset _ _)).trans (exact_count_card t q)
  omega

lemma lift_error_congr {t q n : ℕ} (hq : odds t n = q) :
    liftError t n ≡ 2^t*T^[t] n [MOD 3^q] := by
  rw [← lift_error_id,hq,Nat.ModEq,Nat.add_mod]
  simp

lemma pack_inj (t q : ℕ) :
    Set.InjOn (fun n ↦ (T^[t] n % 3^q, liftError t n / 3^q)) ↑(lowError t q) := by
  intro n hn m hm he
  obtain ⟨hn,hqn⟩ := mem_filter.mp (mem_filter.mp hn).1
  obtain ⟨hm,hqm⟩ := mem_filter.mp (mem_filter.mp hm).1
  have hp : T^[t] n ≡ T^[t] m [MOD 3^q] := congrArg Prod.fst he
  have hd : liftError t n / 3^q = liftError t m / 3^q := congrArg Prod.snd he
  have hu : liftError t n % 3^q = liftError t m % 3^q :=
    (lift_error_congr hqn).trans ((hp.mul_left (2^t)).trans (lift_error_congr hqm).symm)
  have heq : liftError t n = liftError t m := by
    rw [← Nat.mod_add_div (liftError t n) (3^q),hu,hd,Nat.mod_add_div]
  have hv : liftError t n + 3^q*n ≡ liftError t m + 3^q*m [MOD 2^t] := by
    rw [← hqn, lift_error_id t n, hqn,← hqm,lift_error_id t m,Nat.ModEq]
    simp
  rw [heq] at hv
  have hl : n % 2^t = m % 2^t :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow t q (by decide : Nat.Coprime 2 3))
      (Nat.ModEq.add_left_cancel' _ hv)
  rw [Nat.mod_eq_of_lt (mem_range.mp hn),Nat.mod_eq_of_lt (mem_range.mp hm)] at hl
  exact hl

lemma packing (t q : ℕ) : (lowError t q).card ≤ (residues t q).card * budget t := by
  let f := fun n ↦ (T^[t] n % 3^q, liftError t n / 3^q)
  have hs : (lowError t q).image f ⊆ (residues t q) ×ˢ (range (budget t)) := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image.mpr ⟨n,hn,rfl⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^q)).mpr
        (mem_filter.mp hn).2)⟩
  have hh := card_le_card hs
  rw [card_image_iff.mpr (pack_inj t q),card_product,card_range] at hh
  exact hh

/-- Many distinct output residues occur at one fixed stopping length.
The factor of admissible starting states lost to collisions is at most polynomial
in the stopping length, as measured by this bound. -/
theorem residues_count {t q : ℕ} (ht : 0 < t)
    (hw : 4^t ≤ (t+1)*t.choose q*3^q) :
    4^t ≤ 2*(t+1)*3^q*budget t*(residues t q).card := by
  calc
    _ ≤ (t+1) * (2*((residues t q).card*budget t)) * 3^q :=
      hw.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ ((low_error_count ht hw).trans (Nat.mul_le_mul_left _ (packing _ _)))))
    _ = _ := by ring

end
end CollatzVisits

end Stats

section Weighted

/-
# The three-quarters mode of a weighted binomial count

Among all odd-step counts for words of length 4b, the mode of the
binomial weights with odd/even ratio 3 is precisely 3b. Its weight is
at least the mean of the 4b+1 terms, including at b=0.
-/

open Finset
namespace CollatzVisits

def weightedTerm (b k : ℕ) := (4*b).choose k * 3^k

lemma weighted_step (b k : ℕ) :
    weightedTerm b (k+1) * (k+1) = weightedTerm b k * (3*(4*b-k)) := by
  rw [weightedTerm,mul_right_comm,Nat.choose_succ_right_eq,weightedTerm,pow_succ]
  ring

lemma weighted_rising {b i k : ℕ} (h : i ≤ k) (hk : k ≤ 3*b) :
    weightedTerm b i ≤ weightedTerm b k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply (ih (by omega)).trans
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < k+1)
    rw [weighted_step]
    exact Nat.mul_le_mul_left _ (by omega)

lemma weighted_falling {b k : ℕ} (h : 3*b ≤ k) :
    weightedTerm b k ≤ weightedTerm b (3*b) := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < k+1)
    rw [weighted_step]
    exact Nat.mul_le_mul_left _ (by omega)

theorem weighted_max (b k : ℕ) : weightedTerm b k ≤ weightedTerm b (3*b) := by
  rcases le_total k (3*b) with h|h
  · exact weighted_rising h le_rfl
  exact weighted_falling h

theorem weighted_sum (b : ℕ) : ∑ k ∈ range (4*b+1), weightedTerm b k = 4^(4*b) := by
  have h := add_pow (3:ℕ) 1 (4*b)
  simp only [one_pow,mul_one,show (3:ℕ)+1=4 by decide] at h
  rw [h]
  exact sum_congr rfl (fun k _ ↦ mul_comm _ _)

theorem weighted_mode (b : ℕ) :
    4^(4*b) ≤ (4*b+1) * (4*b).choose (3*b) * 3^(3*b) := by
  rw [← weighted_sum,mul_assoc,← weightedTerm]
  simpa only [card_range,smul_eq_mul] using
    sum_le_card_nsmul (range (4*b+1)) (weightedTerm b) (weightedTerm b (3*b))
      (fun k _ ↦ weighted_max b k)

end CollatzVisits

end Weighted

section ModeSquare

/-
# A square-root lower bound for the three-quarters mode

Let M(b) = choose(4b,3b)·3^(3b). The normalized quantity
b·M(b)² / 4^(8b) increases in b. At b=1 it already exceeds 1/6.
All comparisons below use natural numbers.
-/

namespace CollatzVisits

def modeNumerator (b : ℕ) := 108*(4*b+3)*(4*b+2)*(4*b+1)
def modeDenominator (b : ℕ) := (3*b+3)*(3*b+2)*(3*b+1)

lemma mode_choose_succ (b : ℕ) :
    (4*b+4).choose (3*b+3) = 4 * (4*b+3).choose (3*b+3) := by
  have h := Nat.choose_mul_succ_eq (4*b+3) (3*b+3)
  rw [show 4*b+3+1-(3*b+3)=b+1 by omega] at h
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < b+1)
  exact h.symm.trans (by ring)

lemma mode_choose_reduce (b : ℕ) :
    (4*b+3).choose (3*b+3) * modeDenominator b =
      ((4*b+3)*(4*b+2)*(4*b+1)) * (4*b).choose (3*b) := by
  rw [modeDenominator, ← mul_assoc, ← mul_assoc, ← Nat.add_one_mul_choose_eq (4*b+2) (3*b+2),
    mul_assoc (4*b+3), ← Nat.add_one_mul_choose_eq (4*b+1) (3*b+1),
    mul_assoc (4*b+3), mul_assoc (4*b+2), ← Nat.add_one_mul_choose_eq (4*b) (3*b)]
  ring

lemma mode_ratio (b : ℕ) :
    weightedTerm (b+1) (3*(b+1)) * modeDenominator b =
      weightedTerm b (3*b) * modeNumerator b := by
  rw [weightedTerm, weightedTerm, modeNumerator, Nat.mul_succ, Nat.mul_succ,
    mode_choose_succ, pow_add]
  calc
    _ = 4 * (3^(3*b) * 3^3) * ((4*b+3).choose (3*b+3) * modeDenominator b) := by ring
    _ = _ := by rw [mode_choose_reduce]; ring

lemma ratio_growth (b : ℕ) :
    b * (256 * modeDenominator b)^2 ≤ (b+1) * (modeNumerator b)^2 := by
  apply Nat.le.intro (k := 576 * (b+1) *
    (14976*b^4 + 29952*b^3 + 21572*b^2 + 6596*b + 729))
  unfold modeDenominator modeNumerator
  ring

theorem weighted_mode_sq {b : ℕ} (hb : 0 < b) :
    (4^(4*b))^2 ≤ 6*b * ((4*b).choose (3*b) * 3^(3*b))^2 := by
  change (4^(4*b))^2 ≤ 6*b * (weightedTerm b (3*b))^2
  change 1 ≤ b at hb
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ b _ ih =>
    have hd : 0 < (modeDenominator b)^2 := by unfold modeDenominator; positivity
    apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.mul_succ 4 b, pow_add 4]
    calc
      _ = (4^(4*b))^2 * (256 * modeDenominator b)^2 := by ring
      _ ≤ (6*b * (weightedTerm b (3*b))^2) * (256 * modeDenominator b)^2 :=
        Nat.mul_le_mul_right _ ih
      _ = (6 * (weightedTerm b (3*b))^2) * (b * (256 * modeDenominator b)^2) := by ring
      _ ≤ (6 * (weightedTerm b (3*b))^2) * ((b+1) * (modeNumerator b)^2) :=
        Nat.mul_le_mul_left _ (ratio_growth b)
      _ = 6*(b+1) * (weightedTerm b (3*b) * modeNumerator b)^2 := by ring
      _ = _ := by rw [← mode_ratio]; ring

end CollatzVisits

end ModeSquare

section Conditional

/-
# A correction bound at each prescribed odd count

For a parity word with p odd letters and integer affine correction E,
watch E at p=q and add all multipliers 3^p with p<q. This cumulative
quantity admits a recurrence with no error term.
-/

open Finset
namespace CollatzVisits

def wordSum : ℕ → (ℕ → ℕ → ℕ) → ℕ
  | 0, f => f 0 0
  | t + 1, f => wordSum t (fun p e ↦ f p (2*e)) +
    wordSum t (fun p e ↦ f (p+1) (2*e+3^p))

lemma word_level (t : ℕ) (f : ℕ → ℕ → ℕ) (a b : ℕ) (ha : Odd a) :
    level t a b (fun n ↦ f (odds t n) (liftError t n)) = wordSum t f := by
  induction t generalizing f a b with
  | zero => simp [level,liftError,wordSum]
  | succ t ih =>
    rw [wordSum]
    refine level_split ha _ (fun n ↦ f (odds t n) (2*liftError t n))
      (fun n ↦ f (odds t n+1) (2*liftError t n+3^(odds t n))) ?_ ?_
      (ih (fun p e ↦ f p (2*e))) (ih (fun p e ↦ f (p+1) (2*e+3^p)))
    · intro n h; rw [odds_succ,if_pos h,add_zero,lift_error_even _ _ h]
    intro n h; rw [odds_succ,if_neg h,lift_error_odd _ _ h]

def cumError (q p e : ℕ) := if p<q then 3^p else if p=q then e else 0

lemma cum_step (q p e : ℕ) :
    cumError q p (2*e) + cumError q (p+1) (2*e+3^p) ≤
      2*cumError q p e + 2*cumError (q-1) p e := by
  unfold cumError
  rw [pow_succ]
  split_ifs <;> omega

lemma cum_bound (t q : ℕ) : wordSum t (cumError q) ≤ 4^t := by
  induction t generalizing q with
  | zero =>
    rw [wordSum,cumError]
    split_ifs <;> norm_num
  | succ t ih =>
    rw [wordSum,← word_level t _ 1 0 (by decide),← word_level t _ 1 0 (by decide)]
    unfold level
    rw [← sum_add_distrib]
    apply (sum_le_sum (fun i _ ↦ cum_step q (odds t (1*i+0)) (liftError t (1*i+0)))).trans
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    have h1 := ih q
    have h2 := ih (q-1)
    rw [← word_level t _ 1 0 (by decide),level] at h1 h2
    rw [pow_succ]
    omega

theorem conditional_error_mass (t q : ℕ) :
    ∑ n ∈ exactCount t q, liftError t n ≤ 4^t := by
  refine le_trans ?_ (cum_bound t q)
  rw [← word_level _ _ 1 0 (by decide),level,exactCount,sum_filter]
  refine sum_le_sum (fun i _ ↦ ?_)
  rw [one_mul,add_zero]
  by_cases hh : odds t i = q
  · simp [cumError,hh]
  simp [hh]

end CollatzVisits

end Conditional

section Sharp

/-
# A linear loss for fixed-length high gains

At a fixed odd count, the aggregate correction allows at most half
the sources to have large integer correction. An injective encoding by
the endpoint residue and the correction quotient counts the others.
The square-root lower bound for the mode pays for the count in both
factors, leaving a loss linear in b.
-/

open Finset
namespace CollatzVisits

lemma pack_threshold {t q c : ℕ} (hc : c ≤ budget t)
    (hcut : 2*4^t < c * (t.choose q * 3^q)) :
    t.choose q ≤ 2*((residues t q).card*c) := by
  let G := (exactCount t q).filter (fun n ↦ liftError t n < c*3^q)
  let B := exactCount t q \ G
  have hh : B.card * (c*3^q) ≤ 4^t := by
    calc
      _ = ∑ _n ∈ B, c*3^q := by simp
      _ ≤ ∑ n ∈ B, liftError t n := by
        refine sum_le_sum (fun n hn ↦ ?_)
        exact le_of_not_gt fun h ↦ (mem_sdiff.mp hn).2 (mem_filter.mpr ⟨(mem_sdiff.mp hn).1,h⟩)
      _ ≤ ∑ n ∈ exactCount t q, liftError t n := sum_le_sum_of_subset (sdiff_subset)
      _ ≤ _ := conditional_error_mass t q
  have hb : 2*B.card < t.choose q := by
    apply Nat.lt_of_mul_lt_mul_right (a:=c*3^q)
    rw [mul_assoc 2,show t.choose q*(c*3^q)=c*(t.choose q*3^q) by ring]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hh) hcut
  have hcount : B.card + G.card = t.choose q :=
    (card_sdiff_add_card_eq_card (show G ⊆ exactCount t q from filter_subset _ _)).trans
      (exact_count_card _ _)
  have hsub : G ⊆ lowError t q := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,
      lt_of_lt_of_le (mem_filter.mp hn).2 (Nat.mul_le_mul_right _ hc)⟩
  let f := fun n ↦ (T^[t] n % 3^q, liftError t n / 3^q)
  have hs : G.image f ⊆ (residues t q) ×ˢ range c := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image.mpr ⟨n,hsub hn,rfl⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^q)).mpr
        (mem_filter.mp hn).2)⟩
  have hg := card_le_card hs
  rw [card_image_iff.mpr ((pack_inj t q).mono (coe_subset.mpr hsub)), card_product,
    card_range] at hg
  omega

lemma pack_square {t q : ℕ} (ht : 4 ≤ t)
    (hu : t.choose q * 3^q ≤ 4^t) (hl : 4^t ≤ (t+1)*(t.choose q*3^q)) :
    (t.choose q * 3^q)^2 ≤ 6 * 4^t * 3^q * (residues t q).card := by
  let D := t.choose q * 3^q
  let V := 4^t
  let c := 2*V/D+1
  have hd : 0 < D := by
    by_contra! h
    have h0 : t.choose q * 3^q = 0 := Nat.eq_zero_of_le_zero h
    rw [h0,mul_zero] at hl
    exact (by positivity : 0 < 4^t).not_ge hl
  have hcut : 2*V < c*D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have hh : c*D ≤ 3*V := by
    unfold c
    rw [Nat.succ_mul]
    have : D ≤ V := hu
    have := Nat.div_mul_le_self (2*V) D
    omega
  have hc : c ≤ budget t := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ ≤ 3*V := hh
      _ ≤ 3*((t+1)*D) := Nat.mul_le_mul_left 3 hl
      _ = (3*(t+1))*D := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : 3≤t))
  have hg := pack_threshold (q:=q) hc hcut
  change D^2 ≤ 6*V*3^q*(residues t q).card
  calc
    _ = t.choose q * (3^q*D) := by unfold D;ring
    _ ≤ 2*((residues t q).card*c) * (3^q*D) := Nat.mul_le_mul_right _ hg
    _ = 2*3^q*(residues t q).card*(c*D) := by ring
    _ ≤ 2*3^q*(residues t q).card*(3*V) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

theorem residues_count_sharp {b : ℕ} (hb : 0 < b) :
    4^(4*b) ≤ 36*b*3^(3*b)*(residues (4*b) (3*b)).card := by
  have hi := single_le_sum (f:=weightedTerm b)
    (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (by omega : 3*b < 4*b+1))
  rw [weighted_sum,weightedTerm] at hi
  have hm := weighted_mode b
  rw [mul_assoc] at hm
  have hu := pack_square (by omega : 4 ≤ 4*b) hi hm
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4^(4*b))
  rw [← pow_two]
  exact (weighted_mode_sq hb).trans ((Nat.mul_le_mul_left _ hu).trans (le_of_eq (by ring)))

end CollatzVisits

end Sharp
