import FranklDimension
import PriceEntropy

/-!
# Frankl's conjecture with at most seven maximal incidence columns

Author: OpenAI GPT-6, December 2026.
See README.md for the rank prices and the scope of this result.
The unrestricted conjecture is not assumed.
-/

/-
# Finite averages and trace probabilities
-/

noncomputable section
namespace FranklSeven
open Finset Real FranklDimension

variable {ι α : Type*} {S : Finset ι} {p : ι → ℝ}

def avg (S : Finset ι) (p f : ι → ℝ) := ∑ x ∈ S, p x * f x
def pairs (S : Finset ι) (p : ι → ℝ) (f : ι → ι → ℝ) :=
  avg S p (fun x => avg S p (f x))

lemma avg_congr {f g : ι → ℝ} (he : ∀ x ∈ S, f x = g x) : avg S p f = avg S p g :=
  sum_congr rfl (fun x hx => by rw [he x hx])

lemma avg_le (hp : ∀ x ∈ S, 0 ≤ p x) {f g : ι → ℝ} (h : ∀ x ∈ S, f x ≤ g x) :
    avg S p f ≤ avg S p g :=
  sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (hp x hx))

lemma avg_add (S : Finset ι) (p f g : ι → ℝ) :
    avg S p (fun x => f x + g x) = avg S p f + avg S p g := by
  simp only [avg,mul_add,sum_add_distrib]

lemma avg_sub (S : Finset ι) (p f g : ι → ℝ) :
    avg S p (fun x => f x - g x) = avg S p f - avg S p g := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma avg_mul (S : Finset ι) (p f : ι → ℝ) (c : ℝ) :
    avg S p (fun x => c * f x) = c * avg S p f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

lemma avg_mul_right (S : Finset ι) (p f : ι → ℝ) (c : ℝ) :
    avg S p (fun x => f x * c) = avg S p f * c := by
  simp only [avg,sum_mul,mul_assoc]

lemma avg_const (hs : (∑ x ∈ S, p x) = 1) (c : ℝ) :
    avg S p (fun _ => c) = c := by
  rw [avg,← sum_mul,hs,one_mul]

lemma avg_sum {δ : Type*} (S : Finset ι) (p : ι → ℝ) (J : Finset δ) (f : ι → δ → ℝ) :
    avg S p (fun x => ∑ j ∈ J, f x j) = ∑ j ∈ J, avg S p (fun x => f x j) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma pairs_flip (S : Finset ι) (p : ι → ℝ) (f : ι → ι → ℝ) :
    pairs S p (fun x y => f y x) = pairs S p f := by
  simp only [pairs,avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

lemma pairs_add (S : Finset ι) (p : ι → ℝ) (f g : ι → ι → ℝ) :
    pairs S p (fun x y => f x y + g x y) = pairs S p f + pairs S p g := by
  simp only [pairs,avg_add]

lemma pairs_sub (S : Finset ι) (p : ι → ℝ) (f g : ι → ι → ℝ) :
    pairs S p (fun x y => f x y - g x y) = pairs S p f - pairs S p g := by
  simp only [pairs,avg_sub]

lemma pairs_mul (S : Finset ι) (p : ι → ℝ) (f : ι → ι → ℝ) (c : ℝ) :
    pairs S p (fun x y => c * f x y) = c * pairs S p f := by
  simp only [pairs,avg_mul]

lemma pairs_const (hs : (∑ x ∈ S, p x) = 1) (c : ℝ) :
    pairs S p (fun _ _ => c) = c := by
  simp only [pairs,avg_const hs]

lemma pairs_tensor (S : Finset ι) (p f g : ι → ℝ) :
    pairs S p (fun x y => f x * g y) = avg S p f * avg S p g := by
  simp only [pairs,avg_mul,avg_mul_right]

lemma pairs_le (hp : ∀ x ∈ S, 0 ≤ p x) {f g : ι → ι → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, f x y ≤ g x y) : pairs S p f ≤ pairs S p g :=
  avg_le hp (fun x hx => avg_le hp (h x hx))

lemma pairs_congr {f g : ι → ι → ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, f x y = g x y) : pairs S p f = pairs S p g :=
  avg_congr (fun x hx => avg_congr (h x hx))

variable [DecidableEq α] {F : Finset (Finset α)} {J t : Finset α}

def prob (F : Finset (Finset α)) (J t : Finset α) :=
  (#(fiber F J t) : ℝ) / #F

def logSize (F : Finset (Finset α)) (J t : Finset α) := log #(fiber F J t)

lemma prob_nn (F : Finset (Finset α)) (J t : Finset α) : 0 ≤ prob F J t := by
  unfold prob
  positivity

lemma prob_pos (hne : F.Nonempty) (ht : t ∈ traceSet F J) : 0 < prob F J t := by
  unfold prob
  exact div_pos (by exact_mod_cast card_pos.mpr (fiber_nonempty ht))
    (by exact_mod_cast card_pos.mpr hne)

lemma prob_sum (hne : F.Nonempty) (J : Finset α) :
    (∑ t ∈ traceSet F J, prob F J t) = 1 := by
  have hp : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  unfold prob
  rw [← sum_div,all_traces,div_self hp.ne']

lemma count_prob (hne : F.Nonempty) (J t : Finset α) :
    (#F : ℝ) * prob F J t = #(fiber F J t) := by
  have hp : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  exact mul_div_cancel₀ _ hp.ne'

lemma prob_feature (hne : F.Nonempty) (half : Half F J) (j : J) :
    avg (traceSet F J) (prob F J) (fun t => bit J t j) ≤ 1/2 := by
  have hm : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  simp only [avg,prob,div_mul_eq_mul_div,← sum_div,trace_degree]
  rw [div_le_iff₀ hm]
  have hh : 2 * (#(F.filter ((j : α) ∈ ·)) : ℝ) ≤ #F := by exact_mod_cast half j j.2
  linarith

lemma lift_avg (hne : F.Nonempty) (J : Finset α) (f : Finset α → ℝ) :
    (#F : ℝ) * avg (traceSet F J) (prob F J) f = ∑ X ∈ F, f (X ∩ J) := by
  unfold avg
  rw [mul_sum]
  have hm (X : Finset α) (hx : X ∈ F) : X ∩ J ∈ traceSet F J := mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_congr rfl
  intro s _
  rw [← mul_assoc,count_prob hne]
  have h : (∑ X ∈ fiber F J s, f (X ∩ J)) = ∑ _X ∈ fiber F J s, f s :=
    sum_congr rfl (fun X hx => congrArg f (mem_filter.mp hx).2)
  rw [sum_const,nsmul_eq_mul] at h
  exact h.symm

lemma lift_pairs (hne : F.Nonempty) (J : Finset α) (f : Finset α → Finset α → ℝ) :
    (#F : ℝ) * #F * pairs (traceSet F J) (prob F J) f =
      ∑ X ∈ F, ∑ Y ∈ F, f (X ∩ J) (Y ∩ J) := by
  unfold pairs
  rw [mul_assoc,lift_avg hne,mul_sum]
  exact sum_congr rfl (fun _ _ => lift_avg hne J _)

lemma log_prob (hne : F.Nonempty) (ht : t ∈ traceSet F J) :
    log (prob F J t) = logSize F J t - log #F := by
  have hn : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  have hf : (0 : ℝ) < #(fiber F J t) := by exact_mod_cast card_pos.mpr (fiber_nonempty ht)
  exact log_div hf.ne' hn.ne'

lemma trace_union (uc : UnionClosed.IsUnionClosed F) {s t : Finset α}
    (hs : s ∈ traceSet F J) (ht : t ∈ traceSet F J) : s ∪ t ∈ traceSet F J := by
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨Y,hy,rfl⟩ := mem_image.mp ht
  exact mem_image.mpr ⟨_,uc _ hx _ hy,union_inter_distrib_right _ _ _⟩

end FranklSeven
#print axioms FranklSeven.lift_pairs
end

/-
# A finite rational certificate for trace ranks three through seven

The two tables use exact rational entries. Each logarithm is bounded
by the tangent inequality at a rational product of powers of 2, 3
and 5, together with Mathlib's certified bounds on those three logs.
-/

noncomputable section
namespace FranklSeven
open Real Finset

lemma tangent_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y + 1 - y / x ≤ log x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  linarith

def price (j : ℕ) : ℝ :=
  if j = 3 then 0.3045 else if j = 4 then 1.0412 else if j = 5 then 2.271
  else if j = 6 then 4.9545 else if j = 7 then 6.891 else 1

def trial (j : ℕ) : ℝ :=
  if j = 3 then 0.0215 else if j = 4 then 0.003 else if j = 5 then 0.00015
  else if j = 6 then 0.0138 else if j = 7 then 0.0268 else 0

lemma price_pos (j : ℕ) : 0 < price j := by
  unfold price
  split_ifs <;> norm_num

lemma trial_nn (j : ℕ) : 0 ≤ trial j := by
  unfold trial
  split_ifs <;> norm_num

def triple (j : ℕ) : ℝ := if j = 3 then 1 else 0

def tilt (j : ℕ) : ℝ :=
  0.78 * (j - 3.5 : ℝ) + (if 4 ≤ j ∧ j ≤ 6 then 0.45 else 0) - 0.8

def residual (j : ℕ) : ℝ :=
  price j - 1 - 0.78 * (1.5 * (j : ℝ) - 3.5) + 0.8 + 0.45 * 0.77^2 -
    2 * 0.45 * 0.77 * triple j - 0.64 * ((j : ℝ) - 3.5)

private lemma price3 : -1.19 ≤ log (price 3) := by
  have h := tangent_lower (x := price 3) (y := ((2:ℝ)^0 * 3^1 * 5^0 / (2^1 * 3^0 * 5^1)))
    (by norm_num [price]) (by positivity)
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  norm_num [price] at h ⊢
  linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

private lemma price4 : 0.04 ≤ log (price 4) := by
  have h := tangent_lower (x := price 4) (y := ((2:ℝ)^0 * 3^0 * 5^2 / (2^3 * 3^1 * 5^0)))
    (by norm_num [price]) (by positivity)
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  norm_num [price] at h ⊢
  linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

private lemma price5 : 0.82 ≤ log (price 5) := by
  have h := tangent_lower (x := price 5) (y := ((2:ℝ)^0 * 3^2 * 5^0 / (2^2 * 3^0 * 5^0)))
    (by norm_num [price]) (by positivity)
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  norm_num [price] at h ⊢
  linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

private lemma price6 : 1.60 ≤ log (price 6) := by
  have h := tangent_lower (x := price 6) (y := ((2:ℝ)^0 * 3^0 * 5^1 / (2^0 * 3^0 * 5^0)))
    (by norm_num [price]) (by positivity)
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  norm_num [price] at h ⊢
  linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

private lemma price7 : 1.93 ≤ log (price 7) := by
  have h := tangent_lower (x := price 7) (y := ((2:ℝ)^0 * 3^0 * 5^3 / (2^1 * 3^2 * 5^0)))
    (by norm_num [price]) (by positivity)
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  norm_num [price] at h ⊢
  linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

private lemma trial3 : -3.841 ≤ log (trial 3) := by
  have h := tangent_lower (x := trial 3) (y := ((2:ℝ)^0 * 3^0 * 5^0 / (2^0 * 3^2 * 5^1)))
    (by norm_num [trial]) (by positivity)
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  norm_num [trial] at h ⊢
  linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

private lemma trial4 : -5.81 ≤ log (trial 4) := by
  have h := tangent_lower (x := trial 4) (y := ((2:ℝ)^1 * 3^0 * 5^0 / (2^0 * 3^3 * 5^2)))
    (by norm_num [trial]) (by positivity)
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  norm_num [trial] at h ⊢
  linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

private lemma trial5 : -8.806 ≤ log (trial 5) := by
  have h := tangent_lower (x := trial 5) (y := ((2:ℝ)^0 * 3^0 * 5^0 / (2^1 * 3^3 * 5^3)))
    (by norm_num [trial]) (by positivity)
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  norm_num [trial] at h ⊢
  linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

private lemma trial6 : -4.284 ≤ log (trial 6) := by
  have h := tangent_lower (x := trial 6) (y := ((2:ℝ)^0 * 3^0 * 5^0 / (2^0 * 3^1 * 5^2)))
    (by norm_num [trial]) (by positivity)
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  norm_num [trial] at h ⊢
  linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

private lemma trial7 : -3.62 ≤ log (trial 7) := by
  have h := tangent_lower (x := trial 7) (y := ((2:ℝ)^1 * 3^0 * 5^0 / (2^0 * 3^1 * 5^2)))
    (by norm_num [trial]) (by positivity)
  rw [log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  simp only [log_pow] at h
  norm_num [trial] at h ⊢
  linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,
    log_five_gt_d9,log_five_lt_d9]

theorem price_lower {j : ℕ} (lo : 3 ≤ j) (hi : j ≤ 7) :
    tilt j ≤ log (price j) := by
  interval_cases j
  · exact le_trans (by norm_num [tilt]) price3
  · exact le_trans (by norm_num [tilt]) price4
  · exact le_trans (by norm_num [tilt]) price5
  · exact le_trans (by norm_num [tilt]) price6
  · exact le_trans (by norm_num [tilt]) price7

theorem residual_bounds {j : ℕ} (lo : 3 ≤ j) (hi : j ≤ 7) :
    0 < trial j ∧ residual j ≤ -0.74 ∧
      residual j + 0.045 < 0.191 * log (trial j) := by
  interval_cases j
  · refine ⟨by norm_num [trial],by norm_num [residual,price,triple],?_⟩
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left trial3 (by norm_num : (0:ℝ) ≤ 0.191))
    norm_num [residual,price,triple]
  · refine ⟨by norm_num [trial],by norm_num [residual,price,triple],?_⟩
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left trial4 (by norm_num : (0:ℝ) ≤ 0.191))
    norm_num [residual,price,triple]
  · refine ⟨by norm_num [trial],by norm_num [residual,price,triple],?_⟩
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left trial5 (by norm_num : (0:ℝ) ≤ 0.191))
    norm_num [residual,price,triple]
  · refine ⟨by norm_num [trial],by norm_num [residual,price,triple],?_⟩
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left trial6 (by norm_num : (0:ℝ) ≤ 0.191))
    norm_num [residual,price,triple]
  · refine ⟨by norm_num [trial],by norm_num [residual,price,triple],?_⟩
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left trial7 (by norm_num : (0:ℝ) ≤ 0.191))
    norm_num [residual,price,triple]

theorem small_log {n : ℕ} (hn : 0 < n) (hs : n < 10) :
    0.191 * log (n : ℝ) + 0.45 / n ≤ 0.54 := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases he : n = 1
  · rw [he]
    norm_num
  by_cases h : n ≤ 3
  · have hu := log_le_log hp (show (n : ℝ) ≤ 3 by exact_mod_cast h)
    have hd : 0.45 / (n : ℝ) ≤ 0.225 := by
      rw [div_le_iff₀ hp]
      have hh : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
      linarith
    linarith [log_three_lt_d9]
  have hu := log_le_log hp (show (n : ℝ) ≤ 3^2 by exact_mod_cast (by omega : n ≤ 3^2))
  rw [log_pow] at hu
  have hd : 0.45 / (n : ℝ) ≤ 0.1125 := by
    rw [div_le_iff₀ hp]
    have hh : (4 : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
    linarith
  norm_num at hu
  linarith [log_three_lt_d9]

theorem one_price {j n : ℕ} (lo : 3 ≤ j) (hi : j ≤ 7)
    {p : ℝ} (hp : 0 < p) (hn : 0 < n) (hpn : 1 ≤ n * p) :
    p * (0.191 * (-log p) + residual j + 0.45 / n) <
      0.191 * (trial j - p) := by
  obtain ⟨ht,hr,hq⟩ := residual_bounds lo hi
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hs : n < 10
  · have h := small_log hn hs
    have hu := log_le_log (inv_pos.mpr hp)
      (show p⁻¹ ≤ (n : ℝ) by rw [inv_le_iff_one_le_mul₀ hp]; exact hpn)
    rw [log_inv] at hu
    have hneg : 0.191 * (-log p) + residual j + 0.45 / n < -0.191 := by linarith
    linarith [mul_lt_mul_of_pos_left hneg hp]
  have hfrac : 0.45 / (n : ℝ) ≤ 0.045 := by
    rw [div_le_iff₀ hn']
    have hh : (10 : ℝ) ≤ n := by exact_mod_cast (by omega : 10 ≤ n)
    linarith
  have h := log_le_sub_one_of_pos (div_pos ht hp)
  rw [log_div ht.ne' hp.ne'] at h
  have hc := mul_le_mul_of_nonneg_left h hp.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at hc
  linarith [mul_lt_mul_of_pos_left hq hp,mul_le_mul_of_nonneg_left hfrac hp.le]

end FranklSeven
#print axioms FranklSeven.price_lower
#print axioms FranklSeven.one_price
end

/-
# First moments of the trace rank and the rank of a union
-/

noncomputable section
namespace FranklSeven
open Finset Real FranklDimension

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J s t : Finset α}

def rank (t : Finset α) : ℝ := #t

lemma trace_subset (ht : t ∈ traceSet F J) : t ⊆ J := by
  obtain ⟨X,_,rfl⟩ := mem_image.mp ht
  exact inter_subset_right

omit [DecidableEq α] in
lemma trial_total {T : Finset (Finset α)} (hj : #J ≤ 7) (sub : ∀ t ∈ T, t ⊆ J) :
    (∑ t ∈ T, trial #t) ≤ 1 := by
  have map (t) (ht : t ∈ T) : #t ∈ range 8 :=
    mem_range.mpr ((card_le_card (sub t ht)).trans_lt (by omega))
  rw [← sum_fiberwise_of_maps_to map]
  calc
    _ ≤ ∑ j ∈ range 8, ((7 : ℕ).choose j : ℝ) * trial j := by
      apply sum_le_sum
      intro j _
      let A := T.filter (fun t => #t = j)
      have eq : (∑ t ∈ A, trial #t) = ∑ _t ∈ A, trial j :=
        sum_congr rfl (fun t ht => congrArg trial (mem_filter.mp ht).2)
      have sub' : A ⊆ J.powersetCard j := fun t ht =>
        mem_powersetCard.mpr ⟨sub _ (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
      have hc := card_le_card sub'
      rw [card_powersetCard] at hc
      have h := hc.trans (Nat.choose_le_choose j hj)
      rw [sum_const,nsmul_eq_mul] at eq
      exact eq.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (trial_nn _))
    _ ≤ 1 := by norm_num [sum_range_succ,trial,Nat.choose]

lemma bit_sum (sub : s ⊆ J) :
    rank s = ∑ j : J, bit J s j := by
  have eq : J.filter (fun u => u ∈ s) = s := by
    ext u
    simpa using (show (u ∈ J ∧ u ∈ s) ↔ u ∈ s from
      ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩)
  have hh : (∑ j : J, bit J s j) = ∑ j ∈ J, (if j ∈ s then 1 else 0 : ℝ) := by
    rw [univ_eq_attach]
    exact sum_attach J (fun j => if j ∈ s then 1 else 0)
  rw [hh,← sum_filter,eq,sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma bit_union (s t : Finset α) (j : J) :
    bit J (s ∪ t) j = bit J s j + bit J t j - bit J s j * bit J t j := by
  by_cases hs : (j : α) ∈ s <;> by_cases ht : (j : α) ∈ t <;> simp [bit,hs,ht]

lemma mean_rank (hne : F.Nonempty) (hj : #J ≤ 7) (half : Half F J) :
    avg (traceSet F J) (prob F J) rank ≤ 3.5 := by
  have he : avg (traceSet F J) (prob F J) rank =
      avg (traceSet F J) (prob F J) (fun t => ∑ j : J, bit J t j) :=
    avg_congr (fun _ ht => bit_sum (trace_subset ht))
  rw [he,avg_sum]
  apply (sum_le_sum (fun j _ => prob_feature hne half j)).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  have hh : (#J : ℝ) ≤ 7 := by exact_mod_cast hj
  linarith

lemma union_rank (hne : F.Nonempty) (half : Half F J) :
    1.5 * avg (traceSet F J) (prob F J) rank ≤
      pairs (traceSet F J) (prob F J) (fun s t => rank (s ∪ t)) := by
  let S := traceSet F J
  let p := prob F J
  have hs : (∑ s ∈ S, p s) = 1 := prob_sum hne J
  have he : avg S p rank = avg S p (fun s => ∑ j : J, bit J s j) :=
    avg_congr (fun _ ht => bit_sum (trace_subset ht))
  have he' : pairs S p (fun s t => rank (s ∪ t)) =
      pairs S p (fun s t => ∑ j : J, bit J (s ∪ t) j) :=
    pairs_congr (fun _ h _ h' => bit_sum (union_subset (trace_subset h) (trace_subset h')))
  change 1.5 * avg S p rank ≤ pairs S p (fun s t => rank (s ∪ t))
  rw [he,he',avg_sum,mul_sum]
  unfold pairs
  simp only [avg_sum]
  apply sum_le_sum
  intro j _
  let b := fun s => bit J s j
  have hi := prob_feature hne half j
  change avg S p b ≤ 1/2 at hi
  have nn : 0 ≤ avg S p b := by
    apply sum_nonneg
    intro t _
    exact mul_nonneg (prob_nn _ _ _) (by unfold b bit; split <;> norm_num)
  have eq : (fun s t => bit J (s ∪ t) j) =
      fun s t => b s + b t - b s * b t := funext (fun s => funext (fun t => bit_union s t j))
  change 1.5 * avg S p b ≤ pairs S p (fun s t => bit J (s ∪ t) j)
  rw [eq,pairs_sub,pairs_add,pairs_tensor]
  simp only [pairs,avg_const hs]
  nlinarith

lemma distinct_triples (hn : s ≠ t) (hs : #s = 3) (ht : #t = 3) :
    4 ≤ #(s ∪ t) ∧ #(s ∪ t) ≤ 6 := by
  have hu := card_union_le s t
  refine ⟨?_,by omega⟩
  by_contra! h
  have e : s = s ∪ t := eq_of_subset_of_card_le subset_union_left (by omega)
  have e' : t = s ∪ t := eq_of_subset_of_card_le subset_union_right (by omega)
  exact hn (e.trans e'.symm)

lemma strict_shape (uc : UnionClosed.IsUnionClosed F) (dom : Dominates F J)
    (st : StrictAt F J) (hj : #J ≤ 7) :
    ∀ t ∈ traceSet (F.erase ∅) J, 3 ≤ #t ∧ #t ≤ 7 := by
  intro t ht
  have hi := (card_le_card (trace_subset ht)).trans hj
  obtain ⟨X,hx,rfl⟩ := mem_image.mp ht
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr hne
  obtain ⟨j,hj',hh⟩ := dom u (mem_biUnion.mpr ⟨X,hx,hu⟩)
  exact ⟨long_trace uc dom st (mem_image_of_mem _ hx) ⟨j,mem_inter.mpr ⟨hh X hx hu,hj'⟩⟩,hi⟩

end FranklSeven
#print axioms FranklSeven.trial_total
#print axioms FranklSeven.union_rank
end

/-
# Upper bound for the mean logarithmic output price

The chosen price of a trace is its fiber size times a positive
rational function of the rank. The independent entropy inequality
for the trace law bounds the price averaged under pairwise union.
-/

noncomputable section
namespace FranklSeven
open Finset Real goldenRatio FranklDimension FranklPrice FranklPrice.Labelled UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J t : Finset α}

def entropy (F : Finset (Finset α)) (J : Finset α) :=
  avg (traceSet F J) (prob F J) (fun t => -log (prob F J t))

lemma entropy_eq (hne : F.Nonempty) (J : Finset α) :
    entropy F J = log #F - avg (traceSet F J) (prob F J) (logSize F J) := by
  have he : entropy F J = avg (traceSet F J) (prob F J)
      (fun t => log #F - logSize F J t) := by
    apply avg_congr
    intro t ht
    rw [log_prob hne ht,neg_sub]
  rw [he,avg_sub,avg_const (prob_sum hne J)]

lemma entropy_nn (hne : F.Nonempty) (J : Finset α) : 0 ≤ entropy F J := by
  apply sum_nonneg
  intro t ht
  have hu : prob F J t ≤ 1 := by
    rw [← prob_sum hne J]
    exact single_le_sum (fun x _ => prob_nn F J x) ht
  exact mul_nonneg (prob_nn _ _ _) (neg_nonneg.mpr
    (log_nonpos (prob_nn _ _ _) hu))

lemma trace_marginal (half : Half F J) (i : α) :
    (#(F.filter (fun X => i ∈ X ∩ J)) : ℝ) ≤ (#F : ℝ)/2 := by
  by_cases hi : i ∈ J
  · have h : 2 * (#(F.filter (i ∈ ·)) : ℝ) ≤ #F := by exact_mod_cast half i hi
    simp only [mem_inter,hi,and_true]
    linarith
  simp [hi]; positivity

lemma duplicates_cost (hne : F.Nonempty) (J : Finset α) :
    (∑ X ∈ F, log ((F.filter fun Y => X ∩ J = Y ∩ J).card)) =
      (#F : ℝ) * avg (traceSet F J) (prob F J) (logSize F J) := by
  rw [lift_avg hne]
  apply sum_congr rfl
  intro X _
  have eq : (F.filter fun Y => X ∩ J = Y ∩ J) = fiber F J (X ∩ J) := by
    ext Y
    simp only [fiber,mem_filter]
    tauto
  rw [eq]
  rfl

theorem priced_trace (hne : F.Nonempty) (uc : IsUnionClosed F) (half : Half F J)
    (w : Finset α → ℝ) (hw : ∀ t, 0 < w t) :
    φ / 2 * entropy F J +
      pairs (traceSet F J) (prob F J) (fun s t => log (w (s ∪ t))) ≤
      log (weight w (traceSet F J)) := by
  have h := pricedGrowth (traceSet F J) F (fun X => X ∩ J) w hw
    (fun X hx Y hy => mem_image.mpr ⟨_,uc X hx Y hy,union_inter_distrib_right _ _ _⟩)
    (trace_marginal half)
  have hn : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  have hp := lift_pairs hne J (fun s t => log (w (s ∪ t)))
  rw [entropy_eq hne]
  rw [duplicates_cost hne,← hp] at h
  apply le_of_mul_le_mul_left _ (mul_pos hn hn)
  linarith

def tag (F : Finset (Finset α)) (J t : Finset α) :=
  max 1 (#(fiber F J t) : ℝ) * price #t

lemma tag_pos (F : Finset (Finset α)) (J t : Finset α) : 0 < tag F J t :=
  mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (price_pos _)

lemma tag_value (ht : t ∈ traceSet F J) :
    tag F J t = (#(fiber F J t) : ℝ) * price #t := by
  have h : (1 : ℝ) ≤ #(fiber F J t) := by
    exact_mod_cast card_pos.mpr (fiber_nonempty ht)
  rw [tag,max_eq_right h]

lemma log_tag (ht : t ∈ traceSet F J) :
    log (tag F J t) = logSize F J t + log (price #t) := by
  have h : (0 : ℝ) < #(fiber F J t) := by exact_mod_cast card_pos.mpr (fiber_nonempty ht)
  rw [tag_value ht,log_mul h.ne' (price_pos _).ne']
  rfl

lemma total_log_tag (hne : F.Nonempty) (J : Finset α) :
    log (weight (tag F J) (traceSet F J)) ≤
      log #F + avg (traceSet F J) (prob F J) (fun t => price #t) - 1 := by
  let S := traceSet F J
  let p := prob F J
  have hn : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  have hs : S.Nonempty := trace_nonempty hne J
  have hp : 0 < avg S p (fun t => price #t) :=
    sum_pos (fun t ht => mul_pos (prob_pos hne ht) (price_pos _)) hs
  have eq : weight (tag F J) S = (#F : ℝ) * avg S p (fun t => price #t) := by
    unfold weight avg
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [tag_value ht,← mul_assoc,count_prob hne]
  rw [eq,log_mul hn.ne' hp.ne']
  linarith [log_le_sub_one_of_pos hp]

theorem upper (hne : F.Nonempty) (uc : IsUnionClosed F) (half : Half F J) :
    pairs (traceSet F J) (prob F J) (fun s t => log (tag F J (s ∪ t))) ≤
      avg (traceSet F J) (prob F J) (logSize F J) + 0.191 * entropy F J +
      avg (traceSet F J) (prob F J) (fun t => price #t) - 1 := by
  have h := (priced_trace hne uc half (tag F J) (tag_pos F J)).trans (total_log_tag hne J)
  have hphi : 0.809 ≤ φ / 2 := by nlinarith [goldenRatio_sq,goldenRatio_pos]
  have hbound := mul_le_mul_of_nonneg_right hphi (entropy_nn hne J)
  linarith [entropy_eq hne J]

end FranklSeven
#print axioms FranklSeven.priced_trace
#print axioms FranklSeven.upper
end

/-
# Lower bound for the mean logarithmic output price

The recovery argument from the dimension bound is applied to
each ordered pair of trace fibers. For two distinct triples, the
rank of the union lies between four and six. On equal traces
the lost price bonus costs at most 0.45 divided by the fiber size.
-/

noncomputable section
namespace FranklSeven
open Finset Real FranklDimension UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J s t : Finset α}

def cost (F : Finset (Finset α)) (J s t : Finset α) := retained (fiber F J s) (fiber F J t)
def fee (F : Finset (Finset α)) (J s t : Finset α) : ℝ :=
  if s = t then 0.45 / #(fiber F J s) else 0

lemma sum_fee (hne : F.Nonempty) (J : Finset α) :
    pairs (traceSet F J) (prob F J) (fee F J) = 0.45 / #F := by
  have hn : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  have he (s : Finset α) (hs : s ∈ traceSet F J) :
      avg (traceSet F J) (prob F J) (fee F J s) = 0.45 / #F := by
    have hf : (0 : ℝ) < #(fiber F J s) := by exact_mod_cast card_pos.mpr (fiber_nonempty hs)
    simp only [avg,fee,mul_ite,mul_zero,sum_ite_eq,if_pos hs,prob]
    field_simp
  exact (avg_congr he).trans (avg_const (prob_sum hne J) _)

lemma cost_bound (hne : F.Nonempty) (dom : Dominates F J) (half : Half F J) :
    avg (traceSet F J) (prob F J) (logSize F J) ≤
      2 * pairs (traceSet F J) (prob F J) (cost F J) := by
  unfold pairs
  rw [← avg_mul]
  apply avg_le (fun _ _ => prob_nn _ _ _)
  intro s hs
  exact half_projection (fiber F J s) (fiber_nonempty hs) (traceSet F J) (prob F J)
    (fun t => (fiber F J t).biUnion id) (fun _ _ => prob_nn _ _ _) (prob_sum hne J)
    (mask_bound (traceSet F J) (fiber F J) (bit J) (trace_cover dom)
      Subset.rfl (fun _ _ => prob_nn _ _ _) (prob_feature hne half))

lemma cost_pair (uc : IsUnionClosed F) (hs : s ∈ traceSet F J) (ht : t ∈ traceSet F J) :
    cost F J s t + cost F J t s ≤ logSize F J (s ∪ t) := by
  apply retained_pair (fiber_nonempty hs) (fiber_nonempty ht)
  intro X hx Y hy
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hy,hf⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨uc _ hx _ hy,by rw [union_inter_distrib_right,he,hf]⟩

lemma same_fee (hs : s ∈ traceSet F J) : 0.45 ≤ logSize F J s + fee F J s s := by
  have hn : (1 : ℝ) ≤ #(fiber F J s) := by exact_mod_cast card_pos.mpr (fiber_nonempty hs)
  have hp : (0 : ℝ) < #(fiber F J s) := by linarith
  have hh := tangent_lower hp (show (0 : ℝ) < 1 by norm_num)
  rw [log_one] at hh
  rw [logSize,fee,if_pos rfl]
  have hh' : 0.45 / (#(fiber F J s) : ℝ) =
      0.45 * (1 / (#(fiber F J s) : ℝ)) := by ring
  rw [hh']
  linarith [Real.log_natCast_nonneg #(fiber F J s)]

lemma triple_charge (uc : IsUnionClosed F)
    (hs : s ∈ traceSet F J) (ht : t ∈ traceSet F J) :
    cost F J s t + cost F J t s + 0.45 * (triple #s * triple #t) ≤
      logSize F J (s ∪ t) + (if 4 ≤ #(s ∪ t) ∧ #(s ∪ t) ≤ 6 then 0.45 else 0) +
        fee F J s t := by
  by_cases he : s = t
  · subst t
    have hc : cost F J s s = 0 := retained_self (fiber_nonempty hs)
    rw [hc,union_idempotent]
    have h := same_fee hs
    unfold triple
    split_ifs <;> linarith
  have hs' := cost_pair uc hs ht
  rw [fee,if_neg he]
  by_cases h3 : #s = 3 ∧ #t = 3
  · rw [if_pos (distinct_triples he h3.1 h3.2),triple,triple,if_pos h3.1,if_pos h3.2]
    linarith
  unfold triple
  split_ifs <;> first | linarith | tauto

lemma union_charge (uc : IsUnionClosed F)
    (shape : ∀ t ∈ traceSet F J, 3 ≤ #t ∧ #t ≤ 7)
    (hs : s ∈ traceSet F J) (ht : t ∈ traceSet F J) :
    cost F J s t + cost F J t s + 0.78 * (rank (s ∪ t) - 3.5) +
      0.45 * (triple #s * triple #t) - 0.8 ≤
    log (tag F J (s ∪ t)) + fee F J s t := by
  have hu := trace_union uc hs ht
  have h := price_lower (shape _ hu).1 (shape _ hu).2
  rw [log_tag hu]
  unfold tilt at h
  unfold rank
  linarith [triple_charge uc hs ht]

theorem lower (hne : F.Nonempty) (uc : IsUnionClosed F)
    (dom : Dominates F J) (half : Half F J)
    (shape : ∀ t ∈ traceSet F J, 3 ≤ #t ∧ #t ≤ 7) :
    avg (traceSet F J) (prob F J) (logSize F J) +
      0.78 * (1.5 * avg (traceSet F J) (prob F J) rank - 3.5) +
      0.45 * (2 * 0.77 * avg (traceSet F J) (prob F J) (fun t => triple #t) - 0.77^2) -
      0.8 ≤
    pairs (traceSet F J) (prob F J) (fun s t => log (tag F J (s ∪ t))) +
      0.45 / #F := by
  have hs := prob_sum hne J
  have h := pairs_le (fun x _ => prob_nn F J x) (S := traceSet F J)
    (fun _ ha _ hb => union_charge uc shape ha hb)
  rw [pairs_sub,pairs_add,pairs_add,pairs_add,pairs_flip _ _ (cost F J),
    pairs_mul,pairs_sub,pairs_const hs,pairs_mul,
    pairs_tensor _ _ (fun s => triple #s) (fun s => triple #s),
    pairs_const hs,pairs_add,sum_fee hne] at h
  linarith [cost_bound hne dom half,union_rank hne half,
    sq_nonneg (avg (traceSet F J) (prob F J) (fun t => triple #t) - 0.77)]

end FranklSeven
#print axioms FranklSeven.lower
end

/-
# Frankl's conjecture for at most seven maximal incidence columns

The contradiction uses rational price tables on the possible trace
sizes. No bound is imposed on the number of subordinate columns.
-/

noncomputable section
namespace FranklSeven
open Finset Real FranklDimension UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J : Finset α}

theorem residual_negative (hne : F.Nonempty) (hj : #J ≤ 7)
    (shape : ∀ t ∈ traceSet F J, 3 ≤ #t ∧ #t ≤ 7) :
    0.191 * entropy F J +
      avg (traceSet F J) (prob F J) (fun t => residual #t) + 0.45 / #F < 0 := by
  let S := traceSet F J
  let p := prob F J
  have hs : (∑ t ∈ S, p t) = 1 := prob_sum hne J
  have hh : avg S p (fun t => 0.191 * (-log (p t)) + residual #t + 0.45 / #F) <
      ∑ t ∈ S, 0.191 * (trial #t - p t) := by
    apply sum_lt_sum_of_nonempty (trace_nonempty hne J)
    intro t ht
    have hn : (1 : ℝ) ≤ (#F : ℝ) * p t := by
      rw [count_prob hne]
      exact_mod_cast card_pos.mpr (fiber_nonempty ht)
    exact one_price (shape t ht).1 (shape t ht).2 (prob_pos hne ht)
      (card_pos.mpr hne) hn
  have ht : (∑ t ∈ S, trial #t) ≤ 1 := trial_total hj (fun _ h => trace_subset h)
  rw [avg_add,avg_add,avg_mul,avg_const hs,← mul_sum,sum_sub_distrib,hs] at hh
  exact hh.trans_le (by linarith)

lemma residual_expand (hne : F.Nonempty) (J : Finset α) :
    avg (traceSet F J) (prob F J) (fun t => residual #t) =
      avg (traceSet F J) (prob F J) (fun t => price #t) - 1 -
      0.78 * (1.5 * avg (traceSet F J) (prob F J) rank - 3.5) + 0.8 +
      0.45 * 0.77^2 - 2 * 0.45 * 0.77 *
      avg (traceSet F J) (prob F J) (fun t => triple #t) -
      0.64 * (avg (traceSet F J) (prob F J) rank - 3.5) := by
  simp only [residual,avg_add,avg_sub,avg_mul,avg_const (prob_sum hne J)]
  rfl

theorem shape_impossible (hne : F.Nonempty) (uc : IsUnionClosed F)
    (dom : Dominates F J) (half : Half F J) (hj : #J ≤ 7)
    (shape : ∀ t ∈ traceSet F J, 3 ≤ #t ∧ #t ≤ 7) : False := by
  have hn := residual_negative hne hj shape
  rw [residual_expand hne] at hn
  linarith [lower hne uc dom half shape,upper hne uc half,mean_rank hne hj half]

lemma erase_properties (uc : IsUnionClosed F) (dom : Dominates F J) (st : StrictAt F J) :
    IsUnionClosed (F.erase ∅) ∧ Dominates (F.erase ∅) J ∧ Half (F.erase ∅) J := by
  refine ⟨?_,?_,?_⟩
  · intro X hx Y hy
    obtain ⟨hx',hx⟩ := mem_erase.mp hx
    exact mem_erase.mpr ⟨fun h => hx' (union_eq_empty.mp h).1,
      uc _ hx _ (mem_erase.mp hy).2⟩
  · intro u hu
    obtain ⟨X,hx,hux⟩ := mem_biUnion.mp hu
    obtain ⟨j,hj,hdom⟩ := dom u (mem_biUnion.mpr ⟨X,(mem_erase.mp hx).2,hux⟩)
    exact ⟨j,hj,fun Y hy => hdom Y (mem_erase.mp hy).2⟩
  intro j hj
  have h := st j hj
  have hle := card_le_card (show (F.erase ∅).filter (j ∈ ·) ⊆ F.filter (j ∈ ·) from by
    intro X hx
    obtain ⟨hx,hjx⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_erase.mp hx).2,hjx⟩)
  by_cases he : ∅ ∈ F
  · have hc := card_erase_add_one he
    omega
  rw [erase_eq_of_notMem he]
  exact h.le

theorem dominating_half [Nonempty α] (hne : F ≠ {∅}) (uc : IsUnionClosed F)
    (dom : Dominates F J) (hj : #J ≤ 7) :
    ∃ i, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  by_contra! h
  have strict (i : α) : 2 * #(F.filter (i ∈ ·)) < #F := by
    have hq : 2 * (#(F.filter (i ∈ ·)) : ℚ) < #F := by linarith [h i]
    exact_mod_cast hq
  have st : StrictAt F J := fun j _ => strict j
  have ne : (F.erase ∅).Nonempty := by
    by_contra hn
    obtain ⟨i⟩ := ‹Nonempty α›
    have hp := strict i
    have sub : F ⊆ {∅} := fun X hx => mem_singleton.mpr (by
      by_contra hh
      exact hn ⟨X,mem_erase.mpr ⟨hh,hx⟩⟩)
    exact hne (eq_of_subset_of_card_le sub (by rw [card_singleton]; omega))
  obtain ⟨uc',dom',half⟩ := erase_properties uc dom st
  exact shape_impossible ne uc' dom' half hj (strict_shape uc dom st hj)

theorem maximal_seven [Nonempty α] (hne : F ≠ {∅}) (uc : IsUnionClosed F)
    (hr : #(maximalColumns F) ≤ 7) :
    ∃ i, (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  obtain ⟨J,hj,dom,_⟩ := representatives F
  exact dominating_half hne uc dom (hj.trans_le hr)

end FranklSeven
#print axioms FranklSeven.residual_negative
#print axioms FranklSeven.shape_impossible
#print axioms FranklSeven.dominating_half
#print axioms FranklSeven.maximal_seven
end
