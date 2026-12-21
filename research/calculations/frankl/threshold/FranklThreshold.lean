import FranklSeven
import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Frequency tails and conditional Boolean cubes on maximal columns

Let m be the size of a union-closed family in which no frequency
exceeds one half. Let h count its distinct nonempty maximal columns
of frequency above b. No count is imposed on the remaining points.

* `maximal_spectrum` bounds the size in terms of the frequency
  excesses of those h columns.
* `many_or_half` and `three_eighths` give explicit lower bounds on h.
* `high_fiber` locates a single pattern of all low-frequency points
  above which many distinct high patterns are present.
* `maximal_cube` constructs a union-preserving section of a Boolean
  cube in that fiber, using the Sauer–Shelah argument.

The splitting induction adapts the companion PriceEntropy.lean,
with the same independent-union entropy input. For mathematical
details and credits see README.md and the companion modules.
-/

/-
# Price bound with an arbitrary budget of coordinate deficits

This adapts the finite splitting argument in PriceEntropy. At every
split, the omission mass may undershoot the chosen target. Charge that
coordinate the deficit times the maximum possible binary entropy.
-/

noncomputable section
open Real Finset goldenRatio FranklPrice FranklPrice.Labelled
namespace FranklThreshold
namespace Charge

variable {n β : Type*} [DecidableEq n] {R : Type}
variable (row : β → Finset n)
variable (w : Finset n → ℝ) (hw : ∀ X, 0 < w X)

abbrev ChargeRows (n : Type*) := Finset (Finset n)

omit [DecidableEq n] in
def cost (I : Finset R) (A : R → R → ChargeRows n) (B : R → Finset β) : ℝ :=
  ∑ r ∈ I, ∑ s ∈ I, mass (B r) * mass (B s) * log (weight w (A r s))

def duplicates (B : Finset β) :=
  ∑ x ∈ B, log (mass (B.filter fun y => row x = row y))

lemma duplicate_split (B : Finset β) (i : n) :
    (∑ u : Bool, duplicates row (Labelled.slice row i u B)) = duplicates row B := by
  unfold duplicates
  have hf (u) (x) (hx : x ∈ Labelled.slice row i u B) :
      ((Labelled.slice row i u B).filter fun y => row x = row y) =
      (B.filter fun y => row x = row y) := by
    ext y
    by_cases he : row x = row y
    · cases u <;> simp [Labelled.slice, he] at *
      all_goals tauto
    · simp [he]
  calc
    _ = ∑ u : Bool, ∑ x ∈ Labelled.slice row i u B, log (mass (B.filter fun y => row x = row y)) := by
      exact sum_congr rfl (fun u _ => sum_congr rfl (fun x hx => by rw [hf u x hx]))
    _ = _ := by
      rw [Fintype.sum_bool, add_comm]
      exact sum_filter_add_sum_filter_not _ (fun x => i ∈ row x) _

def info (I : Finset R) (B : R → Finset β) : ℝ :=
  ∑ r ∈ I, (mass (B r) * log (mass (B r)) - duplicates row (B r))

def branches (i : n) (B : R → Finset β) (r : R × Bool) :=
  Labelled.slice row i r.2 (B r.1)

def targets (i : n) (A : R → R → ChargeRows n) (r s : R × Bool) :=
  Labelled.slice id i (r.2 && s.2) (A r.1 s.1)

lemma commute (i j : n) (u : Bool) (B : Finset β) :
    Labelled.slice row j true (Labelled.slice row i u B) = Labelled.slice row i u (Labelled.slice row j true B) := by
  cases u <;> ext <;> simp [Labelled.slice] <;> tauto

lemma total_omit (I : Finset R) (B : R → Finset β) (i j : n) :
    (∑ r ∈ I ×ˢ (univ : Finset Bool), mass (Labelled.slice row j true (branches row i B r))) =
    ∑ r ∈ I, mass (Labelled.slice row j true (B r)) := by
  rw [sum_product]
  apply sum_congr rfl
  intro r _
  simp only [branches, Fintype.sum_bool, commute row i j, slice_sum]

lemma total_loss (I : Finset R) (B : R → Finset β) (i : n) :
    info row (I ×ˢ univ) (branches row i B) + (∑ r ∈ I, entropyLoss row i (B r)) = info row I B := by
  unfold info
  rw [sum_product, ← sum_add_distrib]
  simp only [branches]
  apply sum_congr rfl
  intro r _
  rw [sum_sub_distrib, duplicate_split]
  linarith [split_loss row i (B r)]

omit [DecidableEq n] in
lemma exchange (I : Finset R) (f g : R → ℝ) (c : ℝ) :
    (∑ r ∈ I, ∑ s ∈ I, c / 2 * (f r * g s + f s * g r)) =
    c * (∑ r ∈ I, f r) * (∑ r ∈ I, g r) := by
  simp only [← mul_sum, sum_add_distrib, ← sum_mul]
  ring

include hw in
lemma budget (I : Finset R) (A : R → R → ChargeRows n) (B : R → Finset β)
    (h : ∀ r ∈ I, ∀ s ∈ I, ∀ x ∈ B r, ∀ y ∈ B s, row x ∪ row y ∈ A r s)
    {c d : ℝ} (hc : ProductBound c) (hnn : 0 ≤ c) (i : n)
    (hf : d ≤ ∑ r ∈ I, mass (Labelled.slice row i true (B r))) :
    cost w (I ×ˢ univ) (targets i A) (branches row i B) +
      c * d * (∑ r ∈ I, entropyLoss row i (B r)) ≤ cost w I A B := by
  have ht : 0 ≤ ∑ r ∈ I, entropyLoss row i (B r) := sum_nonneg (fun _ _ => loss_nn row _ _)
  refine le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hnn) ht) _) ?_
  rw [← exchange I (fun r => mass (Labelled.slice row i true (B r))) (fun r => entropyLoss row i (B r)) c]
  unfold cost
  rw [sum_product, ← sum_add_distrib]
  apply sum_le_sum
  intro r hr
  simp only [sum_product]
  rw [sum_comm (s := univ) (t := I), ← sum_add_distrib]
  simp only [branches, targets]
  apply sum_le_sum
  intro s hs
  exact cellGrowth row w hw hc i (h r hr s hs)

def separates (S : Finset n) (B : Finset β) :=
  ∀ x ∈ B, ∀ y ∈ B, (∀ i ∈ S, i ∈ row x ↔ i ∈ row y) → row x = row y

lemma branch_separates {i : n} {S : Finset n} {B : Finset β} (u : Bool)
    (h : separates row (insert i S) B) : separates row S (Labelled.slice row i u B) := by
  intro x hx y hy he
  have ⟨hx',h₁⟩ := slice_mem row hx
  have ⟨hy',h₂⟩ := slice_mem row hy
  apply h _ hx' _ hy'
  intro j hj
  rcases mem_insert.mp hj with rfl | hh
  · tauto
  exact he j hh

lemma empty_info (I : Finset R) (B : R → Finset β)
    (h : ∀ r ∈ I, separates row ∅ (B r)) : info row I B = 0 := by
  apply sum_eq_zero
  intro r hr
  have hh : duplicates row (B r) = mass (B r) * log (mass (B r)) := by
    calc
      _ = ∑ _ ∈ B r, log (mass (B r)) := by
        apply sum_congr rfl
        intro x hx
        have he : ((B r).filter fun y => row x = row y) = B r :=
          filter_eq_self.mpr (fun y hy => h r hr x hx y hy (by simp))
        rw [he]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl
  exact sub_eq_zero.mpr hh.symm

def paid (I : Finset R) (B : R → Finset β) :=
  ∑ r ∈ I, ∑ x ∈ B r, ∑ s ∈ I, ∑ y ∈ B s, log (w (row x ∪ row y))

lemma branch_sum (I : Finset R) (B : R → Finset β) (i : n) (f : β → ℝ) :
    (∑ t ∈ I ×ˢ univ, ∑ x ∈ branches row i B t, f x) =
      ∑ t ∈ I, ∑ x ∈ B t, f x := by
  rw [sum_product]
  apply sum_congr rfl
  intro t _
  simp only [Fintype.sum_bool,branches,Labelled.slice,↓reduceIte,Bool.false_eq_true]
  rw [add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

lemma paid_refine (I : Finset R) (B : R → Finset β) (i : n) :
    paid row w (I ×ˢ univ) (branches row i B) = paid row w I B := by
  unfold paid
  rw [branch_sum row I B i]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => branch_sum row I B i _))

include hw in
lemma paid_bound (I : Finset R) (A : R → R → ChargeRows n) (B : R → Finset β)
    (h : ∀ r ∈ I, ∀ s ∈ I, ∀ x ∈ B r, ∀ y ∈ B s, row x ∪ row y ∈ A r s) :
    paid row w I B ≤ cost w I A B := by
  apply sum_le_sum
  intro r hr
  rw [sum_comm]
  apply sum_le_sum
  intro s hs
  calc
    _ ≤ ∑ _x ∈ B r, ∑ _y ∈ B s, log (weight w (A r s)) := by
      exact sum_le_sum (fun x hx => sum_le_sum (fun y hy =>
        log_le_log (hw _) (weight_contains w hw (h r hr s hs x hx y hy))))
    _ = _ := by simp only [sum_const,nsmul_eq_mul,mass]; ring

lemma loss_le (I : Finset R) (B : R → Finset β) (i : n) :
    (∑ r ∈ I, entropyLoss row i (B r)) ≤ (∑ r ∈ I, mass (B r)) * log 2 := by
  rw [sum_mul]
  exact sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left binEntropy_le_log_two (mass_nn (B r)))

lemma mass_split (I : Finset R) (B : R → Finset β) (i : n) :
    (∑ r ∈ I ×ˢ univ, mass (branches row i B r)) = ∑ r ∈ I, mass (B r) := by
  rw [sum_product]
  simp only [branches, Fintype.sum_bool, slice_sum]

include hw in
theorem partition_charge {d m : ℝ}
    (z : n → ℝ) (hz : ∀ i, 0 ≤ z i) (hm : 0 ≤ m)
    (S : Finset n) (I : Finset R) (A : R → R → ChargeRows n) (B : R → Finset β)
    (h : ∀ r ∈ I, ∀ s ∈ I, ∀ x ∈ B r, ∀ y ∈ B s, row x ∪ row y ∈ A r s)
    (hsep : ∀ r ∈ I, separates row S (B r))
    (htot : (∑ r ∈ I, mass (B r)) = m)
    (hf : ∀ i ∈ S, d - m * z i ≤ ∑ r ∈ I, mass (Labelled.slice row i true (B r))) :
    φ * d * info row I B + paid row w I B ≤
      cost w I A B + φ * m * m * log 2 * ∑ i ∈ S, z i := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    rw [empty_info row I B hsep, mul_zero,zero_add,sum_empty,mul_zero,add_zero]
    exact paid_bound row w hw I A B h
  | @insert i S hi ih =>
    have hh := ih (I ×ˢ univ) (targets i A) (branches row i B)
    have h' : ∀ r ∈ I ×ˢ univ, ∀ s ∈ I ×ˢ univ, ∀ x ∈ branches row i B r,
        ∀ y ∈ branches row i B s, row x ∪ row y ∈ targets i A r s := by
      intro r hr s hs
      exact slice_union row (h _ (mem_product.mp hr).1 _ (mem_product.mp hs).1) _ _
    have hs : ∀ r ∈ I ×ˢ univ, separates row S (branches row i B r) :=
      fun _ hr => branch_separates row _ (hsep _ (mem_product.mp hr).1)
    have ht : ∀ j ∈ S, d - m * z j ≤ ∑ r ∈ I ×ˢ univ, mass (Labelled.slice row j true (branches row i B r)) := by
      intro j hj
      rw [total_omit]
      exact hf j (mem_insert_of_mem hj)
    have hnext := hh h' hs ((mass_split row I B i).trans htot) ht
    rw [paid_refine row w I B i] at hnext
    have hle := loss_le row I B i
    rw [htot] at hle
    have he := mul_le_mul_of_nonneg_left hle
      (mul_nonneg goldenRatio_pos.le (mul_nonneg hm (hz i)))
    rw [← total_loss row I B i, sum_insert hi]
    linarith only [hnext,he,budget row w hw I A B h entropyProduct goldenRatio_pos.le i
      (hf i (mem_insert_self ..))]

end Charge

open Charge
variable {n β : Type*} [DecidableEq n]

/-- The entropy charge for an arbitrary coordinate-dependent deficit z. -/
theorem price_deficit (A : Finset (Finset n)) (I : Finset β) (row : β → Finset n)
    (w : Finset n → ℝ) (hw : ∀ X, 0 < w X)
    (h : ∀ i ∈ I, ∀ j ∈ I, row i ∪ row j ∈ A)
    (S : Finset n) (hs : ∀ i ∈ I, row i ⊆ S)
    (b : ℝ) (z : n → ℝ) (hz : ∀ i, 0 ≤ z i)
    (hf : ∀ x ∈ S, ((I.filter fun i => x ∈ row i).card : ℝ) ≤ (b + z x) * I.card) :
    φ * (1-b) * I.card * ((I.card : ℝ) * log I.card -
      (∑ i ∈ I, log ((I.filter fun j => row i = row j).card))) +
      (∑ i ∈ I, ∑ j ∈ I, log (w (row i ∪ row j))) ≤
      (I.card : ℝ) * I.card * (log (weight w A) + φ * log 2 * ∑ x ∈ S, z x) := by
  have hsep : separates row S I := by
    intro x hx y hy he
    ext i
    exact ⟨fun hi => (he i (hs x hx hi)).mp hi, fun hi => (he i (hs y hy hi)).mpr hi⟩
  have hd (i : n) (hi : i ∈ S) :
      (1-b) * mass I - mass I * z i ≤ mass (Labelled.slice row i true I) := by
    have hg : mass (Labelled.slice row i false I) ≤ (b + z i) * mass I := hf i hi
    linarith [slice_sum row i I]
  have hp := partition_charge row w hw (d := (1-b) * mass I) z hz (mass_nn I) S
    ({()} : Finset Unit) (fun _ _ => A) (fun _ => I)
    (fun _ _ _ _ => h) (fun _ _ => hsep) (by simp) (fun i hi => by simpa using hd i hi)
  simp only [info, cost, paid, sum_singleton] at hp
  change φ * (1-b) * mass I * (mass I * log (mass I) - duplicates row I) + _ ≤
    mass I * mass I * (log (weight w A) + φ * log 2 * ∑ x ∈ S, z x)
  linarith

end FranklThreshold
#print axioms FranklThreshold.price_deficit
end

/-
# Compression using only a small part of the trace

All trace coordinates are fixed on a single fiber. Remove them before
applying the projection bound. Only the coordinates left over need
domination, so the number of features in the thinning argument can be
strictly smaller than the size of the trace alphabet.
-/

noncomputable section
namespace FranklThreshold
open Finset Real UnionClosed FranklDimension FranklSeven

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J H t : Finset α}

def CoverRest (F : Finset (Finset α)) (J H : Finset α) :=
  ∀ u ∈ F.biUnion id, u ∉ J → ∃ j ∈ H, ∀ X ∈ F, u ∈ X → j ∈ X

def outside (F : Finset (Finset α)) (J t : Finset α) :=
  (fiber F J t).image (· \ J)

lemma outside_card (F : Finset (Finset α)) (J t : Finset α) :
    #(outside F J t) = #(fiber F J t) := by
  apply card_image_of_injOn
  intro X hx Y hy he
  have e : X ∩ J = Y ∩ J := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  change X \ J = Y \ J at he
  ext u
  by_cases hu : u ∈ J
  · simpa [hu] using (Finset.ext_iff.mp e u)
  simpa [hu] using (Finset.ext_iff.mp he u)

lemma outside_ne (ht : t ∈ traceSet F J) : (outside F J t).Nonempty :=
  (fiber_nonempty ht).image _

lemma outside_cover (sub : H ⊆ J) (dom : CoverRest F J H) (u : α) :
    (∀ t ∈ traceSet F J, u ∉ (outside F J t).biUnion id) ∨
      ∃ j : H, ∀ t ∈ traceSet F J,
        (if u ∈ (outside F J t).biUnion id then 1 else 0 : ℝ) ≤ bit H t j := by
  by_cases hu : u ∈ F.biUnion id ∧ u ∉ J
  · obtain ⟨j,hj,h⟩ := dom u hu.1 hu.2
    refine .inr ⟨⟨j,hj⟩,?_⟩
    intro t _
    by_cases ht : u ∈ (outside F J t).biUnion id
    · obtain ⟨Z,hz,huz⟩ := mem_biUnion.mp ht
      obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      have hmem : j ∈ t := he ▸ mem_inter.mpr ⟨h _ hx (mem_sdiff.mp huz).1,sub hj⟩
      simp [bit,ht,hmem]
    simp only [if_neg ht,bit]
    split <;> norm_num
  left
  intro t _ ht
  obtain ⟨Z,hz,huz⟩ := mem_biUnion.mp ht
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hux,huJ⟩ := mem_sdiff.mp huz
  exact hu ⟨mem_biUnion.mpr ⟨X,(mem_filter.mp hx).1,hux⟩,huJ⟩

lemma outside_pair (uc : IsUnionClosed F) (half : Half F J) :
    PairBound (traceSet F J) (outside F J) (log ((#F : ℝ)/2)) := by
  intro s hs t ht hne
  obtain ⟨A,ha,hA⟩ := union_pair_bound uc half _ hs _ ht hne
  have pair : ∀ X ∈ outside F J s, ∀ Y ∈ outside F J t, X ∪ Y ∈ A.image (· \ J) := by
    intro X hx Y hy
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hy
    refine mem_image.mpr ⟨_,hA _ hu _ hv,?_⟩
    ext i
    simp only [mem_sdiff,mem_union]
    tauto
  refine ⟨_,?_,pair⟩
  obtain ⟨X,hx⟩ := outside_ne hs
  obtain ⟨Y,hy⟩ := outside_ne ht
  refine le_trans (log_le_log ?_ (Nat.cast_le.mpr card_image_le)) ha
  exact_mod_cast card_pos.mpr ⟨_,pair _ hx _ hy⟩

/-- Only H needs to be retained in the compressed measure.
The independent entropy of the whole trace still appears on the right. -/
theorem compress (hm : 2 ≤ #F) (uc : IsUnionClosed F) (half : Half F J)
    (sub : H ⊆ J) (dom : CoverRest F J H) :
    log #F + #H * log 2 ≤ ((#H : ℝ) + 1) * entropy F J := by
  have hne : F.Nonempty := card_pos.mp (by omega)
  let S := traceSet F J
  let B := outside F J
  let x := bit H
  let w := prob F J
  have hw (i) (_ : i ∈ S) : 0 ≤ w i := prob_nn _ _ _
  obtain ⟨T,ht,hr,q,hq,hqs,hqx,hqf⟩ := thin S x (fun i => volume (B i)) w hw (prob_sum hne J)
  have bound : ∀ j : H, (∑ i ∈ T, q i * x i j) ≤ 1/2 := by
    intro j
    rw [hqx]
    exact prob_feature hne half ⟨j,sub j.2⟩
  have hM : 0 ≤ log ((#F : ℝ)/2) := log_nonneg (by
    have hh : (2 : ℝ) ≤ #F := by exact_mod_cast hm
    linarith)
  have cost := restricted_budget T q B hq hqs (fun _ hi => outside_ne (ht hi))
    (mask_bound S B x (outside_cover sub dom) ht hq bound) hM
    (fun _ hi _ hj => outside_pair uc half _ (ht hi) _ (ht hj))
  have h := collision_bound hqs hr hM (hqf.trans cost)
  have hn : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  simp only [Fintype.card_coe,B,volume,outside_card,log_div hn.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h
  rw [entropy_eq hne]
  change ((#H : ℝ) + 1) * avg (traceSet F J) (prob F J) (logSize F J) ≤
    #H * (log #F - log 2) at h
  linarith

end FranklThreshold
#print axioms FranklThreshold.compress
end

/-
# Marginal frequency spectrum of maximal columns

An arbitrary set J of observed points may include many low-frequency
points, and may be much larger than the set H used in compression.
The entropy of its trace is bounded by a sum of frequency excesses.
-/

noncomputable section
namespace FranklThreshold
open Finset Real goldenRatio FranklPrice.Labelled FranklDimension FranklSeven UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J H t : Finset α}

def rate (F : Finset (Finset α)) (C : Finset (Finset α)) : ℝ := (#C : ℝ) / #F

def excess (F : Finset (Finset α)) (b : ℝ) (x : α) := max 0 (rate F (incidence F x) - b)

def amount (F : Finset (Finset α)) (J t : Finset α) := max 1 (#(fiber F J t) : ℝ)

lemma amount_eq (ht : t ∈ traceSet F J) : amount F J t = #(fiber F J t) :=
  max_eq_right (by exact_mod_cast card_pos.mpr (fiber_nonempty ht))

lemma price_amount (hne : F.Nonempty) (uc : IsUnionClosed F) (J : Finset α) (b : ℝ) :
    φ * (1-b) * entropy F J +
      pairs (traceSet F J) (prob F J) (fun s t => logSize F J (s ∪ t)) ≤
      log #F + φ * log 2 * ∑ x ∈ J, excess F b x := by
  have hn : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  have hf : ∀ x ∈ J, (#(F.filter fun X => x ∈ X ∩ J) : ℝ) ≤ (b + excess F b x) * #F := by
    intro x hx
    simp only [mem_inter,hx,and_true]
    apply (div_le_iff₀ hn).mp
    change rate F (incidence F x) ≤ _
    exact sub_le_iff_le_add'.mp (le_max_right _ _)
  have h := price_deficit (traceSet F J) F (fun X => X ∩ J) (amount F J)
    (fun _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (fun X hx Y hy => mem_image.mpr ⟨_,uc X hx Y hy,union_inter_distrib_right _ _ _⟩)
    J (fun _ _ => inter_subset_right) b (excess F b) (fun _ => le_max_left _ _) hf
  have hw : weight (amount F J) (traceSet F J) = #F :=
    (sum_congr rfl (fun _ ht => amount_eq ht)).trans (all_traces F J)
  have hp := lift_pairs hne J (fun s t => log (amount F J (s ∪ t)))
  have he : pairs (traceSet F J) (prob F J) (fun s t => log (amount F J (s ∪ t))) =
      pairs (traceSet F J) (prob F J) (fun s t => logSize F J (s ∪ t)) := by
    exact pairs_congr (fun _ hs _ ht => congrArg log (amount_eq (trace_union uc hs ht)))
  rw [entropy_eq hne]
  rw [duplicates_cost hne,← hp,he,hw] at h
  apply le_of_mul_le_mul_left _ (mul_pos hn hn)
  linarith

/-- The independent-union threshold (3−√5)/2. -/
def cutoff : ℝ := 2 - φ

lemma cutoff_mul : φ * cutoff = φ - 1 := by unfold cutoff; linarith [goldenRatio_sq]

/-- A bound for the entropy of any dominating projection, in terms of
the total excess of its column frequencies above an arbitrary threshold. -/
theorem trace_excess (hne : F.Nonempty) (uc : IsUnionClosed F) (half : Half F J)
    (dom : Dominates F J) (b : ℝ) :
    (cutoff - b) * entropy F J ≤ log 2 * ∑ x ∈ J, excess F b x := by
  have h := pairs_le (fun x _ => prob_nn F J x) (S := traceSet F J)
    (fun _ hs _ ht => cost_pair uc hs ht)
  rw [pairs_add,pairs_flip _ _ (cost F J)] at h
  have hc := congrArg (fun x => x * entropy F J) cutoff_mul
  apply le_of_mul_le_mul_left _ goldenRatio_pos
  linarith only [h,hc,price_amount hne uc J b,cost_bound hne dom half,entropy_eq hne J]

theorem balanced_spectrum (hm : 2 ≤ #F) (uc : IsUnionClosed F) (half : Half F J)
    (dom : Dominates F J) (sub : H ⊆ J) (hc : CoverRest F J H)
    {b : ℝ} (hb : b ≤ cutoff) :
    (cutoff - b) * (log #F + #H * log 2) ≤
      ((#H : ℝ)+1) * (log 2 * ∑ x ∈ J, excess F b x) := by
  have hne : F.Nonempty := card_pos.mp (by omega)
  have h := mul_le_mul_of_nonneg_left (compress hm uc half sub hc) (sub_nonneg.mpr hb)
  have h' := mul_le_mul_of_nonneg_left (trace_excess hne uc half dom b)
    (show 0 ≤ (#H : ℝ) + 1 by positivity)
  linarith only [h,h']

lemma incidence_rate (hne : F.Nonempty) (half : ∀ i, 2 * #(incidence F i) ≤ #F)
    (x : α) : rate F (incidence F x) ≤ 1/2 := by
  have hn : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  have hh : 2 * (#(incidence F x) : ℝ) ≤ #F := by exact_mod_cast half x
  exact (div_le_iff₀ hn).mpr (by linarith)

/-- Include H in the trace and expose every other point that has
frequency at most b. This set decides all surplus frequencies. -/
def observe (F : Finset (Finset α)) (H : Finset α) (b : ℝ) :=
  H ∪ (F.biUnion id).filter fun i => rate F (incidence F i) ≤ b

def CoversHigh (F : Finset (Finset α)) (H : Finset α) (b : ℝ) : Prop :=
  ∀ i ∈ F.biUnion id, b < rate F (incidence F i) → ∃ j ∈ H, ∀ X ∈ F, i ∈ X → j ∈ X

lemma observe_rest {b : ℝ} (cov : CoversHigh F H b) :
    CoverRest F (observe F H b) H := by
  intro i hi hu
  exact cov i hi (lt_of_not_ge (fun hr => hu (mem_union_right _ (mem_filter.mpr ⟨hi,hr⟩))))

lemma observe_dom {b : ℝ} (cov : CoversHigh F H b) : Dominates F (observe F H b) := by
  intro i hi
  by_cases ht : i ∈ observe F H b
  · exact ⟨i,ht,fun _ _ => id⟩
  obtain ⟨j,hj,h⟩ := observe_rest cov i hi ht
  exact ⟨j,mem_union_left _ hj,h⟩

lemma observe_charge (F : Finset (Finset α)) (H : Finset α) (b : ℝ) :
    (∑ x ∈ observe F H b, excess F b x) = ∑ x ∈ H, excess F b x := by
  symm
  apply sum_subset (subset_union_left)
  intro i hi hn
  have hr := (mem_filter.mp ((mem_union.mp hi).resolve_left hn)).2
  exact max_eq_left (sub_nonpos.mpr hr)

/-- A high-frequency cover can ignore all lower-frequency points. -/
theorem high_cover (hm : 2 ≤ #F) (uc : IsUnionClosed F)
    (half : ∀ i, 2 * #(incidence F i) ≤ #F)
    {b : ℝ} (hb : b ≤ cutoff) (cov : CoversHigh F H b) :
    (cutoff - b) * (log #F + #H * log 2) ≤
      ((#H : ℝ)+1) * (log 2 * ∑ x ∈ H, excess F b x) := by
  rw [← observe_charge F H b]
  exact balanced_spectrum hm uc (fun i _ => half i) (observe_dom cov)
    subset_union_left (observe_rest cov) hb

end FranklThreshold
#print axioms FranklThreshold.trace_excess
#print axioms FranklThreshold.high_cover
end

/-
# Maximal-column tail inequalities

Only distinct inclusion-maximal nonempty columns above the threshold
are counted. No inequality is needed for the number of other columns.
-/

noncomputable section
namespace FranklThreshold
open Finset Real goldenRatio FranklDimension UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {b : ℝ}

def heavy (F : Finset (Finset α)) (b : ℝ) :=
  (maximalColumns F).filter fun C => b < rate F C

lemma high_representatives (F : Finset (Finset α)) (b : ℝ) :
    ∃ H : Finset α, CoversHigh F H b ∧ #H = #(heavy F b) ∧
      (∀ i ∈ H, incidence F i ∈ heavy F b) ∧
      (∑ x ∈ H, excess F b x) = ∑ C ∈ heavy F b, (rate F C - b) := by
  classical
  have h (t : heavy F b) : ∃ j, incidence F j = t := by
    obtain ⟨j,_,he⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp t.2).1).1
    exact ⟨j,he⟩
  choose g hg using h
  have inj : Function.Injective g := by
    intro A B he
    exact Subtype.ext ((hg A).symm.trans ((congrArg (incidence F) he).trans (hg B)))
  refine ⟨(heavy F b).attach.image g,?_,(card_image_of_injective _ inj).trans card_attach,?_,?_⟩
  · intro i hi hr
    obtain ⟨B,hb,hs⟩ := dominates_above (show incidence F i ∈ columns F from
      mem_image_of_mem _ hi)
    have hb' : b < rate F B := hr.trans_le
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) (Nat.cast_nonneg _))
    let t : heavy F b := ⟨B,mem_filter.mpr ⟨hb,hb'⟩⟩
    refine ⟨g t,mem_image_of_mem _ (mem_attach _ t),?_⟩
    intro X hx hix
    have hh : X ∈ incidence F (g t) := by
      rw [hg t]
      exact hs (mem_filter.mpr ⟨hx,hix⟩)
    exact (mem_filter.mp hh).2
  · intro i hi
    obtain ⟨t,_,rfl⟩ := mem_image.mp hi
    rw [hg]
    exact t.2
  rw [sum_image inj.injOn,← sum_attach (heavy F b) (fun C => rate F C - b)]
  apply sum_congr rfl
  intro C _
  rw [excess,hg,max_eq_right (sub_nonneg.mpr (mem_filter.mp C.2).2.le)]

theorem maximal_spectrum (hm : 2 ≤ #F) (uc : IsUnionClosed F)
    (half : ∀ i, 2 * #(incidence F i) ≤ #F) (hb : b ≤ cutoff) :
    (cutoff - b) * (log #F + #(heavy F b) * log 2) ≤
      ((#(heavy F b) : ℝ)+1) * (log 2 * ∑ C ∈ heavy F b, (rate F C - b)) := by
  obtain ⟨H,cov,hc,_,he⟩ := high_representatives F b
  rw [← he,← hc]
  exact high_cover hm uc half hb cov

lemma cutoff_half : cutoff ≤ 1/2 := by
  unfold cutoff
  nlinarith [goldenRatio_sq,goldenRatio_pos]

theorem tail_bound (hm : 2 ≤ #F) (uc : IsUnionClosed F)
    (half : ∀ i, 2 * #(incidence F i) ≤ #F) (hb : b ≤ cutoff) :
    (cutoff - b) * (log #F - (#(heavy F b) : ℝ)^2 * log 2) ≤
      (1/2 - cutoff) * #(heavy F b) * (#(heavy F b)+1) * log 2 := by
  have hne : F.Nonempty := card_pos.mp (by omega)
  have hcharge : (∑ C ∈ heavy F b, (rate F C - b)) ≤ #(heavy F b) * (1/2 - b) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro C hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp (mem_filter.mp hc).1).1
    linarith [incidence_rate hne half i]
  have hl := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hcharge (log_pos (by norm_num : (1 : ℝ) < 2)).le)
    (show 0 ≤ (#(heavy F b) : ℝ)+1 by positivity)
  linarith only [hl,maximal_spectrum hm uc half hb]

/-- For k below this quantitative barrier there must be at least k+1
distinct maximal columns of frequency strictly greater than b. -/
theorem many_high (hm : 2 ≤ #F) (uc : IsUnionClosed F)
    (half : ∀ i, 2 * #(incidence F i) ≤ #F) (hb : b ≤ cutoff) {k : ℕ}
    (h : (1/2 - cutoff) * k * ((k : ℝ)+1) * log 2 <
      (cutoff - b) * (log #F - (k : ℝ)^2 * log 2)) :
    k < #(heavy F b) := by
  by_contra! hh
  have hcast : (#(heavy F b) : ℝ) ≤ k := by exact_mod_cast hh
  have h1 := sub_nonneg.mpr hb
  have h2 := sub_nonneg.mpr cutoff_half
  have h3 := log_pos (by norm_num : (1 : ℝ) < 2)
  apply not_le.mpr h
  calc
    _ ≤ (cutoff - b) * (log #F - (#(heavy F b) : ℝ)^2 * log 2) := by gcongr
    _ ≤ _ := (tail_bound hm uc half hb).trans (by gcongr)

theorem many_or_half (hm : 2 ≤ #F) (uc : IsUnionClosed F) (hb : b ≤ cutoff) {k : ℕ}
    (h : (1/2 - cutoff) * k * ((k : ℝ)+1) * log 2 <
      (cutoff - b) * (log #F - (k : ℝ)^2 * log 2)) :
    (∃ i, #F < 2 * #(incidence F i)) ∨ k < #(heavy F b) := by
  by_cases half : ∀ i, 2 * #(incidence F i) ≤ #F
  · exact .inr (many_high hm uc half hb h)
  push Not at half
  exact .inl half

end FranklThreshold
#print axioms FranklThreshold.maximal_spectrum
#print axioms FranklThreshold.tail_bound
#print axioms FranklThreshold.many_or_half
end

/-
# Pricing a low-frequency prefix before the remaining coordinates

The two input maps agree on each coordinate of the prefix. Charge
those coordinates first, so that the remaining information is the
conditional entropy above that prefix.
-/

noncomputable section
open Real Finset goldenRatio FranklPrice FranklPrice.Labelled
namespace FranklThreshold
namespace Charge

variable {n β : Type*} [DecidableEq n] {R : Type}
variable (row lo : β → Finset n)
variable (w : Finset n → ℝ) (hw : ∀ X, 0 < w X)

lemma align (B : Finset β) (i : n) (he : ∀ x, i ∈ row x ↔ i ∈ lo x) (u : Bool) :
    Labelled.slice row i u B = Labelled.slice lo i u B := by
  cases u <;> ext <;> simp [Labelled.slice,he]

omit [DecidableEq n] in
lemma weaker {B C : Finset β} {S : Finset n}
    (hs : separates row S B) (sub : C ⊆ B) : separates row S C :=
  fun x hx y hy => hs x (sub hx) y (sub hy)

include hw in
theorem partition_two {d e m : ℝ} (hm : 0 ≤ m)
    (S U : Finset n) (I : Finset R) (A : R → R → ChargeRows n) (B : R → Finset β)
    (h : ∀ r ∈ I, ∀ s ∈ I, ∀ x ∈ B r, ∀ y ∈ B s, row x ∪ row y ∈ A r s)
    (hsep : ∀ r ∈ I, separates row U (B r))
    (hlow : ∀ r ∈ I, separates lo S (B r))
    (htot : (∑ r ∈ I, mass (B r)) = m)
    (hu : ∀ i ∈ U, e ≤ ∑ r ∈ I, mass (Labelled.slice row i true (B r)))
    (hf : ∀ i ∈ S, d ≤ ∑ r ∈ I, mass (Labelled.slice row i true (B r)))
    (he : ∀ i ∈ S, ∀ x, i ∈ row x ↔ i ∈ lo x) :
    φ * e * info row I B + φ * (d-e) * info lo I B + paid row w I B ≤ cost w I A B := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    rw [empty_info lo I B hlow, mul_zero,add_zero]
    simpa using partition_charge row w hw (d := e) (fun _ => 0) (fun _ => le_rfl) hm
      U I A B h hsep htot (by simpa using hu)
  | @insert i S _ ih =>
    have ha (B : Finset β) := align row lo B i (he i (mem_insert_self ..))
    have hb : branches row i B = branches lo i B := funext (fun _ => ha _ _)
    have hh := ih (I ×ˢ univ) (targets i A) (branches row i B)
    have h' : ∀ r ∈ I ×ˢ univ, ∀ s ∈ I ×ˢ univ, ∀ x ∈ branches row i B r,
        ∀ y ∈ branches row i B s, row x ∪ row y ∈ targets i A r s := by
      intro r hr s hs
      exact slice_union row (h _ (mem_product.mp hr).1 _ (mem_product.mp hs).1) _ _
    have hs : ∀ r ∈ I ×ˢ univ, separates row U (branches row i B r) :=
      fun _ hr => weaker row (hsep _ (mem_product.mp hr).1) (fun _ hx => (slice_mem row hx).1)
    have hl : ∀ r ∈ I ×ˢ univ, separates lo S (branches row i B r) := by
      rw [hb]
      exact fun _ hr => branch_separates lo _ (hlow _ (mem_product.mp hr).1)
    have hnext := hh h' hs hl ((mass_split row I B i).trans htot)
      (fun j hj => by rw [total_omit]; exact hu j hj)
      (fun j hj => by rw [total_omit]; exact hf j (mem_insert_of_mem hj))
      (fun j hj => he j (mem_insert_of_mem hj))
    rw [paid_refine row w I B i] at hnext
    have het := total_loss lo I B i
    have hos : (∑ r ∈ I, entropyLoss lo i (B r)) = ∑ r ∈ I, entropyLoss row i (B r) := by
      simp only [entropyLoss,ha]
    rw [← hb,hos] at het
    rw [← total_loss row I B i, ← het]
    linarith only [hnext,budget row w hw I A B h entropyProduct goldenRatio_pos.le i
      (hf i (mem_insert_self ..))]

end Charge

open Charge FranklSeven FranklDimension UnionClosed
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J L : Finset α}

lemma separated (J : Finset α) (F : Finset (Finset α)) :
    separates (fun X => X ∩ J) J F := by
  intro X _ Y _ h
  ext i
  by_cases hi : i ∈ J
  · exact h i hi
  simp [hi]

theorem prefix_price (hne : F.Nonempty) (uc : IsUnionClosed F) (sub : L ⊆ J)
    {a b : ℝ}
    (ha : ∀ i ∈ J, (#(incidence F i) : ℝ) ≤ a * #F)
    (hb : ∀ i ∈ L, (#(incidence F i) : ℝ) ≤ b * #F)
    (w : Finset α → ℝ) (hw : ∀ X, 0 < w X) :
    φ * (1-a) * entropy F J + φ * (a-b) * entropy F L +
      pairs (traceSet F J) (prob F J) (fun s t => log (w (s ∪ t))) ≤
      log (weight w (traceSet F J)) := by
  let row := fun X : Finset α => X ∩ J
  let lo := fun X : Finset α => X ∩ L
  have omission (i : α) (hi : i ∈ J) (u : ℝ)
      (h : (#(incidence F i) : ℝ) ≤ u * #F) :
      (1-u) * mass F ≤ mass (Labelled.slice row i true F) := by
    have hg : mass (Labelled.slice row i false F) ≤ u * mass F := by
      simpa [mass,Labelled.slice,row,hi,incidence] using h
    linarith [slice_sum row i F]
  have h := partition_two row lo w hw (e := (1-a) * mass F) (d := (1-b) * mass F)
    (mass_nn F) L J ({()} : Finset Unit) (fun _ _ => traceSet F J) (fun _ => F)
    (fun _ _ _ _ X hx Y hy => mem_image.mpr ⟨_,uc X hx Y hy,union_inter_distrib_right _ _ _⟩)
    (fun _ _ => separated J F) (fun _ _ => separated L F) (by simp)
    (fun i hi => by simpa using omission i hi a (ha i hi))
    (fun i hi => by simpa using omission i (sub hi) b (hb i hi))
    (fun i hi _ => by simp [row,lo,hi,sub hi])
  simp only [info,Charge.cost,paid,sum_singleton,mass,duplicates,row,lo] at h
  have hn : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  have hp := lift_pairs hne J (fun s t => log (w (s ∪ t)))
  rw [entropy_eq hne,entropy_eq hne]
  rw [duplicates_cost hne J,duplicates_cost hne L,← hp] at h
  apply le_of_mul_le_mul_left _ (mul_pos hn hn)
  linarith only [h]

end FranklThreshold
#print axioms FranklThreshold.prefix_price
end

/-
# Conditional entropy of nested traces
-/

noncomputable section
namespace FranklThreshold
open Finset Real FranklSeven FranklDimension

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J L : Finset α}

lemma entropy_volume (hne : F.Nonempty) (J : Finset α) :
    entropy F J ≤ log #(traceSet F J) := by
  have hn : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  have hp (t) (ht : t ∈ traceSet F J) : (0 : ℝ) < #(fiber F J t) := by
    exact_mod_cast card_pos.mpr (fiber_nonempty ht)
  have h := mean_lower (traceSet F J) (fun t => #(fiber F J t)) hp hn (all_traces F J)
  rw [entropy_eq hne]
  unfold avg prob logSize
  linarith

lemma rows_entropy (hne : F.Nonempty) (J : Finset α) :
    (#F : ℝ) * entropy F J =
      (#F : ℝ) * log #F - ∑ X ∈ F, logSize F J (X ∩ J) := by
  rw [entropy_eq hne,mul_sub,lift_avg hne J]

lemma inner_fiber (sub : L ⊆ J) (F : Finset (Finset α)) {t X : Finset α}
    (hx : X ∈ fiber F L t) :
    fiber (fiber F L t) J (X ∩ J) = fiber F J (X ∩ J) := by
  have hl : X ∩ L = t := (mem_filter.mp hx).2
  ext Y
  simp only [fiber,mem_filter]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  calc
    _ = (Y ∩ J) ∩ L := by rw [inter_assoc,inter_eq_right.mpr sub]
    _ = _ := by rw [h.2,inter_assoc,inter_eq_right.mpr sub,hl]

theorem entropy_chain (hne : F.Nonempty) (sub : L ⊆ J) :
    (#F : ℝ) * (entropy F J - entropy F L) =
      ∑ t ∈ traceSet F L, (#(fiber F L t) : ℝ) * entropy (fiber F L t) J := by
  have ha : ∀ X ∈ F, X ∩ L ∈ traceSet F L := fun _ hx => mem_image_of_mem _ hx
  have hb : ∀ t ∈ traceSet F L,
      (#(fiber F L t) : ℝ) * entropy (fiber F L t) J =
        (#(fiber F L t) : ℝ) * logSize F L t -
        ∑ X ∈ fiber F L t, logSize F J (X ∩ J) := by
    intro t ht
    rw [rows_entropy (fiber_nonempty ht)]
    congr 1
    exact sum_congr rfl (fun _ hx => by rw [logSize,inner_fiber sub F hx]; rfl)
  rw [sum_congr rfl hb,sum_sub_distrib]
  have hs : (∑ t ∈ traceSet F L, (#(fiber F L t) : ℝ) * logSize F L t) =
      (#F : ℝ) * avg (traceSet F L) (prob F L) (logSize F L) := by
    rw [avg,mul_sum]
    exact sum_congr rfl (fun _ _ => by rw [← mul_assoc,count_prob hne])
  rw [hs,mul_sub,rows_entropy hne J,entropy_eq hne L]
  have hh := sum_fiberwise_of_maps_to ha (fun X => logSize F J (X ∩ J))
  change (∑ t ∈ traceSet F L, ∑ X ∈ fiber F L t, logSize F J (X ∩ J)) = _ at hh
  rw [hh]
  ring

theorem conditional_witness (hne : F.Nonempty) (sub : L ⊆ J) :
    ∃ t ∈ traceSet F L,
      entropy F J - entropy F L ≤ log #(traceSet (fiber F L t) J) := by
  obtain ⟨u,hu,hmax⟩ := exists_max_image (traceSet F L)
    (fun t => entropy (fiber F L t) J) (trace_nonempty hne L)
  refine ⟨u,hu,le_trans ?_ (entropy_volume (fiber_nonempty hu) J)⟩
  have hn : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  apply le_of_mul_le_mul_left _ hn
  rw [entropy_chain hne sub]
  refine le_trans (sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hmax t ht)
    (Nat.cast_nonneg #(fiber F L t))) ?_
  rw [← sum_mul,all_traces]

end FranklThreshold
#print axioms FranklThreshold.entropy_chain
#print axioms FranklThreshold.conditional_witness
end

/-
# Large high-column traces inside a single fiber

All points of frequency at most b are held fixed together.
Only a high-frequency dominating set is allowed to vary in the
resulting trace.
-/

noncomputable section
namespace FranklThreshold
open Finset Real goldenRatio FranklPrice.Labelled FranklDimension FranklSeven UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J H L t : Finset α}

theorem conditional_gain (hne : F.Nonempty) (uc : IsUnionClosed F) (half : Half F J)
    (dom : Dominates F J) (sub : L ⊆ J) {b : ℝ}
    (hb : ∀ i ∈ L, (#(incidence F i) : ℝ) ≤ b * #F) :
    (cutoff - b) * entropy F J ≤ (1/2 - b) * (entropy F J - entropy F L) := by
  have hh (i : α) (hi : i ∈ J) : (#(incidence F i) : ℝ) ≤ (1/2) * #F := by
    have ht : 2 * (#(incidence F i) : ℝ) ≤ #F := by exact_mod_cast half i hi
    linarith
  have h := prefix_price hne uc sub hh hb (amount F J)
    (fun _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hw : weight (amount F J) (traceSet F J) = #F :=
    (sum_congr rfl (fun _ ht => amount_eq ht)).trans (all_traces F J)
  have he : pairs (traceSet F J) (prob F J) (fun s t => log (amount F J (s ∪ t))) =
      pairs (traceSet F J) (prob F J) (fun s t => logSize F J (s ∪ t)) := by
    exact pairs_congr (fun _ hs _ ht => congrArg log (amount_eq (trace_union uc hs ht)))
  rw [he,hw] at h
  have h' := pairs_le (fun x _ => prob_nn F J x) (S := traceSet F J)
    (fun _ hs _ ht => cost_pair uc hs ht)
  rw [pairs_add,pairs_flip _ _ (cost F J)] at h'
  have hc : φ * cutoff * entropy F J = (φ-1) * entropy F J := by rw [cutoff_mul]
  apply le_of_mul_le_mul_left _ goldenRatio_pos
  linarith only [hc,h,h',cost_bound hne dom half,entropy_eq hne J]

def low (F : Finset (Finset α)) (b : ℝ) :=
  (F.biUnion id).filter fun i => rate F (incidence F i) ≤ b

lemma low_freq (hne : F.Nonempty) (b : ℝ) :
    ∀ i ∈ low F b, (#(incidence F i) : ℝ) ≤ b * #F := by
  have hn : (0 : ℝ) < #F := by exact_mod_cast card_pos.mpr hne
  exact fun _ hi => (div_le_iff₀ hn).mp (mem_filter.mp hi).2

theorem conditional_lower (hm : 2 ≤ #F) (uc : IsUnionClosed F)
    (half : ∀ i, 2 * #(incidence F i) ≤ #F)
    {b : ℝ} (hb : b ≤ cutoff) (cov : CoversHigh F H b) :
    (cutoff - b) * (log #F + #H * log 2) ≤
      ((#H : ℝ)+1) * (1/2 - b) * (entropy F (H ∪ low F b) - entropy F (low F b)) := by
  have hne : F.Nonempty := card_pos.mp (by omega)
  have hh : Half F (H ∪ low F b) := fun i _ => half i
  have h := mul_le_mul_of_nonneg_left
    (compress hm uc hh subset_union_left (observe_rest cov)) (sub_nonneg.mpr hb)
  have h' := mul_le_mul_of_nonneg_left
    (conditional_gain hne uc hh (observe_dom cov) subset_union_right (low_freq hne b))
    (show 0 ≤ (#H : ℝ) + 1 by positivity)
  linarith only [h,h']

lemma trace_inner (F : Finset (Finset α)) (L H t : Finset α) :
    #(traceSet (fiber F L t) (H ∪ L)) ≤ #(traceSet (fiber F L t) H) := by
  have he : traceSet (fiber F L t) (H ∪ L) ⊆ (traceSet (fiber F L t) H).image (· ∪ t) := by
    intro V hv
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hv
    exact mem_image.mpr ⟨_,mem_image_of_mem _ hx,by
      rw [inter_union_distrib_left,(mem_filter.mp hx).2]⟩
  exact (card_le_card he).trans card_image_le

/-- Even after fixing every low-frequency point together, one fiber
retains enough distinct patterns on the high cover. -/
theorem high_fiber (hm : 2 ≤ #F) (uc : IsUnionClosed F)
    (half : ∀ i, 2 * #(incidence F i) ≤ #F)
    {b : ℝ} (hb : b ≤ cutoff) (cov : CoversHigh F H b) :
    ∃ t ∈ traceSet F (low F b),
      (cutoff - b) * (log #F + #H * log 2) ≤
        ((#H : ℝ)+1) * (1/2 - b) * log #(traceSet (fiber F (low F b) t) H) := by
  have hne : F.Nonempty := card_pos.mp (by omega)
  obtain ⟨t,ht,h⟩ := conditional_witness hne (subset_union_right : low F b ⊆ H ∪ low F b)
  refine ⟨t,ht,(conditional_lower hm uc half hb cov).trans ?_⟩
  have hn : 0 < #(traceSet (fiber F (low F b) t) (H ∪ low F b)) :=
    card_pos.mpr (trace_nonempty (fiber_nonempty ht) _)
  have hle := log_le_log (by exact_mod_cast hn)
    (Nat.cast_le.mpr (trace_inner F (low F b) H t))
  exact mul_le_mul_of_nonneg_left (h.trans hle)
    (mul_nonneg (by positivity) (sub_nonneg.mpr (hb.trans cutoff_half)))

end FranklThreshold
#print axioms FranklThreshold.conditional_gain
#print axioms FranklThreshold.conditional_lower
#print axioms FranklThreshold.high_fiber
end

/-
# A union-preserving section of a shattered trace
-/

noncomputable section
namespace FranklThreshold
open Finset FranklDimension UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {S H : Finset α}

def capacity (r d : ℕ) := ∑ i ∈ Iic d, r.choose i

lemma shatter_extract (F : Finset (Finset α)) (H : Finset α) {d : ℕ}
    (hg : capacity #H d < #(traceSet F H)) :
    ∃ S ⊆ H, d < #S ∧ F.Shatters S := by
  by_contra! hn
  have sub : (traceSet F H).shatterer ⊆ (Iic d).biUnion (fun j => H.powersetCard j) := by
    intro S hs
    have h := mem_shatterer.mp hs
    obtain ⟨Y,hy,hsy⟩ := h.exists_superset
    obtain ⟨X,_,rfl⟩ := mem_image.mp hy
    have hh : S ⊆ H := hsy.trans inter_subset_right
    have hf : F.Shatters S := by
      intro t ht
      obtain ⟨V,hv,he⟩ := h ht
      obtain ⟨Z,hz,rfl⟩ := mem_image.mp hv
      refine ⟨Z,hz,?_⟩
      rw [← inter_assoc,inter_right_comm,inter_eq_left.mpr hh] at he
      exact he
    have hs' : #S ≤ d := le_of_not_gt (fun hl => hn S hh hl hf)
    exact mem_biUnion.mpr ⟨#S,mem_Iic.mpr hs',mem_powersetCard.mpr ⟨hh,rfl⟩⟩
  have hle : #((Iic d).biUnion (fun j => H.powersetCard j)) ≤
      ∑ j ∈ Iic d, #(H.powersetCard j) := card_biUnion_le
  simp only [card_powersetCard] at hle
  exact hg.not_ge ((card_le_card_shatterer _).trans ((card_le_card sub).trans hle))

lemma fiber_closed (uc : IsUnionClosed F) (L t : Finset α) :
    IsUnionClosed (fiber F L t) := by
  intro X hx Y hy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨uc _ hx _ hy,by rw [union_inter_distrib_right,hx',hy',union_idempotent]⟩

/-- Every subset of S is decoded by intersection with S.
The section preserves binary union, including at its chosen bottom. -/
def Section (F : Finset (Finset α)) (S : Finset α) (g : Finset α → Finset α) : Prop :=
  (∀ T ⊆ S, g T ∈ F ∧ S ∩ g T = T) ∧
  (∀ T U, g (T ∪ U) = g T ∪ g U)

theorem Section.inj {g : Finset α → Finset α} (h : Section F S g) :
    Set.InjOn g ↑(S.powerset) := by
  intro T ht U hu he
  exact ((h.1 T (mem_powerset.mp ht)).2.symm.trans (congrArg (S ∩ ·) he)).trans
    (h.1 U (mem_powerset.mp hu)).2

lemma union_section (uc : IsUnionClosed F) (hs : F.Shatters S) :
    ∃ g : Finset α → Finset α, Section F S g := by
  obtain ⟨B,hb,eb⟩ := hs (empty_subset S)
  have aux (x : α) : ∃ X ∈ F, x ∈ S → S ∩ X = {x} := by
    by_cases hx : x ∈ S
    · obtain ⟨X,hx',he⟩ := hs.exists_inter_eq_singleton hx
      exact ⟨_,hx',fun _ => he⟩
    exact ⟨B,hb,fun h => False.elim (hx h)⟩
  choose X hx he using aux
  refine ⟨fun T => B ∪ T.biUnion X,?_,?_⟩
  · intro T ht
    induction T using Finset.induction_on with
    | empty => simpa using And.intro hb eb
    | @insert y T hy ih =>
      have hyS := ht (mem_insert_self ..)
      have hi := ih ((subset_insert y T).trans ht)
      have hjoin : B ∪ (insert y T).biUnion X = X y ∪ (B ∪ T.biUnion X) := by
        rw [biUnion_insert,union_left_comm]
      dsimp only at hi ⊢
      rw [hjoin]
      exact ⟨uc _ (hx y) _ hi.1,by rw [inter_union_distrib_left,he _ hyS,hi.2,singleton_union]⟩
  intro T U
  ext i
  simp only [mem_union,mem_biUnion]
  constructor
  · rintro (hi|⟨x,hx',hi⟩)
    · exact .inl (.inl hi)
    rcases hx' with ht|hu
    · exact .inl (.inr ⟨x,ht,hi⟩)
    exact .inr (.inr ⟨x,hu,hi⟩)
  rintro ((hi|⟨x,ht,hi⟩)|(hi|⟨x,hu,hi⟩))
  · exact .inl hi
  · exact .inr ⟨x,.inl ht,hi⟩
  · exact .inl hi
  exact .inr ⟨x,.inr hu,hi⟩

end FranklThreshold
#print axioms FranklThreshold.shatter_extract
#print axioms FranklThreshold.union_section
#print axioms FranklThreshold.Section.inj
end

/-
# A Boolean cube above a fixed low-frequency trace

The cube dimension beats d as soon as the lower bound on the trace
count exceeds the Sauer–Shelah capacity of a set family of VC
dimension d. Its coordinate directions come from distinct maximal
columns. The low-frequency points are frozen on the whole cube.
-/

noncomputable section
namespace FranklThreshold
open Finset Real goldenRatio FranklDimension UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {H : Finset α}

theorem cover_cube (hm : 2 ≤ #F) (uc : IsUnionClosed F)
    (half : ∀ i, 2 * #(incidence F i) ≤ #F)
    {b : ℝ} (hb : b ≤ cutoff) (cov : CoversHigh F H b) {d : ℕ}
    (hg : ((#H : ℝ)+1) * (1/2 - b) * log (capacity #H d) <
      (cutoff - b) * (log #F + #H * log 2)) :
    ∃ t ∈ traceSet F (low F b), ∃ S ⊆ H, d < #S ∧
      ∃ g : Finset α → Finset α, Section (fiber F (low F b) t) S g := by
  obtain ⟨t,ht,hg'⟩ := high_fiber hm uc half hb cov
  have ha : capacity #H d < #(traceSet (fiber F (low F b) t) H) := by
    by_contra! hh
    have hn : (0 : ℝ) < #(traceSet (fiber F (low F b) t) H) := by
      exact_mod_cast card_pos.mpr (trace_nonempty (fiber_nonempty ht) H)
    have hlog := log_le_log hn (Nat.cast_le.mpr hh)
    exact hg.not_ge (hg'.trans (mul_le_mul_of_nonneg_left hlog
      (mul_nonneg (by positivity) (sub_nonneg.mpr (hb.trans cutoff_half)))))
  obtain ⟨S,hsub,hs,hsh⟩ := shatter_extract _ _ ha
  exact ⟨t,ht,S,hsub,hs,union_section (fiber_closed uc _ _) hsh⟩

theorem maximal_cube (hm : 2 ≤ #F) (uc : IsUnionClosed F)
    (half : ∀ i, 2 * #(incidence F i) ≤ #F)
    {b : ℝ} (hb : b ≤ cutoff) {d : ℕ}
    (hg : ((#(heavy F b) : ℝ)+1) * (1/2 - b) * log (capacity #(heavy F b) d) <
      (cutoff - b) * (log #F + #(heavy F b) * log 2)) :
    ∃ t ∈ traceSet F (low F b), ∃ S : Finset α,
      (∀ i ∈ S, incidence F i ∈ heavy F b) ∧ d < #S ∧
      ∃ g : Finset α → Finset α, Section (fiber F (low F b) t) S g := by
  obtain ⟨H,cov,hc,hh,_⟩ := high_representatives F b
  rw [← hc] at hg
  obtain ⟨t,ht,S,hs,hd,hg'⟩ := cover_cube hm uc half hb cov hg
  exact ⟨t,ht,S,fun i hi => hh _ (hs hi),hd,hg'⟩

lemma cutoff_lower : 55/144 < cutoff := by
  unfold cutoff
  by_contra! h
  nlinarith [goldenRatio_sq, goldenRatio_pos, mul_nonneg
    (show 0 ≤ φ - 233/144 by linarith) (show 0 ≤ φ + 233/144 by linarith [goldenRatio_pos])]

/-- A rational numerical consequence with an integer power of two. -/
theorem three_eighths (uc : IsUnionClosed F)
    (half : ∀ i, 2 * #(incidence F i) ≤ #F) {k : ℕ} (hk : 0 < k)
    (hm : 2 ^ (18*k^2+17*k) ≤ #F) : k < #(heavy F (3/8)) := by
  have hn : 1 ≤ 18*k^2 + 17*k := by omega
  have hm' : 2 ≤ #F := (show 2 ≤ 2 ^ (18*k^2+17*k) from by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hm
  have hb : 3/8 < cutoff := by linarith [cutoff_lower]
  apply many_high hm' uc half hb.le
  have hlog := log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (18*k^2+17*k))
    (show (2 : ℝ) ^ (18*k^2+17*k) ≤ #F by exact_mod_cast hm)
  rw [log_pow] at hlog
  push_cast at hlog
  have hpos : 0 < (18 * (cutoff - 3/8) - 1/8) * k * ((k : ℝ)+1) * log 2 := by
    have : 0 < 18 * (cutoff - 3/8) - 1/8 := by linarith [cutoff_lower]
    have := log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  linarith only [hpos,mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hb.le)]

end FranklThreshold
#print axioms FranklThreshold.cover_cube
#print axioms FranklThreshold.maximal_cube
#print axioms FranklThreshold.three_eighths
end
