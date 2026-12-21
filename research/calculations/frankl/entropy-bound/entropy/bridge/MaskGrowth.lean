import MaskTransport
import MaskWeights

/-!
# Amplifying the masked entropy bound

Take N independent copies of B and, with probability 1−a, replace them
all by a single distinguished row containing every bit. On the other branch
the input entropy is N log |B|. The union of two ordinary rows is in Aⁿ.
After application of `MaskBound`, the fixed cost of the flag disappears
because the resulting inequality holds for every N.
-/

noncomputable section

open Finset Real

namespace FranklMask

universe u

variable {α : Type u} [DecidableEq α] {A B : Finset (Finset α)} {c p a : ℝ}

/-- The overhead in a bound on all finite powers can be dropped. -/
theorem amplify {x y d : ℝ}
    (h : ∀ N : ℕ, (N : ℝ) * x ≤ d + (N : ℝ) * y) : x ≤ y := by
  by_contra! hxy
  obtain ⟨N, hN⟩ := exists_nat_gt (d / (x-y))
  have hgt := (div_lt_iff₀ (sub_pos.mpr hxy)).mp hN
  linarith [h N]

private lemma power_growth (hb : MaskBound c)
    (hu : ∀ s ∈ B, ∀ t ∈ B, s ∪ t ∈ A) (hne : B.Nonempty)
    (hf : ∀ v : α, ((B.filter fun s => v ∈ s).card : ℝ) ≤ p * B.card)
    (ha : 0 < a) (ha' : a ≤ 1) (hc : 1-a ≤ c) (hp : 1-a + a*p ≤ c)
    (N : ℕ) :
    (N : ℝ) * (7 * (a * log B.card)) ≤
      7 * log 2 + (N : ℝ) * ((4 * a + 3 * a^2) * log A.card) := by
  let S := B.biUnion id
  let R := masked (N := N) (B := B) S
  let W := weights (I := Samples N B) a
  let L := ordinary N A S
  have hsub (s : Finset α) (hs : s ∈ B) : s ⊆ S :=
    fun _ hx => mem_biUnion.mpr ⟨s, hs, hx⟩
  have ht (x : Option (Samples N B)) : R x ⊆ R none := by
    exact subset_univ _
  have hL : L.Nonempty := by
    obtain ⟨s, hs⟩ := hne
    let z : Samples N A := fun _ => ⟨s ∪ s, hu s hs s hs⟩
    exact ⟨payload S z, mem_image_of_mem _ (mem_univ z)⟩
  have hpair : ∀ x, x ≠ none → ∀ y, y ≠ none → R x ∪ R y ∈ L := by
    intro x hx y hy
    cases x with
    | none => exact (hx rfl).elim
    | some x =>
      cases y with
      | none => exact (hy rfl).elim
      | some y => exact payload_pair S hu x y
  have hsize : log L.card ≤ (N : ℝ) * log A.card := by
    have hpos : (0 : ℝ) < L.card := Nat.cast_pos.mpr (card_pos.mpr hL)
    have hle : (L.card : ℝ) ≤ (A.card : ℝ)^N := by
      exact_mod_cast ordinary_size S N A
    exact (log_le_log hpos hle).trans_eq (log_pow _ _)
  have hbound := hb.indexed R W none L (masked_injective S hsub)
    (weights_nonneg ha.le ha') (weights_sum a (samples_pos N hne))
    (masked_marginal N S hne hf ha.le hc hp) ht hL hpair
  have hflag : 1 - W none = a := by change 1 - (1 - a) = a; ring
  rw [hflag] at hbound
  have hlo := weights_entropy ha ha' (samples_pos N hne)
  rw [samples_card, Nat.cast_pow, log_pow] at hlo
  calc
    _ = 7 * (a * ((N : ℝ) * log B.card)) := by ring
    _ ≤ 7 * (∑ i, -(W i * log (W i))) := mul_le_mul_of_nonneg_left hlo (by norm_num)
    _ ≤ _ := hbound.trans (by
      have hnn : 0 ≤ 4 * a + 3 * a ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hsize hnn])

/-- Quantitative growth in terms of the unmasked probability. -/
theorem MaskBound.union_growth_of_mix (hb : MaskBound c)
    (hu : ∀ s ∈ B, ∀ t ∈ B, s ∪ t ∈ A) (hne : B.Nonempty)
    (hf : ∀ v : α, ((B.filter fun s => v ∈ s).card : ℝ) ≤ p * B.card)
    (ha : 0 < a) (ha' : a ≤ 1) (hc : 1-a ≤ c) (hp : 1-a + a*p ≤ c) :
    7 * log B.card ≤ (4 + 3*a) * log A.card := by
  have h := amplify (power_growth hb hu hne hf ha ha' hc hp)
  apply le_of_mul_le_mul_left _ ha
  linarith

/-- The growth factor is strictly greater than one when p < c. This is a
conditional implication. It does not postulate the masked entropy hypothesis. -/
theorem MaskBound.union_growth (hb : MaskBound c) (hc : c < 1)
    (A B : Finset (Finset α))
    (hu : ∀ s ∈ B, ∀ t ∈ B, s ∪ t ∈ A) (hne : B.Nonempty)
    (p : ℝ) (hp : 0 ≤ p) (hpc : p ≤ c)
    (hf : ∀ v : α, ((B.filter fun s => v ∈ s).card : ℝ) ≤ p * B.card) :
    7 * log B.card ≤ (4 + 3*((1-c)/(1-p))) * log A.card := by
  let a := (1-c)/(1-p)
  have hd : 0 < 1-p := sub_pos.mpr (hpc.trans_lt hc)
  have ha : 0 < a := div_pos (sub_pos.mpr hc) hd
  have ha' : a ≤ 1 := (div_le_one hd).mpr (by linarith)
  have he : 1 - a + a*p = c := by
    have hx : a * (1-p) = 1-c := div_mul_cancel₀ _ hd.ne'
    linarith
  exact hb.union_growth_of_mix hu hne hf ha ha' (by nlinarith) he.le

end FranklMask

#print axioms FranklMask.MaskBound.union_growth
