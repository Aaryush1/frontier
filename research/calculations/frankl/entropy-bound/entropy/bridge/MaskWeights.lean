import MaskRows

/-! # Marginals and entropy of the mixture with a mask. -/

noncomputable section

open Finset Real

namespace FranklMask

universe u

variable {I : Type u} [Fintype I] {a p c : ℝ}

/-- A uniform draw with probability a, and the mask otherwise. -/
def weights (a : ℝ) (x : Option I) : ℝ :=
  x.elim (1-a) (fun _ => a / (Fintype.card I : ℝ))

@[simp] theorem weights_none : weights a (none : Option I) = 1-a := rfl
@[simp] theorem weights_some (x : I) : weights a (some x) = a / Fintype.card I := rfl

theorem weights_nonneg (ha : 0 ≤ a) (ha' : a ≤ 1) (x : Option I) :
    0 ≤ weights a x := by
  cases x with
  | none => exact sub_nonneg.mpr ha'
  | some i => exact div_nonneg ha (Nat.cast_nonneg _)

theorem weights_sum (a : ℝ) (hp : 0 < Fintype.card I) :
    ∑ x : Option I, weights a x = 1 := by
  have hpos : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr hp
  rw [Fintype.sum_option, weights_none]
  simp only [weights_some, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hpos.ne']
  ring

theorem weights_entropy (ha : 0 < a) (ha' : a ≤ 1) (hp : 0 < Fintype.card I) :
    a * log (Fintype.card I) ≤ ∑ x : Option I, -(weights a x * log (weights a x)) := by
  have hpos : (0:ℝ) < Fintype.card I := Nat.cast_pos.mpr hp
  have hl : a * log a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha.le (log_nonpos ha.le ha')
  have hl' : (1-a) * log (1-a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha')
      (log_nonpos (sub_nonneg.mpr ha') (sub_le_self _ ha.le))
  rw [Fintype.sum_option]
  simp only [weights_none, weights_some, sum_const, card_univ, nsmul_eq_mul,
    log_div ha.ne' hpos.ne', mul_neg, ← mul_assoc, mul_div_cancel₀ _ hpos.ne']
  linarith

variable {α : Type u} [DecidableEq α] {N : ℕ} {B : Finset (Finset α)}

omit [DecidableEq α] in
theorem samples_pos (N : ℕ) (hne : B.Nonempty) : 0 < Fintype.card (Samples N B) := by
  rw [samples_card]
  exact pow_pos (card_pos.mpr hne) _

private lemma weighted_bit (hne : B.Nonempty) (i : Fin N) (v : α)
    (hf : ((B.filter fun s => v ∈ s).card : ℝ) ≤ p * B.card) (ha : 0 ≤ a) :
    (∑ x : Samples N B, if v ∈ (x i : Finset α) then weights a (some x) else 0)
      ≤ a * p := by
  let C := (Fintype.card (Samples N B) : ℝ)
  have hC : 0 < C := Nat.cast_pos.mpr (samples_pos N hne)
  have hB : (0 : ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  have he := coordinate_count i v B
  have he' : (∑ x : Samples N B, if v ∈ (x i : Finset α) then (1:ℝ) else 0) ≤ C * p := by
    apply le_of_mul_le_mul_left _ hB
    rw [he]
    exact (mul_le_mul_of_nonneg_left hf hC.le).trans_eq (by dsimp [C]; ring)
  calc
    _ = (a/C) * (∑ x : Samples N B, if v ∈ (x i : Finset α) then (1:ℝ) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      split_ifs <;> simp [C]
    _ ≤ (a/C) * (C*p) := mul_le_mul_of_nonneg_left he' (div_nonneg ha hC.le)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']

theorem masked_marginal (N : ℕ) (S : Finset α) (hne : B.Nonempty)
    (hf : ∀ v : α, ((B.filter fun s => v ∈ s).card : ℝ) ≤ p * B.card)
    (ha : 0 ≤ a) (hc : 1-a ≤ c) (hp : 1-a + a*p ≤ c) (v : Bits N S) :
    (∑ x : Option (Samples N B), if v ∈ masked S x then weights a x else 0) ≤ c := by
  rw [Fintype.sum_option]
  rcases v with _ | ⟨i, z⟩
  · simpa using hc
  simp only [masked_none, mem_univ, ↓reduceIte, weights_none, masked_some, payload_bit]
  exact (add_le_add_right (weighted_bit hne i z (hf z) ha) _).trans hp

end FranklMask
