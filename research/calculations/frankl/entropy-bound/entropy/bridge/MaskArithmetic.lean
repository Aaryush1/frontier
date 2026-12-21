import MaskGrowth

/-!
# Quantitative consequences for a deletion of d + 1 rows

If the residual frequencies obey twice the count plus 2d strictly below the
original size, the mask argument gives an asymptotic lower coefficient of
2999 / 499 for the size relative to d. All statements that invoke the
posterior estimate explicitly take `MaskBound (2001/5000)` as a premise.
-/

noncomputable section

open Finset Real

namespace FranklMask

universe u

variable {α : Type u} [DecidableEq α] {A B : Finset (Finset α)} {d : ℕ}

private lemma log_loss {b d m : ℝ} (hb : 0 < b) (hd : 0 < d) (hm : m = b+d+1) :
    2 * (b+d) * (log m - log b) ≤ 2*d + d^2 / b + 2 := by
  have hs : 0 < b+d := by positivity
  have hm' : 0 < m := by linarith
  have hr : (1 : ℝ) ≤ (b+d)/b := (one_le_div hb).mpr (by linarith)
  have hl := self_le_sinh_iff.mpr (log_nonneg hr)
  rw [sinh_eq, exp_neg, exp_log (by positivity), log_div hs.ne' hb.ne'] at hl
  have h₂ : 2 * (b+d) * (log (b+d) - log b) ≤ 2*d + d^2 / b := by
    calc
      _ ≤ 2 * (b+d) * (((b+d)/b - ((b+d)/b)⁻¹)/2) :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      _ = _ := by field_simp; ring
  have hl' := log_le_sub_one_of_pos (div_pos hm' hs)
  rw [log_div hm'.ne' hs.ne'] at hl'
  have h₁ := mul_le_mul_of_nonneg_left hl' hs.le
  rw [mul_sub (b+d) (m/(b+d)), mul_div_cancel₀ _ hs.ne'] at h₁
  linarith

/-- The numerical estimate in terms of the remainder size b. -/
private lemma deficit {b d m : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hm : m = b+d+1)
    (hg : 2500*d - 499*b > 0 →
      7 * log b ≤ (4 + 3 * (2999*b / (2500*(b+d)))) * log m) :
    6 * (2500*d - 499*b) * log m ≤ 17500 * (2*d + d^2/b + 2) := by
  by_cases h : 2500*d - 499*b > 0
  · have hn : 0 < 2500*(b+d) := by positivity
    have he : 2500*(b+d) * (2999*b / (2500*(b+d))) = 2999*b :=
      mul_div_cancel₀ _ hn.ne'
    have h₁ := mul_le_mul_of_nonneg_left (hg h) hn.le
    have h₂ := congrArg (fun y : ℝ => y * log m) he
    linarith [log_loss hb hd hm]
  · have hl : 0 ≤ log m := log_nonneg (by linarith)
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt h)) hl).trans (by positivity)

/-- Assumptions met after deleting the canonical rows of a separating
counterexample containing the empty row. -/
structure Deleted (A B : Finset (Finset α)) (d : ℕ) : Prop where
  card : B.card + (d+1) = A.card
  freq : ∀ v : α, 2 * ((B.filter fun s => v ∈ s).card + d) < A.card
  positive : 0 < d
  nonempty : B.Nonempty
  unions : ∀ s ∈ B, ∀ t ∈ B, s ∪ t ∈ A

variable [Nonempty α]

namespace Deleted

lemma lower (h : Deleted A B d) : d ≤ B.card := by
  obtain ⟨x⟩ := ‹Nonempty α›
  have := h.freq x
  have := h.card
  omega

omit [Nonempty α] in
lemma size (h : Deleted A B d) : (A.card : ℝ) = B.card + (d : ℝ) + 1 := by
  exact_mod_cast (show A.card = B.card + d + 1 by have := h.card; omega)

omit [Nonempty α] in
lemma dpos (h : Deleted A B d) : (0:ℝ) < d := Nat.cast_pos.mpr h.positive

omit [Nonempty α] in
lemma bpos (h : Deleted A B d) : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr h.nonempty)

omit [Nonempty α] in
lemma mpos (h : Deleted A B d) : (0:ℝ) < A.card := by
  linarith [h.size, h.dpos, h.bpos]

/-- A finite inequality, retaining the dependence of the error on |B|. -/
theorem finite_bound (h : Deleted A B d) (hc : MaskBound (2001/5000)) :
    6 * (2500 * (d:ℝ) - 499 * B.card) * log A.card ≤
      17500 * (2 * (d:ℝ) + (d:ℝ)^2 / B.card + 2) := by
  apply deficit h.bpos h.dpos h.size
  intro hgap
  let b := (B.card : ℝ)
  let t := (d : ℝ)
  have hb : 0 < b := h.bpos
  have ht : 0 < t := h.dpos
  have htb : t ≤ b := by unfold t b; exact_mod_cast h.lower
  let p := (b-t)/(2*b)
  let a := 2999*b/(2500*(b+t))
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    rw [show a = _ from rfl, div_le_one (by positivity : 0 < 2500*(b+t))]
    change 0 < 2500*t - 499*b at hgap
    linarith
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr htb) (by positivity)
  have hmix : 1 - a + a*p = 2001/5000 := by
    unfold a p
    field_simp
    ring
  have hf (v : α) : ((B.filter fun s => v ∈ s).card : ℝ) ≤ p * B.card := by
    have hcount : 2 * (B.filter fun s => v ∈ s).card + d ≤ B.card := by
      have := h.freq v
      have := h.card
      omega
    have hcount' : 2 * ((B.filter fun s => v ∈ s).card : ℝ) + t ≤ b := by
      unfold t b
      exact_mod_cast hcount
    have he : p * b = (b-t)/2 := by unfold p; field_simp
    change _ ≤ p * b
    rw [he]
    linarith
  exact hc.union_growth_of_mix h.unions h.nonempty hf ha ha'
    (by nlinarith [mul_nonneg ha.le hp]) hmix.le

/-- For any positive ε, sufficiently large members satisfy
|A| − 1 ≥ (2999/499 − ε)d. The displayed threshold is explicit. -/
theorem asymptotic (h : Deleted A B d) (hc : MaskBound (2001/5000))
    (ε : ℝ) (hε : 0 < ε) (hsize : 30/ε ≤ log A.card) :
    (2999/499 - ε) * (d : ℝ) ≤ (A.card : ℝ) - 1 := by
  have hlog : 0 < log A.card := (by positivity : 0 < 30/ε).trans_le hsize
  have hprod := (div_le_iff₀ hε).mp hsize
  have hsq : (d:ℝ)^2 / B.card ≤ (d:ℝ) := by
    apply (div_le_iff₀ h.bpos).mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.lower) h.dpos.le
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h.positive
  rw [h.size]
  apply le_of_mul_le_mul_right _ hlog
  linarith [h.finite_bound hc, mul_le_mul_of_nonneg_right hprod h.dpos.le]

/-- A simple explicit threshold for excluding |A| ≤ 6 d + 1. -/
theorem six (h : Deleted A B d) (hc : MaskBound (2001/5000))
    (hsize : 1300 ≤ log A.card) : 6*d + 1 < A.card := by
  by_contra! hsmall
  have hb : (B.card : ℝ) ≤ 5 * d := by
    exact_mod_cast (show B.card ≤ 5*d by have := h.card; omega)
  have hlow : (d:ℝ) ≤ B.card := by exact_mod_cast h.lower
  have hs : 2 * (d:ℝ) + (d:ℝ)^2 / B.card ≤
      11/25 * (2500*(d:ℝ) - 499*B.card) := by
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ h.bpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb)
      (show (0:ℝ) ≤ 5489*B.card-5*d by linarith [h.dpos])]
  have hg : (0:ℝ) < 2500*d - 499*B.card := by linarith [h.dpos]
  have hl := mul_le_mul_of_nonneg_left hsize hg.le
  linarith [h.finite_bound hc, log_le_sub_one_of_pos h.mpos, h.size]

end Deleted
end FranklMask

#print axioms FranklMask.Deleted.finite_bound
#print axioms FranklMask.Deleted.asymptotic
#print axioms FranklMask.Deleted.six
