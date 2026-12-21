import MaskCanonical

/-!
# A general asymptotic formula from any masked entropy inequality

Write s = 1 − 2c > 0. If the masked entropy inequality holds at c, the
necessary ratio of rows to distinct nonzero columns in a large counterexample
is at least (1+s)/s up to any prescribed positive error. We give an explicit
threshold and specialize the implication to c = 4003 / 10000.
-/

open Finset Real FranklTrace UnionClosed

namespace FranklMask

variable {c c' s : ℝ}

/-- A larger permitted marginal cap implies the estimate for every smaller cap. -/
theorem MaskBound.mono (h : MaskBound c) (hle : c' ≤ c) : MaskBound c' := by
  intro n F A P M hpos hsum hf hm hsub ha hu
  exact h n F A P M hpos hsum (fun i => (hf i).trans hle) hm hsub ha hu

theorem MaskBound.weaken_4003 (h : MaskBound (4003/10000)) :
    MaskBound (2001/5000) := h.mono (by norm_num)

private lemma residual_loss {m b d : ℝ} (hb : 0 < b) (hd : 0 < d) (hm : m = b+d+1) :
    2 * (b+d) * (log m - log b) ≤ 2*d + d^2 / b + 2 := by
  let r := b+d
  have hr : 0 < r := add_pos hb hd
  have hm' : 0 < m := by linarith
  have hx := self_le_sinh_iff.mpr (log_nonneg
    ((one_le_div hb).mpr (show b ≤ r from le_add_of_nonneg_right hd.le)))
  rw [sinh_eq, exp_neg, exp_log (div_pos hr hb), log_div hr.ne' hb.ne'] at hx
  have he : 2 * r * ((r/b - (r/b)⁻¹)/2) = 2*d + d^2 / b := by
    field_simp
    unfold r
    ring
  have h₁ := (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*r)).trans_eq he
  have hy := log_le_sub_one_of_pos (div_pos hm' hr)
  rw [log_div hm'.ne' hr.ne'] at hy
  have h₂ := mul_le_mul_of_nonneg_left hy hr.le
  rw [mul_sub r (m/r), mul_div_cancel₀ _ hr.ne'] at h₂
  unfold r at h₁ h₂
  linarith

variable {α : Type*} [DecidableEq α] [Nonempty α] {A B : Finset (Finset α)} {d : ℕ}

namespace Deleted

/-- The exact logarithmic constraint before bounding the finite-size loss. -/
theorem general_log (h : Deleted A B d) (hc : MaskBound c) (hs : s = 1-2*c)
    (hsp : 0 < s) :
    3 * ((d:ℝ) - s*B.card) * log A.card ≤
      7 * ((B.card:ℝ) + d) * (log A.card - log B.card) := by
  let b := (B.card:ℝ)
  let t := (d:ℝ)
  have hb : 0 < b := h.bpos
  have ht : 0 < t := h.dpos
  have htb : t ≤ b := by unfold t b; exact_mod_cast h.lower
  change 3 * (t-s*b) * log A.card ≤ 7 * (b+t) * (log A.card - log b)
  by_cases hD : 0 < t - s*b
  · let p := (b-t)/(2*b)
    let a := (1+s)*b/(b+t)
    have ha : 0 < a := by unfold a; positivity
    have ha' : a ≤ 1 := (div_le_one (by positivity : 0 < b+t)).mpr (by linarith)
    have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr htb) (by positivity)
    have hmix : 1 - a + a*p = c := by
      unfold a p
      rw [show c = (1-s)/2 by linarith]
      field_simp
      ring
    have hf (v : α) : ((B.filter fun u => v ∈ u).card : ℝ) ≤ p * B.card := by
      have hcount : 2 * (B.filter fun u => v ∈ u).card + d ≤ B.card := by
        have := h.freq v
        have := h.card
        omega
      have hcount' : 2 * ((B.filter fun u => v ∈ u).card : ℝ) + t ≤ b := by
        unfold t b
        exact_mod_cast hcount
      have he : p * b = (b-t)/2 := by unfold p; field_simp
      change _ ≤ p * b
      rw [he]
      linarith
    have hg := hc.union_growth_of_mix h.unions h.nonempty hf ha ha'
      (by nlinarith [mul_nonneg ha.le hp]) hmix.le
    change 7 * log b ≤ _ at hg
    have he : (b+t)*a = (1+s)*b := mul_div_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left hg (add_pos hb ht).le,
      congrArg (fun x : ℝ => x * log A.card) he]
  · have hm : (A.card:ℝ) = b+t+1 := h.size
    have hl : log b ≤ log A.card := log_le_log hb (by linarith)
    have hr : 0 ≤ log A.card - log b := sub_nonneg.mpr hl
    have hm' : 0 ≤ log A.card := log_nonneg (by linarith)
    exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_gt hD)) hm').trans
      (mul_nonneg (by positivity) hr)

/-- An explicit finite estimate with no logarithm of the residual size. -/
theorem general_finite (h : Deleted A B d) (hc : MaskBound c) (hs : s = 1-2*c)
    (hsp : 0 < s) :
    6 * ((d:ℝ) - s*B.card) * log A.card ≤
      7 * (2 * (d:ℝ) + (d:ℝ)^2 / B.card + 2) := by
  linarith [h.general_log hc hs hsp, residual_loss h.bpos h.dpos h.size]

theorem general_asymptotic (h : Deleted A B d) (hc : MaskBound c) (hs : s = 1-2*c)
    (hsp : 0 < s) (ε : ℝ) (hε : 0 < ε)
    (hsize : 35/(6*s*ε) ≤ log A.card) :
    ((1+s)/s - ε) * (d:ℝ) ≤ (A.card:ℝ) - 1 := by
  have hl : 0 < log A.card := lt_of_lt_of_le (by positivity) hsize
  have hp := (div_le_iff₀ (by positivity : 0 < 6*s*ε)).mp hsize
  have hsq : (d:ℝ)^2 / B.card ≤ (d:ℝ) := by
    apply (div_le_iff₀ h.bpos).mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.lower) h.dpos.le
  have hd : (1:ℝ) ≤ d := by exact_mod_cast h.positive
  rw [h.size]
  apply le_of_mul_le_mul_left _ hsp
  rw [← mul_assoc s, mul_sub s, mul_div_cancel₀ _ hsp.ne']
  apply le_of_mul_le_mul_right _ hl
  linarith [h.general_finite hc hs hsp, mul_le_mul_of_nonneg_right hp h.dpos.le]

end Deleted

/-- General asymptotic implication for arbitrary finite union-closed families. -/
theorem asymptotic_from_mask (hc : MaskBound c) (hs : s = 1-2*c) (hsp : 0 < s)
    (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (bad : ¬ ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x})
    (ε : ℝ) (hε : 0 < ε) (hsize : 35/(6*s*ε) ≤ log (insert ∅ A).card) :
    ((1+s)/s - ε) * ((columns A).card : ℝ) ≤ ((insert ∅ A).card : ℝ) - 1 := by
  obtain ⟨F, B, h, hm⟩ := deleted_rows uc hne bad
  rw [← hm] at hsize ⊢
  exact h.general_asymptotic hc hs hsp ε hε hsize

/-- The coefficient for the 0.4003 mask bound. -/
theorem counterexample_asymptotic_4003 (hc : MaskBound (4003/10000))
    (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (bad : ¬ ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x})
    (ε : ℝ) (hε : 0 < ε) (hsize : 30/ε ≤ log (insert ∅ A).card) :
    (5997/997 - ε) * ((columns A).card : ℝ) ≤ ((insert ∅ A).card : ℝ) - 1 := by
  rw [show (5997/997:ℝ) = (1+997/5000)/(997/5000) by norm_num]
  apply asymptotic_from_mask hc (by norm_num) (by norm_num) uc hne bad ε hε
  refine le_trans ?_ hsize
  field_simp
  norm_num

end FranklMask

#print axioms FranklMask.asymptotic_from_mask
#print axioms FranklMask.counterexample_asymptotic_4003
