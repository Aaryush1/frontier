import MaskArithmetic
import Peeling

/-!
# Consequences for counterexamples to Frankl's conjecture

The independent structural ingredients are the deletion and separation
lemmas of the Frankl structure track, in Base.lean and Peeling.lean.
The posterior entropy hypothesis remains explicit throughout.
-/

open Finset Real FranklTrace UnionClosed

namespace FranklMask

variable {α : Type*} [DecidableEq α] [Nonempty α] {A : Finset (Finset α)}

omit [Nonempty α] in
private lemma columns_after_empty (A : Finset (Finset α)) :
    columns (insert ∅ A) = columns A := by
  have hs : support (insert ∅ A) = support A := by simp [support]
  unfold columns
  rw [hs]
  exact image_congr (fun i _ => by simp [filter_insert])

lemma deleted_rows (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (bad : ¬ ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}) :
    ∃ F B : Finset (Finset α), Deleted F B (columns A).card ∧
      F.card = (insert ∅ A).card := by
  obtain ⟨F, hF, he, hr, hs, hm, hu, hd⟩ := FranklTrace.reduce uc hne bad
  rw [columns_after_empty] at hd
  refine ⟨F, remainder F, ?_, hm⟩
  rw [← hd]
  exact ⟨remainder_card hF he hs, peel_bound hs hF he hr hu, card_pos.mpr hu,
    remainder_nonempty hs hF he hr hu,
    fun _ hx _ hy => hF _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1⟩

theorem counterexample_finite (hc : MaskBound (2001/5000))
    (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (bad : ¬ ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x}) :
    let m := (insert ∅ A).card
    let d := (columns A).card
    let b := m - (d+1)
    6 * (2500 * (d:ℝ) - 499 * b) * log m ≤
      17500 * (2 * (d:ℝ) + (d:ℝ)^2 / b + 2) := by
  obtain ⟨F, B, h, hm⟩ := deleted_rows uc hne bad
  have hd := h.card
  have hb : B.card = (insert ∅ A).card - ((columns A).card+1) := by omega
  have hfin := h.finite_bound hc
  rw [hm, hb] at hfin
  exact hfin

/-- The lower coefficient approaches 2999 / 499 as the row count increases. -/
theorem counterexample_asymptotic (hc : MaskBound (2001/5000))
    (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (bad : ¬ ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x})
    (ε : ℝ) (hε : 0 < ε) (hsize : 30/ε ≤ log (insert ∅ A).card) :
    (2999/499 - ε) * ((columns A).card : ℝ) ≤ ((insert ∅ A).card : ℝ) - 1 := by
  obtain ⟨F, B, h, hm⟩ := deleted_rows uc hne bad
  rw [← hm] at hsize ⊢
  exact h.asymptotic hc ε hε hsize

/-- An explicit size condition under which the half-frequency statement follows
for families with at least one distinct nonzero column per six ordinary rows. -/
theorem many_columns (hc : MaskBound (2001/5000))
    (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (hsize : 1300 ≤ Real.log (insert ∅ A).card)
    (hcols : (insert ∅ A).card ≤ 6 * (columns A).card + 1) :
    ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra bad
  obtain ⟨F, B, h, hm⟩ := deleted_rows uc hne bad
  rw [← hm] at hsize hcols
  exact hcols.not_gt (h.six hc hsize)

end FranklMask

#print axioms FranklMask.counterexample_finite
#print axioms FranklMask.counterexample_asymptotic
#print axioms FranklMask.many_columns
