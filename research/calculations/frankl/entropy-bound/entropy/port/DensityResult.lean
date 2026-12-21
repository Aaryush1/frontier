import TightCover
import TightThresholds
import YZCertificate4005

/-!
# Half-frequency from a bound on the number of distinct columns

In the quantitative corollaries m counts rows after adding the empty
row, and d counts distinct nonzero incidence columns. The output compares
the degree with the size of the original family, before any changes.
-/
open Finset Real FranklTrace UnionClosed

namespace FranklMask

theorem tight4005 : TightBound (4005 / 10000) :=
  tightBound_of_cover YZCertificate4005.cert4005

theorem posteriorGrowthTight {α : Type*} [DecidableEq α] (A B : Finset (Finset α))
    (hu : ∀ s ∈ B, ∀ t ∈ B, s ∪ t ∈ A) (hne : B.Nonempty) (p : ℝ)
    (hp : 0 ≤ p) (hpc : p ≤ 4005 / 10000)
    (hf : ∀ v, ((B.filter fun s => v ∈ s).card : ℝ) ≤ p * B.card) :
    7 * log B.card ≤ (2 + 5 * ((1 - 4005 / 10000) / (1-p))) * log A.card :=
  tight4005.union_growth (by norm_num) A B hu hne p hp hpc hf

end FranklMask

namespace Frankl4005

variable {α : Type*} [DecidableEq α] [Nonempty α] {A : Finset (Finset α)}

theorem counterexample_size (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (bad : ¬ ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x})
    (ε : ℝ) (hε : 0 < ε) (hsize : 18/ε ≤ log (insert ∅ A).card) :
    (1199/199 - ε) * ((columns A).card : ℝ) ≤ ((insert ∅ A).card : ℝ) - 1 :=
  FranklMask.counterexample_asymptotic_4005 FranklMask.tight4005 uc hne bad ε hε hsize

theorem half_by_columns (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (condition :
      let m := (insert ∅ A).card
      let d := (columns A).card
      (10^4 ≤ m ∧ m ≤ 5*d + 1) ∨
      (10^5 ≤ m ∧ 4*m ≤ 21*d + 4) ∨
      (10^7 ≤ m ∧ 2*m ≤ 11*d + 2) ∨
      (10^13 ≤ m ∧ 4*m ≤ 23*d + 4) ∨
      (10^27 ≤ m ∧ 10*m ≤ 59*d + 10) ∨
      (10^45 ≤ m ∧ 20*m ≤ 119*d + 20) ∨
      (10^96 ≤ m ∧ 100*m ≤ 599*d + 100) ∨
      (10^134 ≤ m ∧ m ≤ 6*d + 1) ∨
      (10^167 ≤ m ∧ 200*m ≤ 1201*d + 200)) :
    ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} :=
  FranklMask.half_4005 FranklMask.tight4005 uc hne condition

theorem six_columns (uc : IsUnionClosed A) (hne : A ≠ {∅})
    (hsize : 10^134 ≤ (insert ∅ A).card)
    (hcols : (insert ∅ A).card ≤ 6 * (columns A).card + 1) :
    ∃ i : α, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  apply half_by_columns uc hne
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hsize,hcols⟩)))))))

end Frankl4005
#print axioms FranklMask.tight4005
#print axioms FranklMask.posteriorGrowthTight
#print axioms Frankl4005.counterexample_size
#print axioms Frankl4005.half_by_columns
#print axioms Frankl4005.six_columns
