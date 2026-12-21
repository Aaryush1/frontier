import YZCertificate4005

/-!
# A strict 4005/10000 frequency bound

This uses the labelled posterior method of Yaoran Yang and Yutong Zhang,
with Luke Ivers' 12-band architecture, records and pair witnesses. The
local multiplier certificate is for omission cap 5995/10000.
-/
open Finset FranklEntropy YangZhangReduction YZCertificate4005
namespace Frankl4005

variable {α : Type*} [DecidableEq α]

theorem weighted_frequency (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) (P : Finset α → ℝ) (hP : IsProbDist F P)
    (hmon : IsInclusionMonotone F P) :
    ∃ x : α, (4005 / 10000 : ℝ) < ∑ S ∈ F.filter (fun S => x ∈ S), P S :=
  frankl_inclusion_monotone_of_cert cert4005 F huc hne P hP hmon

theorem frequency (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) :
    ∃ x : α, (4005 / 10000 : ℝ) < elementFreq F x :=
  frankl_union_closed_of_cert cert4005 F huc hne

theorem frequency_nat (F : Finset (Finset α)) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) :
    ∃ x : α, F.card * 4005 < (F.filter (fun S => x ∈ S)).card * 10000 :=
  frankl_union_closed_nat_of_cert cert4005 F huc hne

end Frankl4005

#print axioms Frankl4005.weighted_frequency
#print axioms Frankl4005.frequency
#print axioms Frankl4005.frequency_nat
