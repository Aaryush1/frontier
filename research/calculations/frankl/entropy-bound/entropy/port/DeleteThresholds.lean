import DeleteFrequency

/-!
# Deletion-based strict frequency thresholds by family size

The size bound counts the empty set once, whether or not it was originally
present. The conclusion concerns frequencies in the original family.
-/
open Finset FranklEntropy
namespace FranklPoint

variable {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (huc : IsUnionClosed F) (hne : HasNonemptySet F)
include huc hne

set_option exponentiation.threshold 2200 in
theorem delete_above_4009 (hm : (insert ∅ F).card ≤ 27*10^628) :
    ∃ x, 0.4009 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 27*10^628) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 4 0 false 2081
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 2200 in
theorem delete_above_4010 (hm : (insert ∅ F).card ≤ 31*10^484) :
    ∃ x, 0.4010 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 31*10^484) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 4 0 false 1603
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 2200 in
theorem delete_above_4015 (hm : (insert ∅ F).card ≤ 10^210) :
    ∃ x, 0.4015 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 10^210) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 2 1 false 689
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 2200 in
theorem delete_above_4020 (hm : (insert ∅ F).card ≤ 4*10^127) :
    ∃ x, 0.4020 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 4*10^127) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 1 1 false 416
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 2200 in
theorem delete_above_4025 (hm : (insert ∅ F).card ≤ 19*10^88) :
    ∃ x, 0.4025 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 19*10^88) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 1 2 1 false 289
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4030 (hm : (insert ∅ F).card ≤ 36*10^66) :
    ∃ x, 0.4030 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 36*10^66) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 2 0 false 217
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4035 (hm : (insert ∅ F).card ≤ 51*10^52) :
    ∃ x, 0.4035 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 51*10^52) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 1 1 false 171
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4040 (hm : (insert ∅ F).card ≤ 17*10^43) :
    ∃ x, 0.4040 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 17*10^43) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 1 0 2 false 140
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_40421 (hm : (insert ∅ F).card ≤ 12*10^40) :
    ∃ x, 0.40421 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 12*10^40) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 0 2 1 false 130
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_40425 (hm : (insert ∅ F).card ≤ 36*10^39) :
    ∃ x, 0.40425 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 36*10^39) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 0 2 1 false 128
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4043 (hm : (insert ∅ F).card ≤ 76*10^38) :
    ∃ x, 0.4043 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 76*10^38) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 0 2 1 false 126
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4045 (hm : (insert ∅ F).card ≤ 22*10^36) :
    ∃ x, 0.4045 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 22*10^36) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 0 2 1 false 117
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_40475 (hm : (insert ∅ F).card ≤ 4*10^34) :
    ∃ x, 0.40475 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 4*10^34) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 0 1 false 108
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4050 (hm : (insert ∅ F).card ≤ 14*10^31) :
    ∃ x, 0.4050 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 14*10^31) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 0 1 false 100
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_40525 (hm : (insert ∅ F).card ≤ 10^30) :
    ∃ x, 0.40525 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 10^30) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 0 1 false 93
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4055 (hm : (insert ∅ F).card ≤ 58*10^26) :
    ∃ x, 0.4055 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 58*10^26) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 0 2 1 false 86
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_40575 (hm : (insert ∅ F).card ≤ 85*10^24) :
    ∃ x, 0.40575 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 85*10^24) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 0 2 1 false 80
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4060 (hm : (insert ∅ F).card ≤ 17*10^23) :
    ∃ x, 0.4060 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 17*10^23) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 0 2 1 false 74
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_40625 (hm : (insert ∅ F).card ≤ 53*10^21) :
    ∃ x, 0.40625 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 53*10^21) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 0 2 1 false 69
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4065 (hm : (insert ∅ F).card ≤ 97*10^19) :
    ∃ x, 0.4065 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 97*10^19) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 4 1 0 false 64
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_40675 (hm : (insert ∅ F).card ≤ 47*10^18) :
    ∃ x, 0.40675 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 47*10^18) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 4 1 0 false 59
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4070 (hm : (insert ∅ F).card ≤ 15*10^17) :
    ∃ x, 0.4070 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 15*10^17) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 1 0 2 false 54
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_40725 (hm : (insert ∅ F).card ≤ 11*10^16) :
    ∃ x, 0.40725 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 11*10^16) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 1 0 2 true 51
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4075 (hm : (insert ∅ F).card ≤ 24*10^14) :
    ∃ x, 0.4075 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 24*10^14) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 1 3 0 true 45
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_40775 (hm : (insert ∅ F).card ≤ 24*10^13) :
    ∃ x, 0.40775 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 24*10^13) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 1 3 0 true 42
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4080 (hm : (insert ∅ F).card ≤ 28*10^12) :
    ∃ x, 0.4080 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 28*10^12) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 1 3 0 true 39
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_40825 (hm : (insert ∅ F).card ≤ 29*10^10) :
    ∃ x, 0.40825 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 29*10^10) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 1 1 true 32
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4085 (hm : (insert ∅ F).card ≤ 43*10^9) :
    ∃ x, 0.4085 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 43*10^9) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 1 1 true 30
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_40875 (hm : (insert ∅ F).card ≤ 71*10^8) :
    ∃ x, 0.40875 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 71*10^8) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 1 1 true 27
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4090 (hm : (insert ∅ F).card ≤ 12*10^8) :
    ∃ x, 0.4090 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 12*10^8) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 1 1 true 25
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_40925 (hm : (insert ∅ F).card ≤ 36*10^6) :
    ∃ x, 0.40925 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 36*10^6) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 6 0 0 true 20
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

theorem delete_above_4095 (hm : (insert ∅ F).card ≤ 77*10^5) :
    ∃ x, 0.4095 < elementFreq F x :=
  deletion_test_frequency F huc hne (M := 77*10^5) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 6 0 0 true 17
    (by norm_num [delete_test, scale, scaleLo, scaleHi, peak, liftProb])

end FranklPoint
#print axioms FranklPoint.delete_above_4009
#print axioms FranklPoint.delete_above_4010
#print axioms FranklPoint.delete_above_4015
#print axioms FranklPoint.delete_above_4020
#print axioms FranklPoint.delete_above_4025
#print axioms FranklPoint.delete_above_4030
#print axioms FranklPoint.delete_above_4035
#print axioms FranklPoint.delete_above_4040
#print axioms FranklPoint.delete_above_40421
#print axioms FranklPoint.delete_above_40425
#print axioms FranklPoint.delete_above_4043
#print axioms FranklPoint.delete_above_4045
#print axioms FranklPoint.delete_above_40475
#print axioms FranklPoint.delete_above_4050
#print axioms FranklPoint.delete_above_40525
#print axioms FranklPoint.delete_above_4055
#print axioms FranklPoint.delete_above_40575
#print axioms FranklPoint.delete_above_4060
#print axioms FranklPoint.delete_above_40625
#print axioms FranklPoint.delete_above_4065
#print axioms FranklPoint.delete_above_40675
#print axioms FranklPoint.delete_above_4070
#print axioms FranklPoint.delete_above_40725
#print axioms FranklPoint.delete_above_4075
#print axioms FranklPoint.delete_above_40775
#print axioms FranklPoint.delete_above_4080
#print axioms FranklPoint.delete_above_40825
#print axioms FranklPoint.delete_above_4085
#print axioms FranklPoint.delete_above_40875
#print axioms FranklPoint.delete_above_4090
#print axioms FranklPoint.delete_above_40925
#print axioms FranklPoint.delete_above_4095
