import ClipFinite

/-!
# Clipping-based strict frequency thresholds by family size

The size bound counts the empty set once, whether or not it was originally
present. The conclusion concerns frequencies in the original family.
-/
open Finset FranklEntropy
namespace FranklPoint

variable {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (huc : IsUnionClosed F) (hne : HasNonemptySet F)
include huc hne

set_option exponentiation.threshold 1500 in
theorem clip_above_4009 (hm : (insert ∅ F).card ≤ 6*10^438) :
    ∃ i, 0.4009 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 6*10^438) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 7 1448 (by norm_num) (by norm_num [clip_test, peak, liftProb])

set_option exponentiation.threshold 1500 in
theorem clip_above_4010 (hm : (insert ∅ F).card ≤ 38*10^332) :
    ∃ i, 0.4010 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 38*10^332) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 6 1099 (by norm_num) (by norm_num [clip_test, peak, liftProb])

set_option exponentiation.threshold 1500 in
theorem clip_above_4015 (hm : (insert ∅ F).card ≤ 13*10^133) :
    ∃ i, 0.4015 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 13*10^133) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 5 437 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4020 (hm : (insert ∅ F).card ≤ 24*10^75) :
    ∃ i, 0.4020 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 24*10^75) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 5 246 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4025 (hm : (insert ∅ F).card ≤ 32*10^50) :
    ∃ i, 0.4025 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 32*10^50) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 4 163 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4030 (hm : (insert ∅ F).card ≤ 37*10^36) :
    ∃ i, 0.4030 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 37*10^36) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 4 118 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4035 (hm : (insert ∅ F).card ≤ 18*10^27) :
    ∃ i, 0.4035 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 18*10^27) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 4 87 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4040 (hm : (insert ∅ F).card ≤ 32*10^21) :
    ∃ i, 0.4040 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 32*10^21) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 68 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_40421 (hm : (insert ∅ F).card ≤ 61*10^19) :
    ∃ i, 0.40421 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 61*10^19) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 62 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_40425 (hm : (insert ∅ F).card ≤ 3*10^20) :
    ∃ i, 0.40425 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 3*10^20) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 61 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4043 (hm : (insert ∅ F).card ≤ 13*10^19) :
    ∃ i, 0.4043 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 13*10^19) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 60 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4045 (hm : (insert ∅ F).card ≤ 5*10^18) :
    ∃ i, 0.4045 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 5*10^18) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 56 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_40475 (hm : (insert ∅ F).card ≤ 14*10^16) :
    ∃ i, 0.40475 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 14*10^16) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 50 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4050 (hm : (insert ∅ F).card ≤ 6*10^15) :
    ∃ i, 0.4050 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 6*10^15) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 46 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_40525 (hm : (insert ∅ F).card ≤ 35*10^13) :
    ∃ i, 0.40525 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 35*10^13) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 42 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4055 (hm : (insert ∅ F).card ≤ 26*10^12) :
    ∃ i, 0.4055 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 26*10^12) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 38 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_40575 (hm : (insert ∅ F).card ≤ 25*10^11) :
    ∃ i, 0.40575 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 25*10^11) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 35 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4060 (hm : (insert ∅ F).card ≤ 3*10^11) :
    ∃ i, 0.4060 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 3*10^11) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 32 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_40625 (hm : (insert ∅ F).card ≤ 42*10^9) :
    ∃ i, 0.40625 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 42*10^9) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 29 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4065 (hm : (insert ∅ F).card ≤ 69*10^8) :
    ∃ i, 0.4065 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 69*10^8) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 27 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_40675 (hm : (insert ∅ F).card ≤ 13*10^8) :
    ∃ i, 0.40675 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 13*10^8) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 24 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4070 (hm : (insert ∅ F).card ≤ 43*10^7) :
    ∃ i, 0.4070 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 43*10^7) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 23 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4075 (hm : (insert ∅ F).card ≤ 7*10^7) :
    ∃ i, 0.4075 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 7*10^7) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 20 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4080 (hm : (insert ∅ F).card ≤ 14*10^6) :
    ∃ i, 0.4080 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 14*10^6) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 18 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4085 (hm : (insert ∅ F).card ≤ 34*10^5) :
    ∃ i, 0.4085 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 34*10^5) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 16 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4090 (hm : (insert ∅ F).card ≤ 970000) :
    ∃ i, 0.4090 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 970000) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 14 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4095 (hm : (insert ∅ F).card ≤ 320000) :
    ∃ i, 0.4095 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 320000) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 13 (by norm_num) (by norm_num [clip_test, peak, liftProb])

theorem clip_above_4100 (hm : (insert ∅ F).card ≤ 114000) :
    ∃ i, 0.4100 < elementFreq F i :=
  clip_finite_frequency F huc hne (M := 114000) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 2 11 (by norm_num) (by norm_num [clip_test, peak, liftProb])

end FranklPoint
#print axioms FranklPoint.clip_above_4009
#print axioms FranklPoint.clip_above_4010
#print axioms FranklPoint.clip_above_4015
#print axioms FranklPoint.clip_above_4020
#print axioms FranklPoint.clip_above_4025
#print axioms FranklPoint.clip_above_4030
#print axioms FranklPoint.clip_above_4035
#print axioms FranklPoint.clip_above_4040
#print axioms FranklPoint.clip_above_40421
#print axioms FranklPoint.clip_above_40425
#print axioms FranklPoint.clip_above_4043
#print axioms FranklPoint.clip_above_4045
#print axioms FranklPoint.clip_above_40475
#print axioms FranklPoint.clip_above_4050
#print axioms FranklPoint.clip_above_40525
#print axioms FranklPoint.clip_above_4055
#print axioms FranklPoint.clip_above_40575
#print axioms FranklPoint.clip_above_4060
#print axioms FranklPoint.clip_above_40625
#print axioms FranklPoint.clip_above_4065
#print axioms FranklPoint.clip_above_40675
#print axioms FranklPoint.clip_above_4070
#print axioms FranklPoint.clip_above_4075
#print axioms FranklPoint.clip_above_4080
#print axioms FranklPoint.clip_above_4085
#print axioms FranklPoint.clip_above_4090
#print axioms FranklPoint.clip_above_4095
#print axioms FranklPoint.clip_above_4100
