import MarginTests

/-!
# Margin-based strict frequency thresholds by family size

The size bound counts the empty set once, whether or not it was originally
present. The conclusion concerns frequencies in the original family.
-/
open Finset FranklEntropy
namespace FranklPoint

variable {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (huc : IsUnionClosed F) (hne : HasNonemptySet F)
include huc hne

set_option exponentiation.threshold 16014 in
theorem margin_above_4006 (hm : (insert ∅ F).card ≤ 14*10^4818) :
    ∃ x, 0.4006 < elementFreq F x :=
  margin_frequency F huc hne (M := 14*10^4818) (by norm_num)
    (by exact_mod_cast hm) 14 0 0 15997 16009
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 7358 in
theorem margin_above_4007 (hm : (insert ∅ F).card ≤ 29*10^2212) :
    ∃ x, 0.4007 < elementFreq F x :=
  margin_frequency F huc hne (M := 29*10^2212) (by norm_num)
    (by exact_mod_cast hm) 2 1 4 7342 7353
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 4657 in
theorem margin_above_4008 (hm : (insert ∅ F).card ≤ 27*10^1399) :
    ∃ x, 0.4008 < elementFreq F x :=
  margin_frequency F huc hne (M := 27*10^1399) (by norm_num)
    (by exact_mod_cast hm) 6 1 2 4642 4652
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 3356 in
theorem margin_above_4009 (hm : (insert ∅ F).card ≤ 43*10^1007) :
    ∃ x, 0.4009 < elementFreq F x :=
  margin_frequency F huc hne (M := 43*10^1007) (by norm_num)
    (by exact_mod_cast hm) 7 3 0 3341 3351
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 2602 in
theorem margin_above_4010 (hm : (insert ∅ F).card ≤ 46*10^780) :
    ∃ x, 0.4010 < elementFreq F x :=
  margin_frequency F huc hne (M := 46*10^780) (by norm_num)
    (by exact_mod_cast hm) 2 3 2 2587 2597
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 1166 in
theorem margin_above_4015 (hm : (insert ∅ F).card ≤ 39*10^348) :
    ∃ x, 0.4015 < elementFreq F x :=
  margin_frequency F huc hne (M := 39*10^348) (by norm_num)
    (by exact_mod_cast hm) 0 5 1 1153 1161
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 723 in
theorem margin_above_4020 (hm : (insert ∅ F).card ≤ 15*10^215) :
    ∃ x, 0.4020 < elementFreq F x :=
  margin_frequency F huc hne (M := 15*10^215) (by norm_num)
    (by exact_mod_cast hm) 1 1 3 710 718
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 514 in
theorem margin_above_4025 (hm : (insert ∅ F).card ≤ 19*10^152) :
    ∃ x, 0.4025 < elementFreq F x :=
  margin_frequency F huc hne (M := 19*10^152) (by norm_num)
    (by exact_mod_cast hm) 2 3 1 502 509
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 392 in
theorem margin_above_4030 (hm : (insert ∅ F).card ≤ 31*10^115) :
    ∃ x, 0.4030 < elementFreq F x :=
  margin_frequency F huc hne (M := 31*10^115) (by norm_num)
    (by exact_mod_cast hm) 0 4 1 380 387
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

set_option exponentiation.threshold 314 in
theorem margin_above_4035 (hm : (insert ∅ F).card ≤ 10*10^92) :
    ∃ x, 0.4035 < elementFreq F x :=
  margin_frequency F huc hne (M := 10*10^92) (by norm_num)
    (by exact_mod_cast hm) 2 4 0 302 309
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4040 (hm : (insert ∅ F).card ≤ 63*10^75) :
    ∃ x, 0.4040 < elementFreq F x :=
  margin_frequency F huc hne (M := 63*10^75) (by norm_num)
    (by exact_mod_cast hm) 1 3 1 248 255
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_40421 (hm : (insert ∅ F).card ≤ 35*10^70) :
    ∃ x, 0.40421 < elementFreq F x :=
  margin_frequency F huc hne (M := 35*10^70) (by norm_num)
    (by exact_mod_cast hm) 8 0 0 231 238
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_40425 (hm : (insert ∅ F).card ≤ 31*10^69) :
    ∃ x, 0.40425 < elementFreq F x :=
  margin_frequency F huc hne (M := 31*10^69) (by norm_num)
    (by exact_mod_cast hm) 1 0 3 227 234
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4045 (hm : (insert ∅ F).card ≤ 53*10^63) :
    ∃ x, 0.4045 < elementFreq F x :=
  margin_frequency F huc hne (M := 53*10^63) (by norm_num)
    (by exact_mod_cast hm) 0 2 2 208 215
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4050 (hm : (insert ∅ F).card ≤ 84*10^54) :
    ∃ x, 0.4050 < elementFreq F x :=
  margin_frequency F huc hne (M := 84*10^54) (by norm_num)
    (by exact_mod_cast hm) 3 0 2 179 186
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4055 (hm : (insert ∅ F).card ≤ 18*10^47) :
    ∃ x, 0.4055 < elementFreq F x :=
  margin_frequency F huc hne (M := 18*10^47) (by norm_num)
    (by exact_mod_cast hm) 1 4 0 154 160
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4060 (hm : (insert ∅ F).card ≤ 77*10^41) :
    ∃ x, 0.4060 < elementFreq F x :=
  margin_frequency F huc hne (M := 77*10^41) (by norm_num)
    (by exact_mod_cast hm) 1 1 2 136 142
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4065 (hm : (insert ∅ F).card ≤ 19*10^37) :
    ∃ x, 0.4065 < elementFreq F x :=
  margin_frequency F huc hne (M := 19*10^37) (by norm_num)
    (by exact_mod_cast hm) 0 3 1 121 127
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4070 (hm : (insert ∅ F).card ≤ 46*10^33) :
    ∃ x, 0.4070 < elementFreq F x :=
  margin_frequency F huc hne (M := 46*10^33) (by norm_num)
    (by exact_mod_cast hm) 7 0 0 109 115
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4075 (hm : (insert ∅ F).card ≤ 11*10^30) :
    ∃ x, 0.4075 < elementFreq F x :=
  margin_frequency F huc hne (M := 11*10^30) (by norm_num)
    (by exact_mod_cast hm) 2 3 0 97 103
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4080 (hm : (insert ∅ F).card ≤ 44*10^27) :
    ∃ x, 0.4080 < elementFreq F x :=
  margin_frequency F huc hne (M := 44*10^27) (by norm_num)
    (by exact_mod_cast hm) 2 3 0 89 95
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4085 (hm : (insert ∅ F).card ≤ 12*10^25) :
    ∃ x, 0.4085 < elementFreq F x :=
  margin_frequency F huc hne (M := 12*10^25) (by norm_num)
    (by exact_mod_cast hm) 5 1 0 81 87
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4090 (hm : (insert ∅ F).card ≤ 11*10^23) :
    ∃ x, 0.4090 < elementFreq F x :=
  margin_frequency F huc hne (M := 11*10^23) (by norm_num)
    (by exact_mod_cast hm) 1 2 1 74 80
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4095 (hm : (insert ∅ F).card ≤ 13*10^21) :
    ∃ x, 0.4095 < elementFreq F x :=
  margin_frequency F huc hne (M := 13*10^21) (by norm_num)
    (by exact_mod_cast hm) 0 4 0 68 73
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4100 (hm : (insert ∅ F).card ≤ 44*10^19) :
    ∃ x, 0.4100 < elementFreq F x :=
  margin_frequency F huc hne (M := 44*10^19) (by norm_num)
    (by exact_mod_cast hm) 4 0 1 63 69
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4105 (hm : (insert ∅ F).card ≤ 16*10^18) :
    ∃ x, 0.4105 < elementFreq F x :=
  margin_frequency F huc hne (M := 16*10^18) (by norm_num)
    (by exact_mod_cast hm) 0 1 2 58 64
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4110 (hm : (insert ∅ F).card ≤ 54*10^16) :
    ∃ x, 0.4110 < elementFreq F x :=
  margin_frequency F huc hne (M := 54*10^16) (by norm_num)
    (by exact_mod_cast hm) 6 0 0 54 59
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4115 (hm : (insert ∅ F).card ≤ 48*10^15) :
    ∃ x, 0.4115 < elementFreq F x :=
  margin_frequency F huc hne (M := 48*10^15) (by norm_num)
    (by exact_mod_cast hm) 6 0 0 50 55
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4120 (hm : (insert ∅ F).card ≤ 44*10^14) :
    ∃ x, 0.4120 < elementFreq F x :=
  margin_frequency F huc hne (M := 44*10^14) (by norm_num)
    (by exact_mod_cast hm) 2 1 1 47 52
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4125 (hm : (insert ∅ F).card ≤ 40*10^13) :
    ∃ x, 0.4125 < elementFreq F x :=
  margin_frequency F huc hne (M := 40*10^13) (by norm_num)
    (by exact_mod_cast hm) 1 3 0 43 49
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4130 (hm : (insert ∅ F).card ≤ 70*10^12) :
    ∃ x, 0.4130 < elementFreq F x :=
  margin_frequency F huc hne (M := 70*10^12) (by norm_num)
    (by exact_mod_cast hm) 1 3 0 41 46
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

end FranklPoint
#print axioms FranklPoint.margin_above_4006
#print axioms FranklPoint.margin_above_4007
#print axioms FranklPoint.margin_above_4008
#print axioms FranklPoint.margin_above_4009
#print axioms FranklPoint.margin_above_4010
#print axioms FranklPoint.margin_above_4015
#print axioms FranklPoint.margin_above_4020
#print axioms FranklPoint.margin_above_4025
#print axioms FranklPoint.margin_above_4030
#print axioms FranklPoint.margin_above_4035
#print axioms FranklPoint.margin_above_4040
#print axioms FranklPoint.margin_above_40421
#print axioms FranklPoint.margin_above_40425
#print axioms FranklPoint.margin_above_4045
#print axioms FranklPoint.margin_above_4050
#print axioms FranklPoint.margin_above_4055
#print axioms FranklPoint.margin_above_4060
#print axioms FranklPoint.margin_above_4065
#print axioms FranklPoint.margin_above_4070
#print axioms FranklPoint.margin_above_4075
#print axioms FranklPoint.margin_above_4080
#print axioms FranklPoint.margin_above_4085
#print axioms FranklPoint.margin_above_4090
#print axioms FranklPoint.margin_above_4095
#print axioms FranklPoint.margin_above_4100
#print axioms FranklPoint.margin_above_4105
#print axioms FranklPoint.margin_above_4110
#print axioms FranklPoint.margin_above_4115
#print axioms FranklPoint.margin_above_4120
#print axioms FranklPoint.margin_above_4125
#print axioms FranklPoint.margin_above_4130
