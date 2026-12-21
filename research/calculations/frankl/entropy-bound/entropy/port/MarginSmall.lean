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

theorem margin_above_4135 (hm : (insert ∅ F).card ≤ 10*10^12) :
    ∃ x, 0.4135 < elementFreq F x :=
  margin_frequency F huc hne (M := 10*10^12) (by norm_num)
    (by exact_mod_cast hm) 1 0 2 38 43
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4140 (hm : (insert ∅ F).card ≤ 23*10^11) :
    ∃ x, 0.4140 < elementFreq F x :=
  margin_frequency F huc hne (M := 23*10^11) (by norm_num)
    (by exact_mod_cast hm) 1 0 2 36 41
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4145 (hm : (insert ∅ F).card ≤ 50*10^10) :
    ∃ x, 0.4145 < elementFreq F x :=
  margin_frequency F huc hne (M := 50*10^10) (by norm_num)
    (by exact_mod_cast hm) 4 1 0 34 39
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4150 (hm : (insert ∅ F).card ≤ 11*10^10) :
    ∃ x, 0.4150 < elementFreq F x :=
  margin_frequency F huc hne (M := 11*10^10) (by norm_num)
    (by exact_mod_cast hm) 0 2 1 32 37
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4155 (hm : (insert ∅ F).card ≤ 28*10^9) :
    ∃ x, 0.4155 < elementFreq F x :=
  margin_frequency F huc hne (M := 28*10^9) (by norm_num)
    (by exact_mod_cast hm) 3 0 1 30 35
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4160 (hm : (insert ∅ F).card ≤ 92*10^8) :
    ∃ x, 0.4160 < elementFreq F x :=
  margin_frequency F huc hne (M := 92*10^8) (by norm_num)
    (by exact_mod_cast hm) 3 0 1 28 33
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4165 (hm : (insert ∅ F).card ≤ 29*10^8) :
    ∃ x, 0.4165 < elementFreq F x :=
  margin_frequency F huc hne (M := 29*10^8) (by norm_num)
    (by exact_mod_cast hm) 3 0 1 27 31
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4170 (hm : (insert ∅ F).card ≤ 10*10^8) :
    ∃ x, 0.4170 < elementFreq F x :=
  margin_frequency F huc hne (M := 10*10^8) (by norm_num)
    (by exact_mod_cast hm) 2 2 0 25 30
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4175 (hm : (insert ∅ F).card ≤ 39*10^7) :
    ∃ x, 0.4175 < elementFreq F x :=
  margin_frequency F huc hne (M := 39*10^7) (by norm_num)
    (by exact_mod_cast hm) 2 2 0 24 29
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4180 (hm : (insert ∅ F).card ≤ 16*10^7) :
    ∃ x, 0.4180 < elementFreq F x :=
  margin_frequency F huc hne (M := 16*10^7) (by norm_num)
    (by exact_mod_cast hm) 2 2 0 23 27
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4185 (hm : (insert ∅ F).card ≤ 70*10^6) :
    ∃ x, 0.4185 < elementFreq F x :=
  margin_frequency F huc hne (M := 70*10^6) (by norm_num)
    (by exact_mod_cast hm) 5 0 0 22 26
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4190 (hm : (insert ∅ F).card ≤ 31*10^6) :
    ∃ x, 0.4190 < elementFreq F x :=
  margin_frequency F huc hne (M := 31*10^6) (by norm_num)
    (by exact_mod_cast hm) 5 0 0 20 25
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4195 (hm : (insert ∅ F).card ≤ 15*10^6) :
    ∃ x, 0.4195 < elementFreq F x :=
  margin_frequency F huc hne (M := 15*10^6) (by norm_num)
    (by exact_mod_cast hm) 1 1 1 19 24
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4200 (hm : (insert ∅ F).card ≤ 75*10^5) :
    ∃ x, 0.4200 < elementFreq F x :=
  margin_frequency F huc hne (M := 75*10^5) (by norm_num)
    (by exact_mod_cast hm) 0 3 0 18 23
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4210 (hm : (insert ∅ F).card ≤ 21*10^5) :
    ∃ x, 0.4210 < elementFreq F x :=
  margin_frequency F huc hne (M := 21*10^5) (by norm_num)
    (by exact_mod_cast hm) 0 0 2 17 21
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4220 (hm : (insert ∅ F).card ≤ 68*10^4) :
    ∃ x, 0.4220 < elementFreq F x :=
  margin_frequency F huc hne (M := 68*10^4) (by norm_num)
    (by exact_mod_cast hm) 2 0 1 15 19
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4230 (hm : (insert ∅ F).card ≤ 27*10^4) :
    ∃ x, 0.4230 < elementFreq F x :=
  margin_frequency F huc hne (M := 27*10^4) (by norm_num)
    (by exact_mod_cast hm) 2 0 1 14 18
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4240 (hm : (insert ∅ F).card ≤ 11*10^4) :
    ∃ x, 0.4240 < elementFreq F x :=
  margin_frequency F huc hne (M := 11*10^4) (by norm_num)
    (by exact_mod_cast hm) 1 2 0 13 17
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4250 (hm : (insert ∅ F).card ≤ 51*10^3) :
    ∃ x, 0.4250 < elementFreq F x :=
  margin_frequency F huc hne (M := 51*10^3) (by norm_num)
    (by exact_mod_cast hm) 4 0 0 12 16
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4260 (hm : (insert ∅ F).card ≤ 26*10^3) :
    ∃ x, 0.4260 < elementFreq F x :=
  margin_frequency F huc hne (M := 26*10^3) (by norm_num)
    (by exact_mod_cast hm) 0 1 1 11 15
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4270 (hm : (insert ∅ F).card ≤ 14*10^3) :
    ∃ x, 0.4270 < elementFreq F x :=
  margin_frequency F huc hne (M := 14*10^3) (by norm_num)
    (by exact_mod_cast hm) 0 1 1 10 14
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4280 (hm : (insert ∅ F).card ≤ 82*10^2) :
    ∃ x, 0.4280 < elementFreq F x :=
  margin_frequency F huc hne (M := 82*10^2) (by norm_num)
    (by exact_mod_cast hm) 2 1 0 9 13
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4290 (hm : (insert ∅ F).card ≤ 49*10^2) :
    ∃ x, 0.4290 < elementFreq F x :=
  margin_frequency F huc hne (M := 49*10^2) (by norm_num)
    (by exact_mod_cast hm) 2 1 0 8 12
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4300 (hm : (insert ∅ F).card ≤ 30*10^2) :
    ∃ x, 0.4300 < elementFreq F x :=
  margin_frequency F huc hne (M := 30*10^2) (by norm_num)
    (by exact_mod_cast hm) 2 1 0 8 12
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4310 (hm : (insert ∅ F).card ≤ 21*10^2) :
    ∃ x, 0.4310 < elementFreq F x :=
  margin_frequency F huc hne (M := 21*10^2) (by norm_num)
    (by exact_mod_cast hm) 1 0 1 7 11
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4320 (hm : (insert ∅ F).card ≤ 14*10^2) :
    ∃ x, 0.4320 < elementFreq F x :=
  margin_frequency F huc hne (M := 14*10^2) (by norm_num)
    (by exact_mod_cast hm) 1 0 1 7 10
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4330 (hm : (insert ∅ F).card ≤ 10*10^2) :
    ∃ x, 0.4330 < elementFreq F x :=
  margin_frequency F huc hne (M := 10*10^2) (by norm_num)
    (by exact_mod_cast hm) 0 2 0 6 10
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4340 (hm : (insert ∅ F).card ≤ 74*10^1) :
    ∃ x, 0.4340 < elementFreq F x :=
  margin_frequency F huc hne (M := 74*10^1) (by norm_num)
    (by exact_mod_cast hm) 0 2 0 6 10
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4350 (hm : (insert ∅ F).card ≤ 53*10^1) :
    ∃ x, 0.4350 < elementFreq F x :=
  margin_frequency F huc hne (M := 53*10^1) (by norm_num)
    (by exact_mod_cast hm) 3 0 0 5 9
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4360 (hm : (insert ∅ F).card ≤ 42*10^1) :
    ∃ x, 0.4360 < elementFreq F x :=
  margin_frequency F huc hne (M := 42*10^1) (by norm_num)
    (by exact_mod_cast hm) 3 0 0 5 9
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4370 (hm : (insert ∅ F).card ≤ 32*10^1) :
    ∃ x, 0.4370 < elementFreq F x :=
  margin_frequency F huc hne (M := 32*10^1) (by norm_num)
    (by exact_mod_cast hm) 3 0 0 5 8
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4380 (hm : (insert ∅ F).card ≤ 23*10^1) :
    ∃ x, 0.4380 < elementFreq F x :=
  margin_frequency F huc hne (M := 23*10^1) (by norm_num)
    (by exact_mod_cast hm) 3 0 0 4 8
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4390 (hm : (insert ∅ F).card ≤ 20*10^1) :
    ∃ x, 0.4390 < elementFreq F x :=
  margin_frequency F huc hne (M := 20*10^1) (by norm_num)
    (by exact_mod_cast hm) 1 1 0 4 8
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4400 (hm : (insert ∅ F).card ≤ 16*10^1) :
    ∃ x, 0.4400 < elementFreq F x :=
  margin_frequency F huc hne (M := 16*10^1) (by norm_num)
    (by exact_mod_cast hm) 1 1 0 4 7
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4450 (hm : (insert ∅ F).card ≤ 67) :
    ∃ x, 0.4450 < elementFreq F x :=
  margin_frequency F huc hne (M := 67) (by norm_num)
    (by exact_mod_cast hm) 1 1 0 3 6
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

theorem margin_above_4500 (hm : (insert ∅ F).card ≤ 27) :
    ∃ x, 0.4500 < elementFreq F x :=
  margin_frequency F huc hne (M := 27) (by norm_num)
    (by exact_mod_cast hm) 1 1 0 2 5
    (by norm_num [margin_test, clipFactor, scale, scaleLo, scaleHi, peak, liftProb])

end FranklPoint
#print axioms FranklPoint.margin_above_4135
#print axioms FranklPoint.margin_above_4140
#print axioms FranklPoint.margin_above_4145
#print axioms FranklPoint.margin_above_4150
#print axioms FranklPoint.margin_above_4155
#print axioms FranklPoint.margin_above_4160
#print axioms FranklPoint.margin_above_4165
#print axioms FranklPoint.margin_above_4170
#print axioms FranklPoint.margin_above_4175
#print axioms FranklPoint.margin_above_4180
#print axioms FranklPoint.margin_above_4185
#print axioms FranklPoint.margin_above_4190
#print axioms FranklPoint.margin_above_4195
#print axioms FranklPoint.margin_above_4200
#print axioms FranklPoint.margin_above_4210
#print axioms FranklPoint.margin_above_4220
#print axioms FranklPoint.margin_above_4230
#print axioms FranklPoint.margin_above_4240
#print axioms FranklPoint.margin_above_4250
#print axioms FranklPoint.margin_above_4260
#print axioms FranklPoint.margin_above_4270
#print axioms FranklPoint.margin_above_4280
#print axioms FranklPoint.margin_above_4290
#print axioms FranklPoint.margin_above_4300
#print axioms FranklPoint.margin_above_4310
#print axioms FranklPoint.margin_above_4320
#print axioms FranklPoint.margin_above_4330
#print axioms FranklPoint.margin_above_4340
#print axioms FranklPoint.margin_above_4350
#print axioms FranklPoint.margin_above_4360
#print axioms FranklPoint.margin_above_4370
#print axioms FranklPoint.margin_above_4380
#print axioms FranklPoint.margin_above_4390
#print axioms FranklPoint.margin_above_4400
#print axioms FranklPoint.margin_above_4450
#print axioms FranklPoint.margin_above_4500
