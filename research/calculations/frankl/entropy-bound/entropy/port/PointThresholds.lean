import PointFinite

/-!
# Explicit strict frequency thresholds by family size

The size bound counts the empty set once, whether or not it was originally
present. The conclusion concerns frequencies in the original family.
-/
open Finset FranklEntropy
namespace FranklPoint

variable {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (huc : IsUnionClosed F) (hne : HasNonemptySet F)
include huc hne

set_option exponentiation.threshold 500 in
theorem above_4006 (hm : (insert ∅ F).card ≤ 10^120) :
    ∃ i, 0.4006 < elementFreq F i :=
  finite_frequency F huc hne (M := 10^120) (by norm_num)
    (by exact_mod_cast hm) 387 (by norm_num [test, peak])

theorem above_4007 (hm : (insert ∅ F).card ≤ 6*10^61) :
    ∃ i, 0.4007 < elementFreq F i :=
  finite_frequency F huc hne (M := 6*10^61) (by norm_num)
    (by exact_mod_cast hm) 194 (by norm_num [test, peak])

theorem above_4008 (hm : (insert ∅ F).card ≤ 17*10^41) :
    ∃ i, 0.4008 < elementFreq F i :=
  finite_frequency F huc hne (M := 17*10^41) (by norm_num)
    (by exact_mod_cast hm) 130 (by norm_num [test, peak])

theorem above_4009 (hm : (insert ∅ F).card ≤ 25*10^31) :
    ∃ i, 0.4009 < elementFreq F i :=
  finite_frequency F huc hne (M := 25*10^31) (by norm_num)
    (by exact_mod_cast hm) 98 (by norm_num [test, peak])

theorem above_4010 (hm : (insert ∅ F).card ≤ 3*10^26) :
    ∃ i, 0.401 < elementFreq F i :=
  finite_frequency F huc hne (M := 3*10^26) (by norm_num)
    (by exact_mod_cast hm) 78 (by norm_num [test, peak])

theorem above_4015 (hm : (insert ∅ F).card ≤ 36*10^13) :
    ∃ i, 0.4015 < elementFreq F i :=
  finite_frequency F huc hne (M := 36*10^13) (by norm_num)
    (by exact_mod_cast hm) 40 (by norm_num [test, peak])

theorem above_4017 (hm : (insert ∅ F).card ≤ 35*10^11) :
    ∃ i, 0.4017 < elementFreq F i :=
  finite_frequency F huc hne (M := 35*10^11) (by norm_num)
    (by exact_mod_cast hm) 33 (by norm_num [test, peak])

theorem above_40178 (hm : (insert ∅ F).card ≤ 8*10^11) :
    ∃ i, 0.40178 < elementFreq F i :=
  finite_frequency F huc hne (M := 8*10^11) (by norm_num)
    (by exact_mod_cast hm) 31 (by norm_num [test, peak])

theorem above_4018 (hm : (insert ∅ F).card ≤ 59*10^10) :
    ∃ i, 0.4018 < elementFreq F i :=
  finite_frequency F huc hne (M := 59*10^10) (by norm_num)
    (by exact_mod_cast hm) 31 (by norm_num [test, peak])

theorem above_4019 (hm : (insert ∅ F).card ≤ 12*10^10) :
    ∃ i, 0.4019 < elementFreq F i :=
  finite_frequency F huc hne (M := 12*10^10) (by norm_num)
    (by exact_mod_cast hm) 29 (by norm_num [test, peak])

theorem above_4020 (hm : (insert ∅ F).card ≤ 33*10^9) :
    ∃ i, 0.402 < elementFreq F i :=
  finite_frequency F huc hne (M := 33*10^9) (by norm_num)
    (by exact_mod_cast hm) 27 (by norm_num [test, peak])

theorem above_4021 (hm : (insert ∅ F).card ≤ 10^10) :
    ∃ i, 0.4021 < elementFreq F i :=
  finite_frequency F huc hne (M := 10^10) (by norm_num)
    (by exact_mod_cast hm) 25 (by norm_num [test, peak])

theorem above_4022 (hm : (insert ∅ F).card ≤ 35*10^8) :
    ∃ i, 0.4022 < elementFreq F i :=
  finite_frequency F huc hne (M := 35*10^8) (by norm_num)
    (by exact_mod_cast hm) 24 (by norm_num [test, peak])

theorem above_4023 (hm : (insert ∅ F).card ≤ 13*10^8) :
    ∃ i, 0.4023 < elementFreq F i :=
  finite_frequency F huc hne (M := 13*10^8) (by norm_num)
    (by exact_mod_cast hm) 23 (by norm_num [test, peak])

theorem above_4024 (hm : (insert ∅ F).card ≤ 58*10^7) :
    ∃ i, 0.4024 < elementFreq F i :=
  finite_frequency F huc hne (M := 58*10^7) (by norm_num)
    (by exact_mod_cast hm) 21 (by norm_num [test, peak])

theorem above_4025 (hm : (insert ∅ F).card ≤ 27*10^7) :
    ∃ i, 0.4025 < elementFreq F i :=
  finite_frequency F huc hne (M := 27*10^7) (by norm_num)
    (by exact_mod_cast hm) 20 (by norm_num [test, peak])

theorem above_4030 (hm : (insert ∅ F).card ≤ 14*10^6) :
    ∃ i, 0.403 < elementFreq F i :=
  finite_frequency F huc hne (M := 14*10^6) (by norm_num)
    (by exact_mod_cast hm) 16 (by norm_num [test, peak])

theorem above_4035 (hm : (insert ∅ F).card ≤ 21*10^5) :
    ∃ i, 0.4035 < elementFreq F i :=
  finite_frequency F huc hne (M := 21*10^5) (by norm_num)
    (by exact_mod_cast hm) 14 (by norm_num [test, peak])

theorem above_4040 (hm : (insert ∅ F).card ≤ 52*10^4) :
    ∃ i, 0.404 < elementFreq F i :=
  finite_frequency F huc hne (M := 52*10^4) (by norm_num)
    (by exact_mod_cast hm) 12 (by norm_num [test, peak])

theorem above_4050 (hm : (insert ∅ F).card ≤ 72000) :
    ∃ i, 0.405 < elementFreq F i :=
  finite_frequency F huc hne (M := 72000) (by norm_num)
    (by exact_mod_cast hm) 10 (by norm_num [test, peak])

theorem above_4060 (hm : (insert ∅ F).card ≤ 20000) :
    ∃ i, 0.406 < elementFreq F i :=
  finite_frequency F huc hne (M := 20000) (by norm_num)
    (by exact_mod_cast hm) 8 (by norm_num [test, peak])

theorem above_4070 (hm : (insert ∅ F).card ≤ 7900) :
    ∃ i, 0.407 < elementFreq F i :=
  finite_frequency F huc hne (M := 7900) (by norm_num)
    (by exact_mod_cast hm) 7 (by norm_num [test, peak])

theorem above_4080 (hm : (insert ∅ F).card ≤ 3800) :
    ∃ i, 0.408 < elementFreq F i :=
  finite_frequency F huc hne (M := 3800) (by norm_num)
    (by exact_mod_cast hm) 6 (by norm_num [test, peak])

theorem above_4090 (hm : (insert ∅ F).card ≤ 2000) :
    ∃ i, 0.409 < elementFreq F i :=
  finite_frequency F huc hne (M := 2000) (by norm_num)
    (by exact_mod_cast hm) 5 (by norm_num [test, peak])

theorem above_4100 (hm : (insert ∅ F).card ≤ 1300) :
    ∃ i, 0.41 < elementFreq F i :=
  finite_frequency F huc hne (M := 1300) (by norm_num)
    (by exact_mod_cast hm) 5 (by norm_num [test, peak])

theorem above_4120 (hm : (insert ∅ F).card ≤ 610) :
    ∃ i, 0.412 < elementFreq F i :=
  finite_frequency F huc hne (M := 610) (by norm_num)
    (by exact_mod_cast hm) 4 (by norm_num [test, peak])

theorem above_4150 (hm : (insert ∅ F).card ≤ 250) :
    ∃ i, 0.415 < elementFreq F i :=
  finite_frequency F huc hne (M := 250) (by norm_num)
    (by exact_mod_cast hm) 3 (by norm_num [test, peak])

theorem above_4200 (hm : (insert ∅ F).card ≤ 90) :
    ∃ i, 0.42 < elementFreq F i :=
  finite_frequency F huc hne (M := 90) (by norm_num)
    (by exact_mod_cast hm) 2 (by norm_num [test, peak])

end FranklPoint
#print axioms FranklPoint.above_4006
#print axioms FranklPoint.above_4007
#print axioms FranklPoint.above_4008
#print axioms FranklPoint.above_4009
#print axioms FranklPoint.above_4010
#print axioms FranklPoint.above_4015
#print axioms FranklPoint.above_4017
#print axioms FranklPoint.above_40178
#print axioms FranklPoint.above_4018
#print axioms FranklPoint.above_4019
#print axioms FranklPoint.above_4020
#print axioms FranklPoint.above_4021
#print axioms FranklPoint.above_4022
#print axioms FranklPoint.above_4023
#print axioms FranklPoint.above_4024
#print axioms FranklPoint.above_4025
#print axioms FranklPoint.above_4030
#print axioms FranklPoint.above_4035
#print axioms FranklPoint.above_4040
#print axioms FranklPoint.above_4050
#print axioms FranklPoint.above_4060
#print axioms FranklPoint.above_4070
#print axioms FranklPoint.above_4080
#print axioms FranklPoint.above_4090
#print axioms FranklPoint.above_4100
#print axioms FranklPoint.above_4120
#print axioms FranklPoint.above_4150
#print axioms FranklPoint.above_4200
