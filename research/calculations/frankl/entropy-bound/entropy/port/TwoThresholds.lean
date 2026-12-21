import TwoFinite

/-!
# Two-point strict frequency thresholds by family size

The size bound counts the empty set once, whether or not it was originally
present. The conclusion concerns frequencies in the original family.
-/
open Finset FranklEntropy
namespace FranklPoint

variable {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (huc : IsUnionClosed F) (hne : HasNonemptySet F)
include huc hne

set_option exponentiation.threshold 1000 in
theorem two_above_4006 (hm : (insert ∅ F).card ≤ 2*10^236) :
    ∃ i, 0.4006 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 2*10^236) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 773 (by norm_num [two_test, peak])

set_option exponentiation.threshold 1000 in
theorem two_above_4007 (hm : (insert ∅ F).card ≤ 5*10^119) :
    ∃ i, 0.4007 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 5*10^119) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 387 (by norm_num [two_test, peak])

set_option exponentiation.threshold 1000 in
theorem two_above_4008 (hm : (insert ∅ F).card ≤ 68*10^79) :
    ∃ i, 0.4008 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 68*10^79) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 258 (by norm_num [two_test, peak])

theorem two_above_4009 (hm : (insert ∅ F).card ≤ 21*10^60) :
    ∃ i, 0.4009 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 21*10^60) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 194 (by norm_num [two_test, peak])

theorem two_above_4010 (hm : (insert ∅ F).card ≤ 4*10^49) :
    ∃ i, 0.401 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 4*10^49) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 155 (by norm_num [two_test, peak])

theorem two_above_4015 (hm : (insert ∅ F).card ≤ 11*10^25) :
    ∃ i, 0.4015 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 11*10^25) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 78 (by norm_num [two_test, peak])

theorem two_above_4017 (hm : (insert ∅ F).card ≤ 12*10^21) :
    ∃ i, 0.4017 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 12*10^21) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 65 (by norm_num [two_test, peak])

theorem two_above_4018 (hm : (insert ∅ F).card ≤ 36*10^19) :
    ∃ i, 0.4018 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 36*10^19) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 60 (by norm_num [two_test, peak])

theorem two_above_4019 (hm : (insert ∅ F).card ≤ 17*10^18) :
    ∃ i, 0.4019 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 17*10^18) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 56 (by norm_num [two_test, peak])

theorem two_above_4020 (hm : (insert ∅ F).card ≤ 13*10^17) :
    ∃ i, 0.402 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 13*10^17) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 52 (by norm_num [two_test, peak])

theorem two_above_4021 (hm : (insert ∅ F).card ≤ 13*10^16) :
    ∃ i, 0.4021 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 13*10^16) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 49 (by norm_num [two_test, peak])

theorem two_above_4022 (hm : (insert ∅ F).card ≤ 17*10^15) :
    ∃ i, 0.4022 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 17*10^15) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 46 (by norm_num [two_test, peak])

theorem two_above_4023 (hm : (insert ∅ F).card ≤ 27*10^14) :
    ∃ i, 0.4023 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 27*10^14) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 43 (by norm_num [two_test, peak])

theorem two_above_4024 (hm : (insert ∅ F).card ≤ 55*10^13) :
    ∃ i, 0.4024 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 55*10^13) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 41 (by norm_num [two_test, peak])

theorem two_above_4025 (hm : (insert ∅ F).card ≤ 129*10^12) :
    ∃ i, 0.4025 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 129*10^12) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 39 (by norm_num [two_test, peak])

theorem two_above_4030 (hm : (insert ∅ F).card ≤ 47*10^10) :
    ∃ i, 0.403 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 47*10^10) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 31 (by norm_num [two_test, peak])

theorem two_above_4035 (hm : (insert ∅ F).card ≤ 11*10^9) :
    ∃ i, 0.4035 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 11*10^9) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 26 (by norm_num [two_test, peak])

theorem two_above_4040 (hm : (insert ∅ F).card ≤ 75*10^7) :
    ∃ i, 0.404 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 75*10^7) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 23 (by norm_num [two_test, peak])

theorem two_above_40421 (hm : (insert ∅ F).card ≤ 29*10^7) :
    ∃ i, 0.40421 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 29*10^7) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 21 (by norm_num [two_test, peak])

theorem two_above_4043 (hm : (insert ∅ F).card ≤ 21*10^7) :
    ∃ i, 0.4043 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 21*10^7) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 21 (by norm_num [two_test, peak])

theorem two_above_4044 (hm : (insert ∅ F).card ≤ 14*10^7) :
    ∃ i, 0.4044 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 14*10^7) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 20 (by norm_num [two_test, peak])

theorem two_above_4045 (hm : (insert ∅ F).card ≤ 10^8) :
    ∃ i, 0.4045 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 10^8) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 20 (by norm_num [two_test, peak])

theorem two_above_4050 (hm : (insert ∅ F).card ≤ 19*10^6) :
    ∃ i, 0.405 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 19*10^6) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 18 (by norm_num [two_test, peak])

theorem two_above_4060 (hm : (insert ∅ F).card ≤ 18*10^5) :
    ∃ i, 0.406 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 18*10^5) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 15 (by norm_num [two_test, peak])

theorem two_above_4070 (hm : (insert ∅ F).card ≤ 340000) :
    ∃ i, 0.407 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 340000) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 12 (by norm_num [two_test, peak])

theorem two_above_4080 (hm : (insert ∅ F).card ≤ 102000) :
    ∃ i, 0.408 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 102000) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 11 (by norm_num [two_test, peak])

theorem two_above_4090 (hm : (insert ∅ F).card ≤ 37500) :
    ∃ i, 0.409 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 37500) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 10 (by norm_num [two_test, peak])

theorem two_above_4100 (hm : (insert ∅ F).card ≤ 17200) :
    ∃ i, 0.41 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 17200) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 9 (by norm_num [two_test, peak])

theorem two_above_4120 (hm : (insert ∅ F).card ≤ 5200) :
    ∃ i, 0.412 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 5200) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 7 (by norm_num [two_test, peak])

theorem two_above_4150 (hm : (insert ∅ F).card ≤ 1500) :
    ∃ i, 0.415 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 1500) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 6 (by norm_num [two_test, peak])

theorem two_above_4200 (hm : (insert ∅ F).card ≤ 380) :
    ∃ i, 0.42 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 380) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 4 (by norm_num [two_test, peak])

theorem two_above_4250 (hm : (insert ∅ F).card ≤ 148) :
    ∃ i, 0.425 < elementFreq F i :=
  two_finite_frequency F huc hne (M := 148) (by norm_num) (by norm_num)
    (by exact_mod_cast hm) 3 (by norm_num [two_test, peak])

end FranklPoint
#print axioms FranklPoint.two_above_4006
#print axioms FranklPoint.two_above_4007
#print axioms FranklPoint.two_above_4008
#print axioms FranklPoint.two_above_4009
#print axioms FranklPoint.two_above_4010
#print axioms FranklPoint.two_above_4015
#print axioms FranklPoint.two_above_4017
#print axioms FranklPoint.two_above_4018
#print axioms FranklPoint.two_above_4019
#print axioms FranklPoint.two_above_4020
#print axioms FranklPoint.two_above_4021
#print axioms FranklPoint.two_above_4022
#print axioms FranklPoint.two_above_4023
#print axioms FranklPoint.two_above_4024
#print axioms FranklPoint.two_above_4025
#print axioms FranklPoint.two_above_4030
#print axioms FranklPoint.two_above_4035
#print axioms FranklPoint.two_above_4040
#print axioms FranklPoint.two_above_40421
#print axioms FranklPoint.two_above_4043
#print axioms FranklPoint.two_above_4044
#print axioms FranklPoint.two_above_4045
#print axioms FranklPoint.two_above_4050
#print axioms FranklPoint.two_above_4060
#print axioms FranklPoint.two_above_4070
#print axioms FranklPoint.two_above_4080
#print axioms FranklPoint.two_above_4090
#print axioms FranklPoint.two_above_4100
#print axioms FranklPoint.two_above_4120
#print axioms FranklPoint.two_above_4150
#print axioms FranklPoint.two_above_4200
#print axioms FranklPoint.two_above_4250
