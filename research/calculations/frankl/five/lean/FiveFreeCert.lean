import FiveLabels
import FiveFreeCert0
import FiveFreeCert1
import FiveFreeCert2
import FiveFreeCert3
import FiveFreeCert4
import FiveFreeCert5
import FiveFreeCert6
import FiveFreeCert7
import FiveFreeCert8

/-! # Rootless branch certificates by shape -/

namespace FranklFive.M.FreeCert

lemma checked300 {H : Finset ℕ} {Q : Prop} (b : Board ⟨3,0,0⟩ H)
    (nr : EmptyCommon ⟨3,0,0⟩ H)
    (ok : ∀ l u, View H l u → Shape.test ⟨3,0,0⟩ l u = true → Q)
    (v : View H 0 (Shape.full ⟨3,0,0⟩)) : Q := by
  exact b.by_run nr ok 33 proof0 (show View H 0 254 from v) check0


lemma checked400 {H : Finset ℕ} {Q : Prop} (b : Board ⟨4,0,0⟩ H)
    (nr : EmptyCommon ⟨4,0,0⟩ H)
    (ok : ∀ l u, View H l u → Shape.test ⟨4,0,0⟩ l u = true → Q)
    (v : View H 0 (Shape.full ⟨4,0,0⟩)) : Q := by
  exact b.by_run nr ok 33 proof1 (show View H 0 65534 from v) check1


lemma checked500 {H : Finset ℕ} {Q : Prop} (b : Board ⟨5,0,0⟩ H)
    (nr : EmptyCommon ⟨5,0,0⟩ H)
    (ok : ∀ l u, View H l u → Shape.test ⟨5,0,0⟩ l u = true → Q)
    (v : View H 0 (Shape.full ⟨5,0,0⟩)) : Q := by
  by_cases e : 31 ∈ H
  · have v := View.grow b v e
    by_cases e : 30 ∈ H
    · have v := View.grow b v e
      exact b.by_run nr ok 33 proof2 (show View H 3221225472 4294967294 from v) check2
    · have v := v.shrink e
      by_cases e : 29 ∈ H
      · have v := View.grow b v e
        exact b.by_run nr ok 33 proof3 (show View H 2684354560 3221225470 from v) check3
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow b v e
          exact b.by_run nr ok 33 proof4 (show View H 2281701376 2684354558 from v) check4
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow b v e
            exact b.by_run nr ok 33 proof5 (show View H 2155872256 2550136830 from v) check5
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow b v e
              exact b.by_run nr ok 33 proof6 (show View H 2147516416 2541748222 from v) check6
            · have v := v.shrink e
              by_cases e : 28 ∈ H
              · have v := View.grow b v e
                exact b.by_run nr ok 33 proof7 (show View H 2415919104 2541715454 from v) check7
              · have v := v.shrink e
                by_cases e : 26 ∈ H
                · have v := View.grow b v e
                  exact b.by_run nr ok 33 proof8 (show View H 2214592512 2273279998 from v) check8
                · have v := v.shrink e
                  by_cases e : 25 ∈ H
                  · have v := View.grow b v e
                    exact b.by_run nr ok 33 proof9 (show View H 2181038080 2206171134 from v) check9
                  · have v := v.shrink e
                    by_cases e : 22 ∈ H
                    · have v := View.grow b v e
                      exact b.by_run nr ok 33 proof10 (show View H 2151677952 2172616702 from v) check10
                    · have v := v.shrink e
                      exact b.by_run nr ok 33 proof11 (show View H 2147483648 2168422398 from v) check11
  · have v := v.shrink e
    by_cases e : 30 ∈ H
    · have v := View.grow b v e
      exact b.by_run nr ok 33 proof12 (show View H 1073741824 2147483646 from v) check12
    · have v := v.shrink e
      by_cases e : 29 ∈ H
      · have v := View.grow b v e
        exact b.by_run nr ok 33 proof13 (show View H 536870912 1073741822 from v) check13
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow b v e
          exact b.by_run nr ok 33 proof14 (show View H 134217728 536870910 from v) check14
        · have v := v.shrink e
          exact b.by_run nr ok 33 proof15 (show View H 0 402653182 from v) check15


lemma checked411 {H : Finset ℕ} {Q : Prop} (b : Board ⟨4,1,1⟩ H)
    (nr : EmptyCommon ⟨4,1,1⟩ H)
    (ok : ∀ l u, View H l u → Shape.test ⟨4,1,1⟩ l u = true → Q)
    (v : View H 0 (Shape.full ⟨4,1,1⟩)) : Q := by
  exact b.by_run nr ok 33 proof16 (show View H 0 48058 from v) check16


lemma checked511 {H : Finset ℕ} {Q : Prop} (b : Board ⟨5,1,1⟩ H)
    (nr : EmptyCommon ⟨5,1,1⟩ H)
    (ok : ∀ l u, View H l u → Shape.test ⟨5,1,1⟩ l u = true → Q)
    (v : View H 0 (Shape.full ⟨5,1,1⟩)) : Q := by
  by_cases e : 31 ∈ H
  · have v := View.grow b v e
    by_cases e : 27 ∈ H
    · have v := View.grow b v e
      exact b.by_run nr ok 33 proof17 (show View H 2281701376 3149642682 from v) check17
    · have v := v.shrink e
      by_cases e : 23 ∈ H
      · have v := View.grow b v e
        exact b.by_run nr ok 33 proof18 (show View H 2155872256 3015424954 from v) check18
      · have v := v.shrink e
        exact b.by_run nr ok 33 proof19 (show View H 2147483648 3007036346 from v) check19
  · have v := v.shrink e
    exact b.by_run nr ok 33 proof20 (show View H 0 1002159034 from v) check20


lemma checked521 {H : Finset ℕ} {Q : Prop} (b : Board ⟨5,2,1⟩ H)
    (nr : EmptyCommon ⟨5,2,1⟩ H)
    (ok : ∀ l u, View H l u → Shape.test ⟨5,2,1⟩ l u = true → Q)
    (v : View H 0 (Shape.full ⟨5,2,1⟩)) : Q := by
  exact b.by_run nr ok 33 proof21 (show View H 0 2408550286 from v) check21


lemma checked522 {H : Finset ℕ} {Q : Prop} (b : Board ⟨5,2,2⟩ H)
    (nr : EmptyCommon ⟨5,2,2⟩ H)
    (ok : ∀ l u, View H l u → Shape.test ⟨5,2,2⟩ l u = true → Q)
    (v : View H 0 (Shape.full ⟨5,2,2⟩)) : Q := by
  exact b.by_run nr ok 33 proof22 (show View H 0 2360315054 from v) check22


theorem checked {H : Finset ℕ} {Q : Prop} {s : Shape} (tested : s.tested) (b : Board s H)
    (nr : EmptyCommon s H) (ok : ∀ l u, View H l u → s.test l u = true → Q)
    (comp : ∀ y ∈ H, s.compat y = true) : Q := by
  have v := b.initial comp
  rcases tested with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact checked300 b nr ok v
  · exact checked400 b nr ok v
  · exact checked500 b nr ok v
  · exact checked411 b nr ok v
  · exact checked511 b nr ok v
  · exact checked521 b nr ok v
  · exact checked522 b nr ok v
end FranklFive.M.FreeCert
#print axioms FranklFive.M.FreeCert.checked
