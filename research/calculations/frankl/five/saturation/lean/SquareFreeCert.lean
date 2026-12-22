import SquareBoard
import SquareNum00
import SquareNum01
import SquareNum02
import SquareNum03
import SquareNum04
import SquareNum05
import SquareNum06
import SquareNum07
import SquareNum08
import SquareNum09
import SquareNum10
import SquareNum11
import SquareNum12
import SquareNum13
import SquareNum14
import SquareNum15
import SquareNum16
import SquareNum17
import SquareNum18
import SquareNum19
import SquareNum20
import SquareNum21
import SquareNum22
import SquareNum23
import SquareNum24
import SquareNum25
import SquareNum26
import SquareNum27
import SquareNum28
import SquareNum29
import SquareNum30
import SquareNum31
import SquareNum32
import SquareNum33
import SquareNum34
import SquareNum35
import SquareNum36
import SquareNum37
import SquareNum38
import SquareNum39
import SquareNum40
import SquareNum41
import SquareNum42
import SquareNum43
import SquareNum44
import SquareNum45
import SquareNum46
import SquareNum47
import SquareNum48
import SquareNum49
import SquareNum50
import SquareNum51
import SquareNum52
import SquareNum53
import SquareNum54
import SquareNum55
import SquareNum56
import SquareNum57
import SquareNum58
import SquareNum59
import SquareNum60
import SquareNum61
import SquareNum62
import SquareNum63
import SquareNum64
import SquareNum65
import SquareNum66
import SquareNum67
import SquareNum68
import SquareNum69
import SquareNum70
import SquareNum71
import SquareNum72
import SquareNum73
import SquareNum74
import SquareNum75
import SquareNum76
import SquareNum77
import SquareNum78
import SquareNum79
import SquareNum80

/-! # Rootless certificates by profile -/

namespace FranklSquare.Num
open FranklFive.M
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 1000000
theorem checked0 : RootlessChecked ⟨⟨3,0,0⟩,7,0,17969⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  exact c.by_run 33 proof0 (show View H 0 254 from v) check0

theorem checked1 : RootlessChecked ⟨⟨4,0,0⟩,0,0,439725⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  exact c.by_run 33 proof1 (show View H 0 65534 from v) check1

theorem checked2 : RootlessChecked ⟨⟨4,0,0⟩,1,0,372078⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  exact c.by_run 33 proof2 (show View H 0 65534 from v) check2

theorem checked3 : RootlessChecked ⟨⟨4,0,0⟩,3,0,338349⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  exact c.by_run 33 proof3 (show View H 0 65534 from v) check3

theorem checked4 : RootlessChecked ⟨⟨4,0,0⟩,7,0,307596⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  exact c.by_run 33 proof4 (show View H 0 65534 from v) check4

theorem checked5 : RootlessChecked ⟨⟨4,0,0⟩,15,0,304425⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 15 ∈ H
  · have v := View.grow c.board v e
    exact c.by_run 33 proof5 (show View H 32768 65534 from v) check5
  · have v := v.shrink e
    exact c.by_run 33 proof6 (show View H 0 32766 from v) check6

theorem checked6 : RootlessChecked ⟨⟨4,1,1⟩,14,0,270912⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  exact c.by_run 33 proof7 (show View H 0 48058 from v) check7

theorem checked7 : RootlessChecked ⟨⟨5,0,0⟩,0,0,9741609⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 30 ∈ H
    · have v := View.grow c.board v e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof8 (show View H 4026531840 4294967294 from v) check8
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof9 (show View H 3422552064 3758096382 from v) check9
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof10 (show View H 3233808384 3623878654 from v) check10
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof11 (show View H 3221274624 3615490046 from v) check11
            · have v := v.shrink e
              by_cases e : 25 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof12 (show View H 3271557120 3615457278 from v) check12
              · have v := v.shrink e
                exact c.by_run 33 proof13 (show View H 3221225472 3581902846 from v) check13
    · have v := v.shrink e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof14 (show View H 2852126720 3221225470 from v) check14
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof15 (show View H 2694840320 3087007742 from v) check15
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof16 (show View H 2684395520 3078619134 from v) check16
            · have v := v.shrink e
              by_cases e : 26 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof17 (show View H 2768240640 3078586366 from v) check17
              · have v := v.shrink e
                exact c.by_run 33 proof18 (show View H 2684354560 3011477502 from v) check18
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof19 (show View H 2290614272 2684354558 from v) check19
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof20 (show View H 2281736192 2675965950 from v) check20
            · have v := v.shrink e
              by_cases e : 28 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof21 (show View H 2566914048 2675933182 from v) check21
              · have v := v.shrink e
                exact c.by_run 33 proof22 (show View H 2281701376 2407497726 from v) check22
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof23 (show View H 2155905152 2550136830 from v) check23
            · have v := v.shrink e
              by_cases e : 28 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof24 (show View H 2425356288 2550104062 from v) check24
              · have v := v.shrink e
                exact c.by_run 33 proof25 (show View H 2155872256 2281668606 from v) check25
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              by_cases e : 28 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof26 (show View H 2415955968 2541748222 from v) check26
              · have v := v.shrink e
                exact c.by_run 33 proof27 (show View H 2147516416 2273312766 from v) check27
            · have v := v.shrink e
              by_cases e : 28 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof28 (show View H 2415919104 2541715454 from v) check28
              · have v := v.shrink e
                by_cases e : 26 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof29 (show View H 2214592512 2273279998 from v) check29
                · have v := v.shrink e
                  by_cases e : 25 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof30 (show View H 2181038080 2206171134 from v) check30
                  · have v := v.shrink e
                    by_cases e : 22 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof31 (show View H 2151677952 2172616702 from v) check31
                    · have v := v.shrink e
                      by_cases e : 21 ∈ H
                      · have v := View.grow c.board v e
                        exact c.by_run 33 proof32 (show View H 2149580800 2168422398 from v) check32
                      · have v := v.shrink e
                        by_cases e : 19 ∈ H
                        · have v := View.grow c.board v e
                          exact c.by_run 33 proof33 (show View H 2148007936 2166325246 from v) check33
                        · have v := v.shrink e
                          exact c.by_run 33 proof34 (show View H 2147483648 2165800958 from v) check34
  · have v := v.shrink e
    by_cases e : 30 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof35 (show View H 1073741824 2147483646 from v) check35
    · have v := v.shrink e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof36 (show View H 536870912 1073741822 from v) check36
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof37 (show View H 134217728 536870910 from v) check37
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof38 (show View H 8388608 402653182 from v) check38
          · have v := v.shrink e
            exact c.by_run 33 proof39 (show View H 0 394264574 from v) check39

theorem checked8 : RootlessChecked ⟨⟨5,0,0⟩,1,0,8659212⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 29 ∈ H
    · have v := View.grow c.board v e
      by_cases e : 27 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof40 (show View H 2852126720 4294967294 from v) check40
      · have v := v.shrink e
        by_cases e : 23 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof41 (show View H 2694840320 4160749566 from v) check41
        · have v := v.shrink e
          by_cases e : 15 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof42 (show View H 2684395520 4152360958 from v) check42
          · have v := v.shrink e
            by_cases e : 30 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof43 (show View H 4026531840 4152328190 from v) check43
            · have v := v.shrink e
              by_cases e : 19 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof44 (show View H 2685009920 3078586366 from v) check44
              · have v := v.shrink e
                exact c.by_run 33 proof45 (show View H 2684354560 3078062078 from v) check45
    · have v := v.shrink e
      by_cases e : 27 ∈ H
      · have v := View.grow c.board v e
        by_cases e : 23 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof46 (show View H 2290614272 3758096382 from v) check46
        · have v := v.shrink e
          by_cases e : 15 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof47 (show View H 2281736192 3749707774 from v) check47
          · have v := v.shrink e
            by_cases e : 30 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof48 (show View H 3422552064 3749675006 from v) check48
            · have v := v.shrink e
              by_cases e : 21 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof49 (show View H 2283929600 2675933182 from v) check49
              · have v := v.shrink e
                by_cases e : 13 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof50 (show View H 2281710080 2673836030 from v) check50
                · have v := v.shrink e
                  exact c.by_run 33 proof51 (show View H 2281701376 2673827838 from v) check51
      · have v := v.shrink e
        by_cases e : 23 ∈ H
        · have v := View.grow c.board v e
          by_cases e : 15 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof52 (show View H 2155905152 3623878654 from v) check52
          · have v := v.shrink e
            by_cases e : 30 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof53 (show View H 3233808384 3623845886 from v) check53
            · have v := v.shrink e
              by_cases e : 25 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof54 (show View H 2189557760 2550104062 from v) check54
              · have v := v.shrink e
                by_cases e : 13 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof55 (show View H 2155880480 2516549630 from v) check55
                · have v := v.shrink e
                  exact c.by_run 33 proof56 (show View H 2155872256 2516541438 from v) check56
        · have v := v.shrink e
          by_cases e : 15 ∈ H
          · have v := View.grow c.board v e
            by_cases e : 30 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof57 (show View H 3221274624 3615490046 from v) check57
            · have v := v.shrink e
              by_cases e : 25 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof58 (show View H 2181071360 2541748222 from v) check58
              · have v := v.shrink e
                exact c.by_run 33 proof59 (show View H 2147516416 2508193790 from v) check59
          · have v := v.shrink e
            by_cases e : 30 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof60 (show View H 3221225472 3615457278 from v) check60
            · have v := v.shrink e
              by_cases e : 25 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof61 (show View H 2181038080 2541715454 from v) check61
              · have v := v.shrink e
                by_cases e : 21 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof62 (show View H 2149580800 2508161022 from v) check62
                · have v := v.shrink e
                  by_cases e : 19 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof63 (show View H 2148007936 2506063870 from v) check63
                  · have v := v.shrink e
                    by_cases e : 13 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof64 (show View H 2147491840 2505539582 from v) check64
                    · have v := v.shrink e
                      by_cases e : 11 ∈ H
                      · have v := View.grow c.board v e
                        exact c.by_run 33 proof65 (show View H 2147485696 2505531390 from v) check65
                      · have v := v.shrink e
                        exact c.by_run 33 proof66 (show View H 2147483648 2505529342 from v) check66
  · have v := v.shrink e
    by_cases e : 29 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof67 (show View H 536870912 2147483646 from v) check67
    · have v := v.shrink e
      by_cases e : 27 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof68 (show View H 134217728 1610612734 from v) check68
      · have v := v.shrink e
        by_cases e : 23 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof69 (show View H 8388608 1476395006 from v) check69
        · have v := v.shrink e
          by_cases e : 15 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof70 (show View H 32768 1468006398 from v) check70
          · have v := v.shrink e
            exact c.by_run 33 proof71 (show View H 0 1467973630 from v) check71

theorem checked9 : RootlessChecked ⟨⟨5,0,0⟩,3,0,8659274⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 30 ∈ H
    · have v := View.grow c.board v e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof72 (show View H 4026531840 4294967294 from v) check72
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof73 (show View H 3422552064 3758096382 from v) check73
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof74 (show View H 3233808384 3623878654 from v) check74
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof75 (show View H 3221274624 3615490046 from v) check75
            · have v := v.shrink e
              exact c.by_run 33 proof76 (show View H 3221225472 3615457278 from v) check76
    · have v := v.shrink e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof77 (show View H 2852126720 3221225470 from v) check77
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof78 (show View H 2694840320 3087007742 from v) check78
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof79 (show View H 2684395520 3078619134 from v) check79
            · have v := v.shrink e
              exact c.by_run 33 proof80 (show View H 2684354560 3078586366 from v) check80
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof81 (show View H 2290614272 2684354558 from v) check81
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof82 (show View H 2281736192 2675965950 from v) check82
            · have v := v.shrink e
              exact c.by_run 33 proof83 (show View H 2281701376 2675933182 from v) check83
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof84 (show View H 2155905152 2550136830 from v) check84
            · have v := v.shrink e
              exact c.by_run 33 proof85 (show View H 2155872256 2550104062 from v) check85
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof86 (show View H 2147516416 2541748222 from v) check86
            · have v := v.shrink e
              by_cases e : 19 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof87 (show View H 2148007936 2541715454 from v) check87
              · have v := v.shrink e
                by_cases e : 11 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof88 (show View H 2147485696 2541191166 from v) check88
                · have v := v.shrink e
                  by_cases e : 7 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof89 (show View H 2147483776 2541189118 from v) check89
                  · have v := v.shrink e
                    by_cases e : 26 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof90 (show View H 2214592512 2541188990 from v) check90
                    · have v := v.shrink e
                      by_cases e : 25 ∈ H
                      · have v := View.grow c.board v e
                        exact c.by_run 33 proof91 (show View H 2181038080 2474080126 from v) check91
                      · have v := v.shrink e
                        exact c.by_run 33 proof92 (show View H 2147483648 2440525694 from v) check92
  · have v := v.shrink e
    by_cases e : 27 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof93 (show View H 134217728 2147483646 from v) check93
    · have v := v.shrink e
      by_cases e : 23 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof94 (show View H 8388608 2013265918 from v) check94
      · have v := v.shrink e
        by_cases e : 15 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof95 (show View H 32768 2004877310 from v) check95
        · have v := v.shrink e
          by_cases e : 30 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof96 (show View H 1073741824 2004844542 from v) check96
          · have v := v.shrink e
            exact c.by_run 33 proof97 (show View H 0 931102718 from v) check97

theorem checked10 : RootlessChecked ⟨⟨5,0,0⟩,7,0,9741609⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 30 ∈ H
    · have v := View.grow c.board v e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof98 (show View H 4026531840 4294967294 from v) check98
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof99 (show View H 3422552064 3758096382 from v) check99
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof100 (show View H 3233808384 3623878654 from v) check100
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof101 (show View H 3221274624 3615490046 from v) check101
            · have v := v.shrink e
              by_cases e : 7 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof102 (show View H 3221225664 3615457278 from v) check102
              · have v := v.shrink e
                by_cases e : 25 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof103 (show View H 3271557120 3615457150 from v) check103
                · have v := v.shrink e
                  by_cases e : 21 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof104 (show View H 3224371200 3581902718 from v) check104
                  · have v := v.shrink e
                    exact c.by_run 33 proof105 (show View H 3221225472 3579805566 from v) check105
    · have v := v.shrink e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof106 (show View H 2852126720 3221225470 from v) check106
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof107 (show View H 2694840320 3087007742 from v) check107
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof108 (show View H 2684395520 3078619134 from v) check108
            · have v := v.shrink e
              by_cases e : 7 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof109 (show View H 2684354720 3078586366 from v) check109
              · have v := v.shrink e
                by_cases e : 26 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof110 (show View H 2768240640 3078586238 from v) check110
                · have v := v.shrink e
                  by_cases e : 22 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof111 (show View H 2689597440 3011477374 from v) check111
                  · have v := v.shrink e
                    exact c.by_run 33 proof112 (show View H 2684354560 3007283070 from v) check112
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof113 (show View H 2290614272 2684354558 from v) check113
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof114 (show View H 2281736192 2675965950 from v) check114
            · have v := v.shrink e
              by_cases e : 7 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof115 (show View H 2281701512 2675933182 from v) check115
              · have v := v.shrink e
                by_cases e : 28 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof116 (show View H 2566914048 2675933054 from v) check116
                · have v := v.shrink e
                  by_cases e : 22 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof117 (show View H 2286157824 2407497598 from v) check117
                  · have v := v.shrink e
                    exact c.by_run 33 proof118 (show View H 2281701376 2403303294 from v) check118
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof119 (show View H 2155905152 2550136830 from v) check119
            · have v := v.shrink e
              by_cases e : 28 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof120 (show View H 2425356288 2550104062 from v) check120
              · have v := v.shrink e
                by_cases e : 26 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof121 (show View H 2223243264 2281668606 from v) check121
                · have v := v.shrink e
                  exact c.by_run 33 proof122 (show View H 2155872256 2214559742 from v) check122
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              by_cases e : 28 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof123 (show View H 2415955968 2541748222 from v) check123
              · have v := v.shrink e
                exact c.by_run 33 proof124 (show View H 2147516416 2273312766 from v) check124
            · have v := v.shrink e
              by_cases e : 7 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof125 (show View H 2147483776 2541715454 from v) check125
              · have v := v.shrink e
                by_cases e : 28 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof126 (show View H 2415919104 2541715326 from v) check126
                · have v := v.shrink e
                  by_cases e : 26 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof127 (show View H 2214592512 2273279870 from v) check127
                  · have v := v.shrink e
                    by_cases e : 25 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof128 (show View H 2181038080 2206171006 from v) check128
                    · have v := v.shrink e
                      exact c.by_run 33 proof129 (show View H 2147483648 2172616574 from v) check129
  · have v := v.shrink e
    by_cases e : 30 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof130 (show View H 1073741824 2147483646 from v) check130
    · have v := v.shrink e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof131 (show View H 536870912 1073741822 from v) check131
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof132 (show View H 134217728 536870910 from v) check132
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof133 (show View H 8388608 402653182 from v) check133
          · have v := v.shrink e
            exact c.by_run 33 proof134 (show View H 0 394264574 from v) check134

theorem checked11 : RootlessChecked ⟨⟨5,0,0⟩,15,0,10790185⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 30 ∈ H
    · have v := View.grow c.board v e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof135 (show View H 4026531840 4294967294 from v) check135
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof136 (show View H 3422552064 3758096382 from v) check136
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof137 (show View H 3233808384 3623878654 from v) check137
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof138 (show View H 3221274624 3615490046 from v) check138
            · have v := v.shrink e
              by_cases e : 13 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof139 (show View H 3221237760 3615457278 from v) check139
              · have v := v.shrink e
                by_cases e : 11 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof140 (show View H 3221228544 3615449086 from v) check140
                · have v := v.shrink e
                  by_cases e : 7 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof141 (show View H 3221225664 3615447038 from v) check141
                  · have v := v.shrink e
                    by_cases e : 25 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof142 (show View H 3271557120 3615446910 from v) check142
                    · have v := v.shrink e
                      exact c.by_run 33 proof143 (show View H 3221225472 3581892478 from v) check143
    · have v := v.shrink e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof144 (show View H 2852126720 3221225470 from v) check144
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof145 (show View H 2694840320 3087007742 from v) check145
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof146 (show View H 2684395520 3078619134 from v) check146
            · have v := v.shrink e
              by_cases e : 14 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof147 (show View H 2684375040 3078586366 from v) check147
              · have v := v.shrink e
                by_cases e : 11 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof148 (show View H 2684357120 3078569982 from v) check148
                · have v := v.shrink e
                  by_cases e : 7 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof149 (show View H 2684354720 3078567934 from v) check149
                  · have v := v.shrink e
                    exact c.by_run 33 proof150 (show View H 2684354560 3078567806 from v) check150
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof151 (show View H 2290614272 2684354558 from v) check151
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof152 (show View H 2281736192 2675965950 from v) check152
            · have v := v.shrink e
              by_cases e : 14 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof153 (show View H 2281718784 2675933182 from v) check153
              · have v := v.shrink e
                by_cases e : 13 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof154 (show View H 2281710080 2675916798 from v) check154
                · have v := v.shrink e
                  by_cases e : 7 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof155 (show View H 2281701512 2675908606 from v) check155
                  · have v := v.shrink e
                    exact c.by_run 33 proof156 (show View H 2281701376 2675908478 from v) check156
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof157 (show View H 2155905152 2550136830 from v) check157
            · have v := v.shrink e
              by_cases e : 14 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof158 (show View H 2155888704 2550104062 from v) check158
              · have v := v.shrink e
                by_cases e : 13 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof159 (show View H 2155880480 2550087678 from v) check159
                · have v := v.shrink e
                  by_cases e : 11 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof160 (show View H 2155874312 2550079486 from v) check160
                  · have v := v.shrink e
                    exact c.by_run 33 proof161 (show View H 2155872256 2550077438 from v) check161
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              by_cases e : 28 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof162 (show View H 2415955968 2541748222 from v) check162
              · have v := v.shrink e
                by_cases e : 26 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof163 (show View H 2214626304 2273312766 from v) check163
                · have v := v.shrink e
                  by_cases e : 25 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof164 (show View H 2181071360 2206203902 from v) check164
                  · have v := v.shrink e
                    by_cases e : 22 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof165 (show View H 2151710784 2172649470 from v) check165
                    · have v := v.shrink e
                      by_cases e : 21 ∈ H
                      · have v := View.grow c.board v e
                        exact c.by_run 33 proof166 (show View H 2149613600 2168455166 from v) check166
                      · have v := v.shrink e
                        by_cases e : 19 ∈ H
                        · have v := View.grow c.board v e
                          exact c.by_run 33 proof167 (show View H 2148040712 2166358014 from v) check167
                        · have v := v.shrink e
                          exact c.by_run 33 proof168 (show View H 2147516416 2165833726 from v) check168
            · have v := v.shrink e
              by_cases e : 14 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof169 (show View H 2147500032 2541715454 from v) check169
              · have v := v.shrink e
                by_cases e : 13 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof170 (show View H 2147491840 2541699070 from v) check170
                · have v := v.shrink e
                  by_cases e : 11 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof171 (show View H 2147485696 2541690878 from v) check171
                  · have v := v.shrink e
                    by_cases e : 7 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof172 (show View H 2147483776 2541688830 from v) check172
                    · have v := v.shrink e
                      by_cases e : 28 ∈ H
                      · have v := View.grow c.board v e
                        exact c.by_run 33 proof173 (show View H 2415919104 2541688702 from v) check173
                      · have v := v.shrink e
                        exact c.by_run 33 proof174 (show View H 2147483648 2273253246 from v) check174
  · have v := v.shrink e
    by_cases e : 30 ∈ H
    · have v := View.grow c.board v e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof175 (show View H 1879048192 2147483646 from v) check175
      · have v := v.shrink e
        exact c.by_run 33 proof176 (show View H 1073741824 1610612734 from v) check176
    · have v := v.shrink e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof177 (show View H 536870912 1073741822 from v) check177
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof178 (show View H 134217728 536870910 from v) check178
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof179 (show View H 8388608 402653182 from v) check179
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof180 (show View H 32768 394264574 from v) check180
            · have v := v.shrink e
              exact c.by_run 33 proof181 (show View H 0 394231806 from v) check181

theorem checked12 : RootlessChecked ⟨⟨5,0,0⟩,31,0,8659208⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 30 ∈ H
    · have v := View.grow c.board v e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof182 (show View H 4026531840 4294967294 from v) check182
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof183 (show View H 3422552064 3758096382 from v) check183
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof184 (show View H 3233808384 3623878654 from v) check184
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof185 (show View H 3221274624 3615490046 from v) check185
            · have v := v.shrink e
              by_cases e : 25 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof186 (show View H 3271557120 3615457278 from v) check186
              · have v := v.shrink e
                by_cases e : 21 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof187 (show View H 3224371200 3581902846 from v) check187
                · have v := v.shrink e
                  by_cases e : 19 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof188 (show View H 3222011904 3579805694 from v) check188
                  · have v := v.shrink e
                    by_cases e : 13 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof189 (show View H 3221237760 3579281406 from v) check189
                    · have v := v.shrink e
                      by_cases e : 11 ∈ H
                      · have v := View.grow c.board v e
                        exact c.by_run 33 proof190 (show View H 3221228544 3579273214 from v) check190
                      · have v := v.shrink e
                        by_cases e : 7 ∈ H
                        · have v := View.grow c.board v e
                          exact c.by_run 33 proof191 (show View H 3221225664 3579271166 from v) check191
                        · have v := v.shrink e
                          exact c.by_run 33 proof192 (show View H 3221225472 3579271038 from v) check192
    · have v := v.shrink e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof193 (show View H 2852126720 3221225470 from v) check193
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof194 (show View H 2694840320 3087007742 from v) check194
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof195 (show View H 2684395520 3078619134 from v) check195
            · have v := v.shrink e
              by_cases e : 26 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof196 (show View H 2768240640 3078586366 from v) check196
              · have v := v.shrink e
                by_cases e : 22 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof197 (show View H 2689597440 3011477502 from v) check197
                · have v := v.shrink e
                  by_cases e : 19 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof198 (show View H 2685009920 3007283198 from v) check198
                  · have v := v.shrink e
                    by_cases e : 14 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof199 (show View H 2684375040 3006758910 from v) check199
                    · have v := v.shrink e
                      by_cases e : 11 ∈ H
                      · have v := View.grow c.board v e
                        exact c.by_run 33 proof200 (show View H 2684357120 3006742526 from v) check200
                      · have v := v.shrink e
                        by_cases e : 7 ∈ H
                        · have v := View.grow c.board v e
                          exact c.by_run 33 proof201 (show View H 2684354720 3006740478 from v) check201
                        · have v := v.shrink e
                          exact c.by_run 33 proof202 (show View H 2684354560 3006740350 from v) check202
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof203 (show View H 2290614272 2684354558 from v) check203
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof204 (show View H 2281736192 2675965950 from v) check204
            · have v := v.shrink e
              by_cases e : 28 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof205 (show View H 2566914048 2675933182 from v) check205
              · have v := v.shrink e
                by_cases e : 22 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof206 (show View H 2286157824 2407497726 from v) check206
                · have v := v.shrink e
                  by_cases e : 21 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof207 (show View H 2283929600 2403303422 from v) check207
                  · have v := v.shrink e
                    by_cases e : 14 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof208 (show View H 2281718784 2401206270 from v) check208
                    · have v := v.shrink e
                      by_cases e : 13 ∈ H
                      · have v := View.grow c.board v e
                        exact c.by_run 33 proof209 (show View H 2281710080 2401189886 from v) check209
                      · have v := v.shrink e
                        by_cases e : 7 ∈ H
                        · have v := View.grow c.board v e
                          exact c.by_run 33 proof210 (show View H 2281701512 2401181694 from v) check210
                        · have v := v.shrink e
                          exact c.by_run 33 proof211 (show View H 2281701376 2401181566 from v) check211
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof212 (show View H 2155905152 2550136830 from v) check212
            · have v := v.shrink e
              by_cases e : 28 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof213 (show View H 2425356288 2550104062 from v) check213
              · have v := v.shrink e
                by_cases e : 26 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof214 (show View H 2223243264 2281668606 from v) check214
                · have v := v.shrink e
                  by_cases e : 25 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof215 (show View H 2189557760 2214559742 from v) check215
                  · have v := v.shrink e
                    by_cases e : 14 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof216 (show View H 2155888704 2181005310 from v) check216
                    · have v := v.shrink e
                      by_cases e : 13 ∈ H
                      · have v := View.grow c.board v e
                        exact c.by_run 33 proof217 (show View H 2155880480 2180988926 from v) check217
                      · have v := v.shrink e
                        by_cases e : 11 ∈ H
                        · have v := View.grow c.board v e
                          exact c.by_run 33 proof218 (show View H 2155874312 2180980734 from v) check218
                        · have v := v.shrink e
                          exact c.by_run 33 proof219 (show View H 2155872256 2180978686 from v) check219
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              by_cases e : 28 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof220 (show View H 2415955968 2541748222 from v) check220
              · have v := v.shrink e
                by_cases e : 26 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof221 (show View H 2214626304 2273312766 from v) check221
                · have v := v.shrink e
                  by_cases e : 25 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof222 (show View H 2181071360 2206203902 from v) check222
                  · have v := v.shrink e
                    by_cases e : 22 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof223 (show View H 2151710784 2172649470 from v) check223
                    · have v := v.shrink e
                      by_cases e : 21 ∈ H
                      · have v := View.grow c.board v e
                        exact c.by_run 33 proof224 (show View H 2149613600 2168455166 from v) check224
                      · have v := v.shrink e
                        by_cases e : 19 ∈ H
                        · have v := View.grow c.board v e
                          exact c.by_run 33 proof225 (show View H 2148040712 2166358014 from v) check225
                        · have v := v.shrink e
                          exact c.by_run 33 proof226 (show View H 2147516416 2165833726 from v) check226
            · have v := v.shrink e
              by_cases e : 28 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof227 (show View H 2415919104 2541715454 from v) check227
              · have v := v.shrink e
                by_cases e : 26 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof228 (show View H 2214592512 2273279998 from v) check228
                · have v := v.shrink e
                  by_cases e : 25 ∈ H
                  · have v := View.grow c.board v e
                    exact c.by_run 33 proof229 (show View H 2181038080 2206171134 from v) check229
                  · have v := v.shrink e
                    by_cases e : 22 ∈ H
                    · have v := View.grow c.board v e
                      exact c.by_run 33 proof230 (show View H 2151677952 2172616702 from v) check230
                    · have v := v.shrink e
                      by_cases e : 21 ∈ H
                      · have v := View.grow c.board v e
                        exact c.by_run 33 proof231 (show View H 2149580800 2168422398 from v) check231
                      · have v := v.shrink e
                        by_cases e : 19 ∈ H
                        · have v := View.grow c.board v e
                          exact c.by_run 33 proof232 (show View H 2148007936 2166325246 from v) check232
                        · have v := v.shrink e
                          exact c.by_run 33 proof233 (show View H 2147483648 2165800958 from v) check233
  · have v := v.shrink e
    by_cases e : 30 ∈ H
    · have v := View.grow c.board v e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof234 (show View H 1879048192 2147483646 from v) check234
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof235 (show View H 1275068416 1610612734 from v) check235
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof236 (show View H 1086324736 1476395006 from v) check236
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof237 (show View H 1073790976 1468006398 from v) check237
            · have v := v.shrink e
              exact c.by_run 33 proof238 (show View H 1073741824 1467973630 from v) check238
    · have v := v.shrink e
      by_cases e : 29 ∈ H
      · have v := View.grow c.board v e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof239 (show View H 704643072 1073741822 from v) check239
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof240 (show View H 547356672 939524094 from v) check240
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof241 (show View H 536911872 931135486 from v) check241
            · have v := v.shrink e
              exact c.by_run 33 proof242 (show View H 536870912 931102718 from v) check242
      · have v := v.shrink e
        by_cases e : 27 ∈ H
        · have v := View.grow c.board v e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof243 (show View H 143130624 536870910 from v) check243
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof244 (show View H 134252544 528482302 from v) check244
            · have v := v.shrink e
              exact c.by_run 33 proof245 (show View H 134217728 528449534 from v) check245
        · have v := v.shrink e
          by_cases e : 23 ∈ H
          · have v := View.grow c.board v e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof246 (show View H 8421504 402653182 from v) check246
            · have v := v.shrink e
              exact c.by_run 33 proof247 (show View H 8388608 402620414 from v) check247
          · have v := v.shrink e
            by_cases e : 15 ∈ H
            · have v := View.grow c.board v e
              exact c.by_run 33 proof248 (show View H 32768 394264574 from v) check248
            · have v := v.shrink e
              by_cases e : 28 ∈ H
              · have v := View.grow c.board v e
                exact c.by_run 33 proof249 (show View H 268435456 394231806 from v) check249
              · have v := v.shrink e
                by_cases e : 26 ∈ H
                · have v := View.grow c.board v e
                  exact c.by_run 33 proof250 (show View H 67108864 125796350 from v) check250
                · have v := v.shrink e
                  exact c.by_run 33 proof251 (show View H 0 58687486 from v) check251

theorem checked13 : RootlessChecked ⟨⟨5,1,1⟩,0,0,9741888⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 27 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof252 (show View H 2281701376 3149642682 from v) check252
    · have v := v.shrink e
      by_cases e : 23 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof253 (show View H 2155872256 3015424954 from v) check253
      · have v := v.shrink e
        by_cases e : 15 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof254 (show View H 2147516416 3007036346 from v) check254
        · have v := v.shrink e
          exact c.by_run 33 proof255 (show View H 2147483648 3007003578 from v) check255
  · have v := v.shrink e
    exact c.by_run 33 proof256 (show View H 0 1002159034 from v) check256

theorem checked14 : RootlessChecked ⟨⟨5,1,1⟩,4,0,8661568⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 27 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof257 (show View H 2281701376 3149642682 from v) check257
    · have v := v.shrink e
      by_cases e : 23 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof258 (show View H 2155872256 3015424954 from v) check258
      · have v := v.shrink e
        exact c.by_run 33 proof259 (show View H 2147483648 3007036346 from v) check259
  · have v := v.shrink e
    exact c.by_run 33 proof260 (show View H 0 1002159034 from v) check260

theorem checked15 : RootlessChecked ⟨⟨5,1,1⟩,12,0,4499008⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 15 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof261 (show View H 2147516416 3149642682 from v) check261
    · have v := v.shrink e
      by_cases e : 27 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof262 (show View H 2281701376 3149609914 from v) check262
      · have v := v.shrink e
        exact c.by_run 33 proof263 (show View H 2147483648 3015392186 from v) check263
  · have v := v.shrink e
    exact c.by_run 33 proof264 (show View H 0 1002159034 from v) check264

theorem checked16 : RootlessChecked ⟨⟨5,1,1⟩,28,0,8659328⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 27 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof265 (show View H 2281701376 3149642682 from v) check265
    · have v := v.shrink e
      by_cases e : 23 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof266 (show View H 2155872256 3015424954 from v) check266
      · have v := v.shrink e
        by_cases e : 15 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof267 (show View H 2147516416 3007036346 from v) check267
        · have v := v.shrink e
          by_cases e : 28 ∈ H
          · have v := View.grow c.board v e
            exact c.by_run 33 proof268 (show View H 2415919104 3007003578 from v) check268
          · have v := v.shrink e
            exact c.by_run 33 proof269 (show View H 2147483648 2738568122 from v) check269
  · have v := v.shrink e
    exact c.by_run 33 proof270 (show View H 0 1002159034 from v) check270

theorem checked17 : RootlessChecked ⟨⟨5,1,1⟩,2,0,9741888⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 27 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof271 (show View H 2281701376 3149642682 from v) check271
    · have v := v.shrink e
      by_cases e : 23 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof272 (show View H 2155872256 3015424954 from v) check272
      · have v := v.shrink e
        by_cases e : 15 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof273 (show View H 2147516416 3007036346 from v) check273
        · have v := v.shrink e
          exact c.by_run 33 proof274 (show View H 2147483648 3007003578 from v) check274
  · have v := v.shrink e
    exact c.by_run 33 proof275 (show View H 0 1002159034 from v) check275

theorem checked18 : RootlessChecked ⟨⟨5,1,1⟩,6,0,8661568⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 27 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof276 (show View H 2281701376 3149642682 from v) check276
    · have v := v.shrink e
      by_cases e : 23 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof277 (show View H 2155872256 3015424954 from v) check277
      · have v := v.shrink e
        by_cases e : 15 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof278 (show View H 2147516416 3007036346 from v) check278
        · have v := v.shrink e
          exact c.by_run 33 proof279 (show View H 2147483648 3007003578 from v) check279
  · have v := v.shrink e
    exact c.by_run 33 proof280 (show View H 0 1002159034 from v) check280

theorem checked19 : RootlessChecked ⟨⟨5,1,1⟩,14,0,10756736⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 15 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof281 (show View H 2147516416 3149642682 from v) check281
    · have v := v.shrink e
      by_cases e : 27 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof282 (show View H 2281701376 3149609914 from v) check282
      · have v := v.shrink e
        by_cases e : 23 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof283 (show View H 2155872256 3015392186 from v) check283
        · have v := v.shrink e
          exact c.by_run 33 proof284 (show View H 2147483648 3007003578 from v) check284
  · have v := v.shrink e
    exact c.by_run 33 proof285 (show View H 0 1002159034 from v) check285

theorem checked20 : RootlessChecked ⟨⟨5,1,1⟩,30,0,6494752⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  by_cases e : 31 ∈ H
  · have v := View.grow c.board v e
    by_cases e : 27 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof286 (show View H 2281701376 3149642682 from v) check286
    · have v := v.shrink e
      by_cases e : 23 ∈ H
      · have v := View.grow c.board v e
        exact c.by_run 33 proof287 (show View H 2155872256 3015424954 from v) check287
      · have v := v.shrink e
        by_cases e : 15 ∈ H
        · have v := View.grow c.board v e
          exact c.by_run 33 proof288 (show View H 2147516416 3007036346 from v) check288
        · have v := v.shrink e
          exact c.by_run 33 proof289 (show View H 2147483648 3007003578 from v) check289
  · have v := v.shrink e
    by_cases e : 27 ∈ H
    · have v := View.grow c.board v e
      exact c.by_run 33 proof290 (show View H 134217728 1002159034 from v) check290
    · have v := v.shrink e
      exact c.by_run 33 proof291 (show View H 0 867941306 from v) check291

theorem checked21 : RootlessChecked ⟨⟨5,2,1⟩,28,0,5431296⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  exact c.by_run 33 proof292 (show View H 0 2408550286 from v) check292

theorem checked22 : RootlessChecked ⟨⟨5,2,2⟩,28,0,1521664⟩ := by
  intro H Q c
  have v := c.board.initial c.adm
  exact c.by_run 33 proof293 (show View H 0 2360315054 from v) check293
end FranklSquare.Num
#print axioms FranklSquare.Num.checked22
