import SquareWidth

/-! # The panel load bounds all three types of charges -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.low_price (hp : p ∉ P) :
    charge A w t p ≤ (Inputs A p t).card * price G P p := by
  by_cases e : (Inputs A p t).Nonempty
  · obtain ⟨s,hs⟩ := e
    obtain ⟨hb,hp'⟩ := input_sender (act_of_point d.atop (mem_filter.mp hs).2.2.2.1) hs
    refine (d.flow.minor t d.atop _ hb p hp' hp).trans ?_
    have hle : ((min (Inputs A p t).card
        (Minor.cap 4 (senders A t (Lost A t p)).card) : ℕ) : ℚ) ≤ (Inputs A p t).card := by
      exact_mod_cast min_le_left _ _
    split
    · linarith only [mul_le_mul_of_nonneg_left hle (price_nonneg G P p)]
    exact le_of_eq (by ring)
  rw [charge,not_nonempty_iff_eq_empty.mp e,sum_empty,card_empty,Nat.cast_zero,zero_mul]

lemma Cell.short_price (sh : Short G P p) :
    ∃ z ∈ G, (z ∩ P).card = 3 ∧
      charge A w t p = (Inputs A p t).card * 1560 + (Minor.rows A p t z).card * (960:ℚ) := by
  obtain ⟨z,gz,cz,we⟩ := d.flow.short p sh
  refine ⟨z,gz,cz,?_⟩
  simp only [charge,we,sum_add_distrib,sum_const,nsmul_eq_mul,Minor.rows]
  rw [←sum_filter,sum_const,nsmul_eq_mul]

variable {k : ℕ}
variable (r : Rooted A G x t v f k)
include r

lemma Cell.load (px : p ∈ x) (b : Bool) :
    charge A w t p ≤ (Proper (rows A x t) x).card *
      ((panel v f x (rows A x t) k).loadAt b (f p) : ℚ) +
      (panel v f x (rows A x t) k).saveAt b (f p) := by
  by_cases ne : (Inputs A p t).Nonempty
  · have hh := (row_degree d.base d.gx px d.ht).symm.trans (root_count d.valid r.ny r.nr)
    have pr : p ∈ roots x (rows A x t) := by
      by_contra e
      rw [if_neg e] at hh
      exact ne.card_pos.ne' hh
    rw [if_pos pr] at hh
    have rr : (panel v f x (rows A x t) k).r.testBit (f p) = true :=
      (d.m.lab.inj.at_point FranklFive.M.roots_sub px).mpr pr
    have vv : (panel v f x (rows A x t) k).v = v := rfl
    simp only [Panel.loadAt,Panel.saveAt,rr,if_true,Bool.and_eq_true,true_and,d.m.fast px,
      Panel.rateAt,vv,d.m.low px,←hh]
    by_cases hp : p ∈ P
    · rw [if_neg (not_not.mpr hp)]
      by_cases sh : Short G P p
      · obtain ⟨z,gz,cz,we⟩ := d.short_price sh
        rw [we]
        have full : ((Minor.rows A p t z).card : ℚ) ≤ (Inputs A p t).card := by
          exact_mod_cast (show (Minor.rows A p t z).card ≤ (Inputs A p t).card from card_filter_le _ _)
        have tight : ((Minor.rows A p t z).card : ℚ) ≤ (panel v f x (rows A x t) k).cap := by
          exact_mod_cast d.cap r pr gz cz
        cases b <;> norm_num [sh] <;> linarith only [full,tight]
      rw [charge]
      simp [d.flow.high p hp sh,sh]
    have ns : ¬Short G P p := fun e => hp e.1
    simp only [if_pos hp,ns,and_false,if_false,add_zero,d.m.price_eq px,Nat.cast_zero]
    exact d.low_price hp
  rw [charge,not_nonempty_iff_eq_empty.mp ne,sum_empty]
  positivity

end
end FranklSquare
#print axioms FranklSquare.Cell.load

