import FiveFrame
import FivePoint
import FiveRootShare

/-! # Charges and payments at a rooted leaf -/

namespace FranklFive.M
open Finset FranklFour
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {x U D y : Finset n} {Y : Finset (Finset n)}
  {h : n → n} {f : n → ℕ} {s : Shape} {p : n} {c l u : ℕ} {narrow : Bool}

lemma Label.rate_eq (lab : Label s x U h f) (v : Valid x Y U D h) (px : p ∈ x) :
    ((frame s f x Y D c).rateAt (f p) : ℚ) = 30 * rate U D p := by
  simp only [Frame.rateAt,frame,rate,lab.inj.at_point (v.priv.trans v.sub) px,lab.sub _ px]
  split_ifs <;> norm_num

lemma Label.weight_eq (lab : Label s x U h f) (v : Valid x Y U D h) (px : p ∈ x) :
    ((frame s f x Y D c).weightAt (f p) : ℚ) =
      if p ∈ roots x Y then 30 * rate U D p else 0 := by
  rw [Frame.weightAt,Nat.cast_ite,lab.rate_eq v px]
  simp only [frame,lab.inj.at_point roots_sub px,Nat.cast_zero]

lemma Label.out_eq (lab : Label s x U h f) (v : Valid x Y U D h) (px : p ∈ x)
    (ny : (Rest Y).Nonempty) (nr : (roots x Y).Nonempty) :
    ((frame s f x Y D c).outAt (f p) : ℚ) =
      60 * (if p ∈ lost x Y ∧ {p} ∉ Y then rate U D p else 0) := by
  rw [Frame.outAt,Nat.cast_ite,Nat.cast_mul,lab.rate_eq v px]
  simp only [frame,Bool.and_eq_true,lab.inj.at_point lost_sub px,bne_iff_ne,ne_eq,
    lab.bit_row px roots_sub,←root_top_iff v ny nr]
  split <;> push_cast <;> ring

lemma Label.unit_eq (lab : Label s x U h f) (v : Valid x Y U D h) (px : p ∈ x)
    (ny : (Rest Y).Nonempty) (nr : (roots x Y).Nonempty) :
    ((frame s f x Y D c).unitAt (f p) : ℚ) = 60 * toll U p * vtop Y p := by
  simp only [Frame.unitAt,frame,lab.bit_row px roots_sub,←root_top_iff v ny nr,
    Nat.cast_ite,lab.edge_toll px,vtop]
  split <;> simp

lemma Label.core_eq (lab : Label s x U h f) (v : Valid x Y U D h)
    (ny : (Rest Y).Nonempty) (nr : (roots x Y).Nonempty) :
    ((Proper Y x).card : ℚ) + (frame s f x Y D c).core = (Rest Y).card := by
  simp only [Frame.core,frame,lab.count roots_sub]
  exact_mod_cast proper_size v ny nr

lemma second_le (x : Finset n) (Y : Finset (Finset n)) (narrow : Bool)
    (full : narrow = true → (lost x Y).card = 5) :
    (second x Y : ℚ) ≤ if narrow then (Minor.cap 4 (roots x Y).card : ℚ)
      else (Proper Y x).card := by
  cases narrow
  · simp only [second,Bool.false_eq_true,if_false]
    split
    · exact_mod_cast min_le_left _ _
    exact le_rfl
  rw [second,if_pos (full rfl),if_pos rfl]
  exact_mod_cast min_le_right _ _

lemma Label.ask_le (lab : Label s x U h f) (v : Valid x Y U D h) (px : p ∈ x)
    (full : narrow = true → (lost x Y).card = 5) :
    60 * ask x Y U D p ≤ ((Proper Y x).card : ℚ) * (frame s f x Y D c).loadAt narrow (f p) +
      (frame s f x Y D c).saveAt narrow (f p) := by
  simp only [Frame.loadAt,Frame.saveAt,Frame.spareAt,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ite,lab.weight_eq v px,Nat.cast_zero]
  simp only [frame,←lab.sub _ px,lab.count roots_sub,ask]
  by_cases pr : p ∈ roots x Y
  · simp only [if_pos pr]
    by_cases pu : p ∈ U
    · have hr : (0 : ℚ) ≤ rate U D p := by unfold rate; split_ifs <;> norm_num
      have hh := mul_le_mul_of_nonneg_left (second_le x Y narrow full) hr
      cases narrow <;> simp only [pu,if_pos,Bool.false_eq_true,if_false] at hh ⊢ <;>
        linarith only [hh]
    simp [pu,rate]
    ring_nf
    exact le_rfl
  simp [pr]

lemma Label.alpha_eq (lab : Label s x U h f) (px : p ∈ x) :
    (60 : ℚ) * (c : ℚ) * alpha x U D h p =
      (frame s f x Y D c).scalar * (s.cost (f p) : ℚ) := by
  by_cases e : D = ∅
  · subst D
    simp [frame,Frame.scalar,lab.role_alpha px]
    ring
  have nz := code_ne (nonempty_iff_ne_empty.mpr e) f
  simp [frame,Frame.scalar,nz,alpha,e]

lemma Label.root_spread (lab : Label s x U h f) (v : Valid x Y U D h) (px : p ∈ x) :
    (60 : ℚ) * c * alpha x U D h p * spread Y p =
      (∑ y ∈ Rest Y, 2 * ((frame s f x Y D c).scalar : ℚ) *
        if (code f y).testBit (f p) then (s.cost (f p) : ℚ) else 0) -
      (∑ _ ∈ Rest Y, ((frame s f x Y D c).scalar : ℚ) * s.cost (f p)) -
        (frame s f x Y D c).scalar * (s.cost (f p) : ℚ) := by
  have e := lab.spread_eq v px
  rw [←lab.role_alpha px,←mul_sum] at e
  rw [lab.alpha_eq (Y:=Y) px,←mul_sum,←mul_sum]
  linear_combination -((frame s f x Y D c).scalar : ℚ) * e

end
end FranklFive.M
#print axioms FranklFive.M.Label.root_spread
