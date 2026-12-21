import QuarticDef

/-!
# Numerical price bounds on blocks without light points

Temporarily count every subordinate as 3/5, including a point of actual
price zero. The unused part of a sender's capacity will cover that
difference. With one sender we also pay for its potentially absent lock.
-/

namespace FranklFour
open Finset
noncomputable section
open scoped Classical

lemma subCap_pos {a b : ℕ} (hb : 2 ≤ b) : 1 ≤ subCap b a := by
  unfold subCap
  split_ifs <;> try decide
  · have h : 2^1 ≤ (2:ℕ)^(b-1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact Nat.succ_le_of_lt (by positivity)

def highAll (b a d r : ℕ) : ℚ :=
  highCap b a d r + (if a = 1 then 1 else 0)

def subAll (b a : ℕ) : ℚ :=
  3/5 * subCap b a + (if a = 1 then 3/5 else 0)

lemma total_majorant {b a d r : ℕ} (lo : 2 ≤ b) (hi : b ≤ 4) (apos : 0 < a)
    (rd : r ≤ d) (dd : d ≤ 1) :
    ((a:ℚ) - r)*highAll b a d r + (r:ℚ)*subAll b a ≤ (b:ℚ) - 2/5*d := by
  by_cases ha : a = 1
  · subst a
    by_cases hr : r = 0
    · rw [hr]
      norm_num [highAll,highCap]
      linarith
    have hr' : r = 1 := by omega
    have hd' : d = 1 := by omega
    rw [hr',hd']
    interval_cases b <;> norm_num [highAll,subAll,highCap,subCap]
  have hlt : r < a := by omega
  have hn : (a:ℚ) - r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  simp only [highAll,subAll,highCap,if_neg ha,add_zero,mul_div_cancel₀ _ hn]
  linarith

lemma sub_majorant {b a : ℕ} {v c k : ℚ} (hb : 2 ≤ b)
    (hv : 0 ≤ v) (hu : v ≤ 3/5) (hc : c ≤ v * min k (subCap b a : ℚ)) :
    c + (3/5 - v) + (if a=1 then v else 0) ≤ subAll b a := by
  have h := hc.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hv)
  have h₁ : (1:ℚ) ≤ subCap b a := by exact_mod_cast subCap_pos (a:=a) hb
  have h₂ := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h₁)
  unfold subAll
  split_ifs <;> nlinarith

variable {n : Type*} [DecidableEq n]

def face (P : Finset n) (p : n) : ℚ := if p ∈ P then 1 else 3/5

lemma sum_split_price (Z P : Finset n) (high low : ℚ) :
    (∑ p ∈ Z, if p ∈ P then high else low) =
      ((Z.card:ℚ) - (Z \ P).card)*high + ((Z \ P).card:ℚ)*low := by
  have he : ((Z ∩ P).card : ℚ) + (Z \ P).card = Z.card := by
    exact_mod_cast card_inter_add_card_sdiff Z P
  rw [sum_ite,filter_mem_eq_inter,←sdiff_eq_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,←he]
  ring

lemma sum_face (B P : Finset n) :
    (∑ p ∈ B, face P p) = (B.card:ℚ) - 2/5*(B \ P).card := by
  unfold face
  rw [sum_split_price]
  ring

lemma point_nonneg (G : Finset (Finset n)) (P : Finset n) (p : n) :
    0 ≤ weight G P p := by
  unfold weight
  split_ifs <;> norm_num

lemma positive_repr (G : Finset (Finset n)) {P : Finset n} {p : n} (hp : p ∈ P) :
    0 < weight G P p := by
  rw [weight,if_pos hp]
  split <;> norm_num

end
end FranklFour
