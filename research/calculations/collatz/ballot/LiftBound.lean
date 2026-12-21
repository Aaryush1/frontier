import Correction

/-!
# Keeping a fixed proportion of the positive words

The lift error divided by the odd multiplier is the additive correction
in the input coordinate. It is bounded by the sum of inverse prefix slopes.
-/
open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

lemma loss_eq (t n : ℕ) :
    loss (position t n) = (2:ℝ)^t / 3^(odds t n) := by
  have hp : log 3 * p = log 2 := by
    rw [p,mul_div_cancel₀ _ (log_pos (by norm_num : (1:ℝ)<3)).ne']
  rw [loss,position,show -log 3 * ((odds t n:ℝ) - p*t)
      = t*log 2 - odds t n * log 3 by linear_combination (t:ℝ) * hp,
    exp_sub,exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]

lemma loss_low {t n : ℕ} (h : 0 < position t n) : 2^t < 3^(odds t n) := by
  have hv : loss (position t n) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos
      (neg_neg_of_pos (log_pos (by norm_num : (1:ℝ)<3))) h)
  rw [loss_eq,div_lt_one (by positivity)] at hv
  exact_mod_cast hv

lemma slope_nonzero {m y : ℕ} (hm : 0 < m) (h : stays m y) : 0 < y := by
  by_contra! he
  have hh := h 1 (by decide) hm
  have hx : y=0 := by omega
  rw [hx,odds_succ 0,if_pos (by simp),odds_zero] at hh
  norm_num at hh
  linarith [p_pos]

lemma stays.grows {m y : ℕ} (h : stays m y) (i : ℕ) (hi : 0 < i) (hm : i ≤ m) :
    y < T^[i] y := by
  have hp : 0 < position i y := sub_pos.mpr (h i hi hm)
  have hh := Nat.mul_lt_mul_of_pos_right (loss_low hp) (slope_nonzero (hi.trans_le hm) h)
  exact Nat.lt_of_mul_lt_mul_left (hh.trans_le (lower i y))

lemma error_le (t y : ℕ) :
    (liftError t y:ℝ) / 3^(odds t y) ≤ ∑ i ∈ range t, loss (position i y) := by
  induction t with
  | zero => simp [liftError]
  | succ t ih =>
    rw [sum_range_succ,loss_eq,odds_last]
    split
    · rename_i he
      rw [extend_even_error he,add_zero]
      exact le_add_of_le_of_nonneg ih (by positivity)
    rename_i he
    rw [extend_odd_error he,pow_succ]
    push_cast
    apply le_trans _ (add_le_add_left ih _)
    field_simp
    linarith [show (0:ℝ) ≤ 2^t by positivity]

def light (m : ℕ) :=
  (exactStays m (target m)).filter fun y ↦ penaltySum m y ≤ 800*totalPrice

lemma sum_bound {m : ℕ} (hm : 2 ≤ m) :
    (∑ y ∈ exactStays m (target m), penaltySum m y) ≤
      400*totalPrice*(exactStays m (target m)).card := by
  have hv := average m (target m)
  have hw := weight_pos (3/2) m
  have hr := R_pos
  have ht := totalPrice_pos
  rw [←div_eq_mul_inv,div_le_iff₀ (by positivity),decay] at hv
  apply hv.trans
  apply (mul_le_mul_of_nonneg_left (positive_many hm) (by positivity :
    0 ≤ totalPrice * (weight (3/2) m)⁻¹)).trans_eq
  field_simp

lemma light_half {m : ℕ} (hm : 2 ≤ m) :
    (exactStays m (target m)).card ≤ 2*(light m).card := by
  let A := exactStays m (target m)
  have hs : light m ⊆ A := filter_subset _ _
  have ho : ((A \ light m).card:ℝ) * (800*totalPrice) ≤ ∑ y ∈ A, penaltySum m y := by
    rw [←nsmul_eq_mul,←sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show A \ light m ⊆ A from sdiff_subset)
      (fun y _ _ ↦ penalty_nonneg m y))
    apply sum_le_sum
    intro y hy
    exact le_of_not_ge fun h ↦ (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h⟩)
  have ha : ((A \ light m).card:ℝ) * 2 ≤ A.card := by
    apply le_of_mul_le_mul_left _ totalPrice_pos
    change _ ≤ totalPrice * ((exactStays m (target m)).card:ℝ)
    unfold A at ho
    linarith [sum_bound hm]
  have hb : (A \ light m).card * 2 ≤ A.card := by exact_mod_cast ha
  change A.card ≤ _
  have := card_sdiff_add_card_eq_card hs
  omega

lemma light_bound {m : ℕ} (hm : 2 ≤ m) :
    R^m ≤ 800 * weight (3/2) m * (light m).card := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (light_half hm)
  push_cast at hh
  have hw := weight_pos (3/2) m
  linarith [positive_many hm,mul_le_mul_of_nonneg_left hh hw.le]

def diameter := ⌊800*totalPrice⌋₊ + 1

lemma light_error {m y : ℕ} (hy : y ∈ light m) :
    liftError m y < 3^(odds m y)*diameter := by
  have hh := (mem_filter.mp hy).2
  rw [penaltySum,sum_range_succ] at hh
  have hs : 0 ≤ loss (position m y) := (exp_pos _).le
  have ht : (liftError m y:ℝ) / 3^(odds m y) < diameter := by
    rw [diameter,Nat.cast_add,Nat.cast_one]
    linarith [error_le m y,Nat.lt_floor_add_one (800*totalPrice)]
  rw [div_lt_iff₀ (by positivity),mul_comm] at ht
  exact_mod_cast ht

end
end CollatzVisits.Critical.Edge.Ballot
