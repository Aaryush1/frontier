import Deadline

/-!
# Bounds with a fixed number of passes

An interval of 2^m starts is advanced through r blocks of m shortcut steps.
The exponent in its endpoint bound approaches the entropy exponent
geometrically in r, with a single constant for all r and m.
-/

open Finset Real CollatzConjecture
open scoped Classical
namespace CollatzVisits.Critical.Edge.Synchronous
noncomputable section

def scale (m : ℕ) := base^m * weight (3/2) m
def levelIndex (m : ℕ) := logb 2 (scale m) / 48

lemma scale_ge (m : ℕ) : 1 ≤ scale m := by
  apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ base_gt.le)
  unfold weight
  exact one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (by norm_num)

lemma scale_pos (m : ℕ) : 0 < scale m := lt_of_lt_of_le zero_lt_one (scale_ge m)

lemma index_nonneg (m : ℕ) : 0 ≤ levelIndex m :=
  div_nonneg (logb_nonneg (by norm_num) (scale_ge m)) (by norm_num)

lemma index_eq (m : ℕ) : (2:ℝ)^(48*levelIndex m) = scale m := by
  rw [levelIndex,mul_div_cancel₀ _ (by norm_num : (48:ℝ) ≠ 0)]
  exact rpow_logb (by norm_num) (by norm_num) (scale_pos m)

lemma initial_scale (M : ℕ) : stage M 0 (⌊levelIndex M⌋₊+11) := by
  intro m hm S hc _
  have hr := R_pos
  have hh : (S.card:ℝ) ≤ 2^m := by exact_mod_cast close_card hc
  have hu : scale m ≤ scale M :=
    mul_le_mul (pow_le_pow_right₀ base_gt.le hm)
      (weight_mono (by norm_num) hm) (weight_pos _ _).le (pow_pos base_pos _).le
  have he : rate m * (2:ℝ)^m = scale m := by
    rw [rate,scale,base,div_pow]
    ring
  have ha : 1 ≤ localAllowance := by unfold localAllowance; linarith [bridgePrice_pos]
  apply (mul_le_mul_of_nonneg_left hh (rate_pos _).le).trans
  rw [he]
  apply hu.trans
  apply le_trans _ (le_mul_of_one_le_right (by positivity) ha)
  rw [←index_eq M,←Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [Nat.lt_floor_add_one (levelIndex M)]

lemma budget_bound (m r : ℕ) :
    budget (⌊ratio^r * levelIndex m⌋₊+11) ≤ budget 11 * (scale m)^(ratio^r) := by
  have hx := Nat.floor_le (mul_nonneg (pow_pos ratio_pos r).le (index_nonneg m))
  rw [budget,budget,mul_right_comm ((2:ℝ)^(48*11))]
  apply mul_le_mul_of_nonneg_right _ localAllowance_pos.le
  rw [←index_eq m,←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_natCast,
    ←Real.rpow_natCast 2 (48*11),←Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

def powerAt (r : ℕ) := exponent + (1-exponent)*ratio^r

lemma scale_identity (m r : ℕ) :
    (scale m)^(ratio^r) * R^m / weight (3/2) m =
    (2:ℝ)^((m:ℝ)*powerAt r) / ((m:ℝ)+8)^((3/2)*(1-ratio^r)) := by
  have hw := weight_pos (3/2) m
  have hbase := base_pos
  rw [scale,mul_rpow (by positivity) hw.le,powerAt,weight,base_exp,←entropy_power]
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ←Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ←Real.rpow_mul (by positivity : (0:ℝ) ≤ m+8),mul_right_comm,
    ←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  rw [show (1-exponent)*m*ratio^r + exponent*m = (m:ℝ)*(exponent+(1-exponent)*ratio^r) by ring,
    show (3/2:ℝ)*(1-ratio^r) = 3/2 - 3/2*ratio^r by ring,rpow_sub (by positivity)]
  field_simp

variable {m d r : ℕ} {S : Finset ℕ} {α : Type*} [DecidableEq α]

theorem interpolated (hc : close m S) {f : ℕ → α}
    (hf : ∀ x y, endpoint (r*m) x = endpoint (r*m) y → f x = f y) :
    ((S.image f).card:ℝ) ≤ budget 11 *
      ((2:ℝ)^((m:ℝ)*powerAt r) / ((m:ℝ)+8)^((3/2)*(1-ratio^r))) := by
  have hh := (stage.iterate (index_nonneg m) (initial_scale m) r).compress le_rfl hc hf
  rw [←scale_identity,←mul_div_assoc,le_div_iff₀ (weight_pos _ _),←mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_right (budget_bound _ _) (pow_pos R_pos _).le)

theorem linear_short (hc : close m S) (hd : r*m ≤ d) :
    ((S.image (endpoint d)).card:ℝ) ≤ budget 11 *
      ((2:ℝ)^((m:ℝ)*powerAt r) / ((m:ℝ)+8)^((3/2)*(1-ratio^r))) :=
  interpolated hc (fun _ _ h ↦ append_same h hd)

theorem linear_ordinary (hc : close m S) (hd : 2*(r*m) ≤ d) :
    ((S.image (collatzStep^[d])).card:ℝ) ≤ budget 11 *
      ((2:ℝ)^((m:ℝ)*powerAt r) / ((m:ℝ)+8)^((3/2)*(1-ratio^r))) :=
  interpolated hc (fun _ _ h ↦ together_ordinary h hd)

end
end CollatzVisits.Critical.Edge.Synchronous

#print axioms CollatzVisits.Critical.Edge.Synchronous.linear_short
#print axioms CollatzVisits.Critical.Edge.Synchronous.linear_ordinary
