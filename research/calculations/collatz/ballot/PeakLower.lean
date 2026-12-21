import PeakMass

/-!
# Counting words just above the critical odd count
-/
open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

def near (m : ℕ) := (range (m+1)).filter (fun (q : ℕ) ↦ |(q:ℝ)-m*p| ≤ 2*√((m:ℝ)+8))

lemma sqrt_ge_one (m : ℕ) : 1 ≤ √((m:ℝ)+8) := by
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  linarith [Nat.cast_nonneg (α:=ℝ) m]

lemma near_card (m : ℕ) : ((near m).card:ℝ) ≤ 5*√((m:ℝ)+8) := by
  by_cases h : (near m).Nonempty
  · let l := (near m).min' h
    let u := (near m).max' h
    have hl : l ∈ near m := min'_mem _ _
    have hu : u ∈ near m := max'_mem _ _
    have h1 : l ≤ u := le_max' _ _ hl
    have hs : near m ⊆ Icc l u :=
      fun x hx ↦ mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩
    have hc := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hc
    linarith [(abs_le.mp (mem_filter.mp hl).2).1,
      (abs_le.mp (mem_filter.mp hu).2).2,sqrt_ge_one m]
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  positivity

lemma peak_mass (m : ℕ) : (a+1)^m ≤ 10*√((m:ℝ)+8)*term m (central m) := by
  have hp := term_nonneg m (central m)
  have hpt (q : ℕ) (hq : q ∈ range (m+1)) :
      4*((m:ℝ)+8)*term m q ≤ term m q * ((q:ℝ)-m*p)^2 +
        (if q ∈ near m then 4*((m:ℝ)+8)*term m (central m) else 0) := by
    split
    · apply le_add_of_nonneg_of_le (mul_nonneg (term_nonneg _ _) (sq_nonneg _))
      exact mul_le_mul_of_nonneg_left (largest (Nat.le_of_lt_succ (mem_range.mp hq))) (by positivity)
    rename_i hn
    have hh : 2*√((m:ℝ)+8) < |(q:ℝ)-m*p| :=
      lt_of_not_ge (fun hu ↦ hn (mem_filter.mpr ⟨hq,hu⟩))
    have hu := pow_le_pow_left₀ (by positivity) hh.le 2
    rw [sq_abs,mul_pow,sq_sqrt (by positivity)] at hu
    rw [add_zero,mul_comm (term m q)]
    apply mul_le_mul_of_nonneg_right _ (term_nonneg _ _)
    linarith
  have hs := sum_le_sum hpt
  have he : (range (m+1)).filter (· ∈ near m) = near m := by
    ext q
    simp [near]
  rw [←mul_sum,total,sum_add_distrib,←sum_filter,he,sum_const,nsmul_eq_mul] at hs
  have hh := mul_le_mul_of_nonneg_right (near_card m)
    (by positivity : 0 ≤ 4*((m:ℝ)+8)*term m (central m))
  have ha := a_pos
  apply le_of_mul_le_mul_left _ (show 0 < 2*((m:ℝ)+8) by positivity)
  linarith [variance m,show 0 ≤ (m+16:ℝ)*(a+1)^m by positivity]

def target (m : ℕ) := central m+1

lemma target_lower (m : ℕ) : (m:ℝ)*p + 1/2 < target m := by
  rw [target,Nat.cast_add,Nat.cast_one]
  linarith [upper_c m,p_range.1]

lemma target_upper (m : ℕ) : (target m:ℝ) ≤ m*p + 2 := by
  rw [target,Nat.cast_add,Nat.cast_one]
  linarith [lower_c m,p_small]

lemma inside {m : ℕ} (hm : 2 ≤ m) : target m ≤ m := by
  have hh : (central m:ℝ) < m := by
    have h1 : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith [lower_c m,mul_lt_mul_of_pos_left p_range.2 (show (0:ℝ) < m+1 by positivity)]
  exact_mod_cast (show central m < m by exact_mod_cast hh)

lemma peak_next {m : ℕ} (hm : 2 ≤ m) : term m (central m) ≤ 5 * term m (target m) := by
  have h1 : (central m:ℝ)+1 ≤ m := by exact_mod_cast (inside hm : central m+1 ≤ m)
  have h2 : 5 * ((m:ℝ)-central m) ≥ central m+1 := by
    linarith [lower_c m,
      mul_lt_mul_of_pos_left p_range.2 (show (0:ℝ) < m+1 by positivity)]
  have hr : ((central m:ℝ)+1)*(1-p) ≤ 5*(m-central m)*p := by
    have hh := mul_le_mul_of_nonneg_right h2 p_pos.le
    linarith [mul_le_mul_of_nonneg_left (by linarith [p_range.1] : 1-p ≤ p)
      (show (0:ℝ) ≤ central m+1 by positivity)]
  have h3 := mul_le_mul_of_nonneg_left hr (term_nonneg m (central m))
  apply le_of_mul_le_mul_right _ (mul_pos (show (0:ℝ) < central m+1 by positivity) other_pos)
  rw [target]
  linarith [ratio_id (central_le m)]

lemma power_bound (m : ℕ) : R^m * a^(target m) ≤ 4*(a+1)^m := by
  have h1 : exp theta = a := exp_log a_pos
  have h2 : exp (theta*p) * R = a+1 := by
    rw [R,←mul_div_assoc,←exp_add,show theta*p+ -theta*p = 0 by ring,exp_zero,a]
    have := other_pos
    field_simp
    ring
  have h3 := mul_le_mul_of_nonneg_left (target_upper m) (show 0 ≤ theta by linarith [theta_lb])
  have hu : a^(target m) ≤ exp (theta*p)^m * a^2 := by
    rw [←h1,←exp_nat_mul,←exp_nat_mul,←exp_nat_mul,←exp_add,exp_le_exp]
    norm_num
    linarith
  have hw := pow_le_pow_left₀ a_pos.le a_max 2
  have hc := mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left hw
    (pow_pos (exp_pos _) _).le)) (pow_pos R_pos m).le
  rw [←h2,mul_pow]
  linarith

theorem choose_lower {m : ℕ} (hm : 2 ≤ m) :
    R^m ≤ 200*√((m:ℝ)+8)*(m.choose (target m)) := by
  have ha := a_pos
  have hp := mul_le_mul_of_nonneg_left (peak_next hm)
    (show 0 ≤ 10*√((m:ℝ)+8) by positivity)
  have hh := (peak_mass m).trans hp
  unfold term at hh
  apply le_of_mul_le_mul_right _ (pow_pos a_pos (target m))
  linarith [power_bound m]

end
end CollatzVisits.Critical.Edge.Ballot
