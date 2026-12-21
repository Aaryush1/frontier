import TwinDelay
/-!
# Bounded curvature for a family of concave functions

A geometric charge and a flat charge up to height M each have a bounded
total even after multiplication by the local waiting cost. This controls
the slope needed to compensate for deterministic holding times.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

def disc (m : ℕ) : ℝ := (99/100:ℝ)^m

def charge (M m : ℕ) : ℝ := disc m + if m < M then 1/(M:ℝ) else 0

def budget (M m : ℕ) : ℝ := charge M m * ((delay m:ℝ)+1)

@[simp] lemma disc_zero : disc 0 = 1 := by simp [disc]

lemma disc_pos (m : ℕ) : 0 < disc m := by unfold disc; positivity

lemma disc_le (m : ℕ) : disc m ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma disc_succ (m : ℕ) : disc (m+1) = disc m * (99/100) := pow_succ _ _

lemma disc_le_charge (M m : ℕ) : disc m ≤ charge M m := by
  unfold charge
  split <;> linarith [show 0 ≤ 1/(M:ℝ) by positivity]

lemma charge_pos (M m : ℕ) : 0 ≤ charge M m :=
  (disc_pos m).le.trans (disc_le_charge M m)

lemma charge_lower {M m : ℕ} (hm : m < M) : 1/(M:ℝ) ≤ charge M m := by
  rw [charge,if_pos hm]
  exact le_add_of_nonneg_left (disc_pos m).le

lemma charge_le (M m : ℕ) : charge M m ≤ 2 := by
  unfold charge
  split
  next h =>
    have : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    linarith [disc_le m,one_div_le_one_div_of_le zero_lt_one this]
  next => linarith [disc_le m]

lemma charge_le_budget (M m : ℕ) : charge M m ≤ budget M m :=
  le_mul_of_one_le_right (charge_pos M m) (le_add_of_nonneg_left (by positivity))

lemma budget_pos (M m : ℕ) : 0 ≤ budget M m :=
  (charge_pos M m).trans (charge_le_budget M m)

private lemma discount_sum (n : ℕ) :
    ∑ m ∈ range n, disc m * ((delay m:ℝ)+1) ≤ 40100 := by
  have h (m : ℕ) : disc m * ((delay m:ℝ)+1) ≤ 4 * ((m:ℝ)*disc m) + 5 * disc m := by
    have hd : (delay m:ℝ) ≤ 4*(m+1:ℝ) := by exact_mod_cast delay_le m
    linarith [mul_le_mul_of_nonneg_left hd (disc_pos m).le]
  apply (sum_le_sum (s := range n) (fun i _ => h i)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hr : ‖(99/100:ℝ)‖ < 1 := by norm_num
  have hx : ∑ m ∈ range n, (m:ℝ)*disc m ≤ (99/100:ℝ)/(1-99/100)^2 :=
    le_trans ((hasSum_coe_mul_geometric_of_norm_lt_one hr).summable.sum_le_tsum (range n)
      (by intro m _; exact mul_nonneg (Nat.cast_nonneg m) (disc_pos m).le)) (hasSum_coe_mul_geometric_of_norm_lt_one hr).tsum_eq.le
  have hy : ∑ m ∈ range n, disc m ≤ (1 - (99/100:ℝ))⁻¹ :=
    le_trans ((hasSum_geometric_of_norm_lt_one hr).summable.sum_le_tsum (range n)
      (by intro m _; exact (disc_pos m).le)) (hasSum_geometric_of_norm_lt_one hr).tsum_eq.le
  linarith

private lemma capped_sum (M n : ℕ) :
    ∑ m ∈ range n, (if m < M then 1/(M:ℝ) else 0) * ((delay m:ℝ)+1) ≤ 5 := by
  have hs : ∑ m ∈ range M, ((delay m:ℝ)+1) ≤ 5*M := by
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
    have hb : ∑ i ∈ range M, (delay i:ℝ) ≤ 4*M := by exact_mod_cast delay_sum M
    linarith
  by_cases hM : M = 0
  · simp [hM]
  have hw : 0 < (M:ℝ) := by positivity
  simp only [ite_mul, zero_mul, ← sum_filter]
  rw [← mul_sum,one_div,inv_mul_le_iff₀ hw]
  have sub : (range n).filter (· < M) ⊆ range M := fun i hi => mem_range.mpr (mem_filter.mp hi).2
  rw [mul_comm]
  exact (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans hs

lemma budget_sum (M n : ℕ) : ∑ m ∈ range n, budget M m ≤ 40105 := by
  simp only [budget,charge,add_mul,sum_add_distrib]
  linarith [capped_sum M n,discount_sum n]

lemma shifted_sum (M n j : ℕ) : ∑ m ∈ range n, budget M (m+j) ≤ 40105 := by
  have h := budget_sum M (j+n)
  rw [sum_range_add] at h
  simp_rw [Nat.add_comm _ j]
  exact (le_add_of_nonneg_left (sum_nonneg (s := range j) (fun i _ => budget_pos M i))).trans h

def curve (M m : ℕ) : ℝ := 10 * (budget M m + budget M (m+1) + budget M (m+2))

def slope (M m : ℕ) : ℝ := 2000000 - ∑ i ∈ range m, curve M i

def capital (M m : ℕ) : ℝ := ∑ i ∈ range m, slope M i

lemma slope_le (M m : ℕ) : slope M m ≤ 2000000 := by
  have he (i : ℕ) : 0 ≤ curve M i := by
    unfold curve
    linarith [budget_pos M i,budget_pos M (i+1),budget_pos M (i+2)]
  exact sub_le_self _ (sum_nonneg (fun i _ => he i))

lemma slope_ge (M m : ℕ) : 1 ≤ slope M m := by
  simp only [slope,curve,← mul_sum,sum_add_distrib]
  linarith [budget_sum M m,shifted_sum M m 1,shifted_sum M m 2]

lemma capital_ge (M m : ℕ) : (m:ℝ) ≤ capital M m := by
  simpa [capital] using (sum_le_sum (s := range m) (fun i _ => slope_ge M i))

lemma capital_le (M m : ℕ) : capital M m ≤ 2000000*m := by
  simpa [capital,mul_comm] using (sum_le_sum (s := range m) (fun i _ => slope_le M i))

lemma capital_step (M m : ℕ) :
    capital M m + capital M (m+2) = 2*capital M (m+1) - curve M m := by
  rw [capital,capital,capital,sum_range_succ _ (m+1),sum_range_succ]
  simp only [slope,sum_range_succ]
  ring

@[simp] lemma capital_zero (M : ℕ) : capital M 0 = 0 := by simp [capital]

@[simp] lemma capital_one (M : ℕ) : capital M 1 = 2000000 := by simp [capital,slope]

end
end CollatzVisits.Twins
