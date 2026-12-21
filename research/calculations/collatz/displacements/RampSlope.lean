import TwinCapital
/-!
# A uniform intercept bound

Use the geometric part of the pair-walk potential alone. Its curvature
has a summable first moment. Over any finite height range one can choose
a common slope and keep an absolute bound on the remaining intercept.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

lemma curve_pos (i : ℕ) : 0 ≤ curve 0 i := by
  unfold curve
  linarith [budget_pos 0 i,budget_pos 0 (i+1),budget_pos 0 (i+2)]

lemma budget_disc (i : ℕ) : budget 0 i ≤ (4*(i:ℝ)+5)*disc i := by
  have h : (delay i:ℝ) ≤ 4*((i:ℝ)+1) := by exact_mod_cast delay_le i
  simp only [budget,charge,Nat.not_lt_zero,if_false,add_zero]
  linarith [mul_le_mul_of_nonneg_left h (disc_pos i).le]

lemma curve_disc (i : ℕ) : curve 0 i ≤ (120*(i:ℝ)+270)*disc i := by
  unfold curve
  have h1 := budget_disc (i+1)
  have h2 := budget_disc (i+2)
  rw [disc_succ] at h1
  rw [disc_succ,disc_succ] at h2
  push_cast at h1 h2
  linarith [budget_disc i,disc_pos i,mul_nonneg
    (Nat.cast_nonneg (α:=ℝ) i) (disc_pos i).le]

lemma curve_summable : Summable (fun i : ℕ => ((i:ℝ)+1)*curve 0 i) := by
  have hr : ‖(99/100:ℝ)‖ < 1 := by norm_num
  have h0 := (summable_geometric_of_norm_lt_one hr).mul_left 270
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 390
  have h2 := (summable_pow_mul_geometric_of_norm_lt_one 2 hr).mul_left 120
  apply Summable.of_nonneg_of_le _ _ ((h2.add h1).add h0)
  · intro i
    exact mul_nonneg (by positivity) (curve_pos i)
  intro i
  apply (mul_le_mul_of_nonneg_left (curve_disc i)
    (by positivity : 0 ≤ (i:ℝ)+1)).trans
  unfold disc
  exact le_of_eq (by ring)

def bend : ℝ := ∑' i : ℕ, ((i:ℝ)+1)*curve 0 i

lemma bend_nonneg : 0 ≤ bend :=
  tsum_nonneg (fun i => mul_nonneg (by positivity) (curve_pos i))

lemma slope_anti {i j : ℕ} (h : i ≤ j) : slope 0 j ≤ slope 0 i :=
  sub_le_sub_left (sum_le_sum_of_subset_of_nonneg (range_mono h)
    (fun k _ _ => curve_pos k)) _

lemma tangent (m : ℕ) :
    capital 0 m - slope 0 m*m = ∑ i ∈ range m, ((i:ℝ)+1)*curve 0 i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs : slope 0 (m+1) = slope 0 m - curve 0 m := by
      rw [slope,slope,sum_range_succ]
      ring
    have hc : capital 0 (m+1) = capital 0 m + slope 0 m := sum_range_succ _ _
    rw [hc,hs,Nat.cast_succ,sum_range_succ,← ih]
    ring

lemma common_slope {m n : ℕ} (hm : m ≤ n) :
    slope 0 n*m ≤ capital 0 m ∧ capital 0 m ≤ slope 0 n*m + bend := by
  have h (j : ℕ) (hj : j ≤ n) :
      capital 0 j - slope 0 n*j ≤ capital 0 n - slope 0 n*n := by
    have hs := sum_le_sum_of_subset_of_nonneg (f:=fun i => slope 0 i - slope 0 n)
      (range_mono hj) (fun i hi _ => sub_nonneg.mpr (slope_anti (mem_range.mp hi).le))
    simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
    unfold capital
    linarith
  constructor
  · have hs := sum_le_sum (s:=range m)
      (fun i hi => slope_anti ((mem_range.mp hi).le.trans hm))
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at hs
    exact hs
  have he := h m hm
  rw [tangent] at he
  have hu := he.trans (curve_summable.sum_le_tsum (range n)
    (fun i _ => mul_nonneg (by positivity) (curve_pos i)))
  unfold bend
  linarith

end
end CollatzVisits.Twins
