import GreenSum

/-!
# Total correction over a complete dyadic block

The affine shift of an ascending path, measured in starting coordinates,
has bounded mean. This is the estimate needed for the collision count.
-/
open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

def decay (i : ℕ) := (weight (3/2) i)⁻¹

lemma decay_pos (i : ℕ) : 0 < decay i := inv_pos.mpr (weight_pos _ _)

lemma decay_sum : Summable decay := by
  apply ((Real.summable_one_div_nat_add_rpow 8 (3/2)).mpr (by norm_num)).congr
  intro n
  rw [decay,weight,abs_of_pos (by positivity : 0 < (n:ℝ)+8),one_div]

def series := ∑' i, decay i

lemma series_pos : 0 < series := lt_of_lt_of_le (decay_pos 0)
  (decay_sum.le_tsum 0 (fun i _ ↦ (decay_pos i).le))

lemma partial_decay (m : ℕ) : ∑ i ∈ range (m+1), decay i ≤ series :=
  decay_sum.sum_le_tsum _ fun _ _ ↦ (decay_pos _).le

lemma decay_trans {m i : ℕ} (h : m ≤ 2*i) : decay i ≤ 4*decay m := by
  have hv : (m:ℝ) ≤ 2*i := by exact_mod_cast h
  have hu : weight (3/2) m ≤ 4*weight (3/2) i := by
    unfold weight
    apply (Real.rpow_le_rpow (by positivity)
      (by linarith : (m:ℝ)+8 ≤ 2*(i+8)) (by norm_num : (0:ℝ) ≤ 3/2)).trans
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show (4:ℝ)=2^(2:ℕ) by norm_num,←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h1 := weight_pos (3/2) i
  have h2 := weight_pos (3/2) m
  unfold decay
  field_simp
  rwa [mul_comm (weight _ i)]

lemma decay_convolution (m : ℕ) :
    ∑ i ∈ range (m+1), decay i * decay (m-i) ≤ 8 * series * decay m := by
  have hh (i : ℕ) (_ : i ∈ range (m+1)) :
      decay i * decay (m-i) ≤ 4 * decay m * (decay i + decay (m-i)) := by
    have ha := decay_pos m
    have hb := decay_pos i
    have hc := decay_pos (m-i)
    by_cases h : m ≤ 2*i
    · linarith [mul_le_mul_of_nonneg_right (decay_trans h) hc.le,
        show 0 ≤ decay m*decay i by positivity]
    have ht := decay_trans (show m ≤ 2*(m-i) by omega)
    linarith [mul_le_mul_of_nonneg_left ht hb.le,
      show 0 ≤ decay m * decay (m-i) by positivity]
  apply (sum_le_sum hh).trans
  have hu := sum_range_reflect decay (m+1)
  simp only [Nat.add_sub_cancel] at hu
  rw [←mul_sum,sum_add_distrib,hu]
  linarith [mul_le_mul_of_nonneg_right (partial_decay m) (decay_pos m).le]

def totalPrice := 34*price^2 * (8 * series)

lemma totalPrice_pos : 0 < totalPrice := by
  have := series_pos
  have := price_pos
  unfold totalPrice
  positivity

def penaltySum (m y : ℕ) := ∑ i ∈ range (m+1), loss (position i y)

lemma penalty_nonneg (m y : ℕ) : 0 ≤ penaltySum m y :=
  sum_nonneg fun _ _ ↦ (exp_pos _).le

lemma exact_live {m q y : ℕ} (h : y ∈ exactStays m q) : live 0 m y := by
  intro i hi
  rw [neg_zero]
  exact (mem_filter.mp h).2.1.nonneg hi

lemma primary (m q i : ℕ) :
    ∑ y ∈ exactStays m q, loss (position i y) * (R^m)⁻¹ ≤ charged i m terminal := by
  rw [charged]
  have hr := R_pos
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show exactStays m q ⊆ range (2^m) from filter_subset _ _) (by
      intro y _ _
      have hl : 0 < loss (position i y) := exp_pos _
      have ht := terminal_nonneg (position m y)
      unfold payoff
      split <;> positivity))
  exact sum_le_sum fun y hy ↦ by rw [pay_end (exact_live hy)]

theorem average (m q : ℕ) :
    (∑ y ∈ exactStays m q, penaltySum m y) * (R^m)⁻¹ ≤ totalPrice * decay m := by
  have hh (i : ℕ) (hi : i ∈ range (m+1)) :
      charged i m terminal ≤ 34*price^2 * (decay i * decay (m-i)) := by
    have hu := charged_bound i (m-i)
    rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at hu
    exact hu
  unfold penaltySum
  rw [sum_comm,sum_mul]
  apply le_trans _ (le_trans (sum_le_sum hh) ?_)
  · apply sum_le_sum
    intro i _
    rw [sum_mul]
    exact primary _ _ _
  rw [←mul_sum,totalPrice,mul_assoc (34*price^2)]
  exact mul_le_mul_of_nonneg_left (decay_convolution m) (by positivity)

end
end CollatzVisits.Critical.Edge.Ballot
