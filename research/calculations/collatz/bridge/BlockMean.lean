import Events

/-!
# The same test at two different scales
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {M : ℕ} {f : ℕ → ℝ}

lemma scaled_nonneg {C : ℝ} (hc : 1 ≤ C) (a b n : ℕ) : 0 ≤ scaled C a b n := by
  have : 0 ≤ C := by linarith
  unfold scaled; positivity

lemma opposite_sums (f : ℕ → ℝ) (a b B L : ℕ) :
    3^b * block f (2^a * B) (2^a * L) - 2^a * block f (3^b * B) (3^b * L) =
    ∑ u ∈ range (2^a), ∑ v ∈ range (3^b), ∑ i ∈ range L,
      (f (2^a * (B+i) + u) - f (3^b * (B+i) + v)) := by
  rw [block_scale,block_scale]
  simp_rw [sum_sub_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_sum]

theorem Test.compare {C : ℝ} (hC : 1 ≤ C) (bound : WalkBound C)
    (p : Test M f) (a b n r B : ℕ) (hB : 2^n * M < B) (hr : n ≤ r) :
    |3^b * block f (2^a * B) (2^a * 2^r) - 2^a * block f (3^b * B) (3^b * 2^r)| ≤
      2^a * 3^b * 2^r * scaled C a b n := by
  rw [opposite_sums]
  refine le_trans ?_ (sum_cost hC bound a b n r B hr)
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun u _ ↦ ?_)
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun v _ ↦ ?_)
  exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ ↦ p.row_estimate a b n B u v i hB)

theorem Test.compare_average {C : ℝ} (hC : 1 ≤ C) (bound : WalkBound C)
    (p : Test M f) (a b n r B : ℕ) (hB : 2^n * M < B) (hr : n ≤ r) :
    |average f (2^a * B) (2^a * 2^r) - average f (3^b * B) (3^b * 2^r)| ≤
      scaled C a b n := by
  have e : average f (2^a * B) (2^a * 2^r) - average f (3^b * B) (3^b * 2^r) =
      (3^b * block f (2^a * B) (2^a * 2^r) - 2^a * block f (3^b * B) (3^b * 2^r)) /
      (2^a * 3^b * 2^r) := by
    unfold average
    push_cast
    field_simp
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^a * 3^b * 2^r)]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm (scaled ..)]
  exact Test.compare hC bound p a b n r B hB hr

lemma Test.arbitrary {C : ℝ} (hC : 1 ≤ C) (bound : WalkBound C)
    (p : Test M f) (a b n B L : ℕ) (hB : 2^n * M < B) :
    |3^b * block f (2^a * B) (2^a * L) - 2^a * block f (3^b * B) (3^b * L)| ≤
      2^a * 3^b * ((L:ℝ) * scaled C a b n + 2^n) := by
  induction L using Nat.strong_induction_on generalizing B with
  | h L ih =>
    by_cases h : L < 2^n
    · have h1 := mul_le_mul_of_nonneg_left (p.size (2^a*B) (2^a*L)).2
        (by positivity : (0:ℝ) ≤ 3^b)
      have h2 := mul_le_mul_of_nonneg_left (p.size (3^b*B) (3^b*L)).2
        (by positivity : (0:ℝ) ≤ 2^a)
      push_cast at h1 h2
      have ha := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) b) (p.size (2^a*B) (2^a*L)).1
      have hb := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) a) (p.size (3^b*B) (3^b*L)).1
      have hl : (L:ℝ) ≤ L*scaled C a b n + 2^n := by
        exact le_trans (show (L:ℝ) ≤ 2^n by exact_mod_cast h.le)
          (le_add_of_nonneg_left (mul_nonneg (by positivity) (scaled_nonneg hC ..)))
      have hm := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 2^a*3^b)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have acc := ih s (by have hpos : 0 < 2^n := (by positivity); omega) (B+2^n) (hB.trans_le (Nat.le_add_right _ _))
    have first := Test.compare hC bound p a b n n B hB le_rfl
    rw [hs,Nat.mul_add,Nat.mul_add,block_add,block_add,←Nat.mul_add,←Nat.mul_add,
      mul_add ((3:ℝ)^b),mul_add ((2:ℝ)^a),add_sub_add_comm]
    apply (abs_add_le _ _).trans
    apply (add_le_add first acc).trans
    push_cast
    exact le_of_eq (by ring)

end
end CollatzVisits.Transfer
