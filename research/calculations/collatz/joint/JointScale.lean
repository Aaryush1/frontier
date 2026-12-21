import JointBlock

/-!
# A prefix estimate for two observables with a clock shift
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

variable {M a b X Y L : ℕ} {f g : ℕ → ℝ} {ε : ℝ}

lemma two_sums (f g : ℕ → ℝ) (a b B L : ℕ) :
    3^b * block f (2^a * B) (2^a * L) - 2^a * block g (3^b * B) (3^b * L) =
    ∑ u ∈ range (2^a), ∑ v ∈ range (3^b), ∑ i ∈ range L,
      (f (2^a * (B+i) + u) - g (3^b * (B+i) + v)) := by
  rw [block_scale,block_scale]
  simp_rw [sum_sub_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_sum]

theorem Compare.compare {C : ℝ} (hC : 1 ≤ C) (bound : WalkBound C)
    (p : Compare M a b f g) (n r B : ℕ) (hB : 2^n * M < B) (hr : n ≤ r) :
    |3^b * block f (2^a * B) (2^a * 2^r) - 2^a * block g (3^b * B) (3^b * 2^r)| ≤
      2^a * 3^b * 2^r * scaled C a b n := by
  rw [two_sums]
  refine le_trans ?_ (sum_cost hC bound a b n r B hr)
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun u _ ↦ ?_)
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun v _ ↦ ?_)
  exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ ↦ p.row_estimate n B u v i hB)

lemma Compare.arbitrary {C : ℝ} (hC : 1 ≤ C) (bound : WalkBound C)
    (p : Compare M a b f g) (n B L : ℕ) (hB : 2^n * M < B) :
    |3^b * block f (2^a * B) (2^a * L) - 2^a * block g (3^b * B) (3^b * L)| ≤
      2^a * 3^b * ((L:ℝ) * scaled C a b n + 2^n) := by
  induction L using Nat.strong_induction_on generalizing B with
  | h L ih =>
    by_cases h : L < 2^n
    · have h1 := mul_le_mul_of_nonneg_left (p.left.size (2^a*B) (2^a*L)).2
        (by positivity : (0:ℝ) ≤ 3^b)
      have h2 := mul_le_mul_of_nonneg_left (p.right.size (3^b*B) (3^b*L)).2
        (by positivity : (0:ℝ) ≤ 2^a)
      push_cast at h1 h2
      have ha := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) b) (p.left.size (2^a*B) (2^a*L)).1
      have hb := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) a) (p.right.size (3^b*B) (3^b*L)).1
      have hl : (L:ℝ) ≤ L*scaled C a b n + 2^n := by
        exact le_trans (show (L:ℝ) ≤ 2^n by exact_mod_cast h.le)
          (le_add_of_nonneg_left (mul_nonneg (by positivity) (scaled_nonneg hC ..)))
      have hm := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 2^a*3^b)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have acc := ih s (by have hpos : 0 < 2^n := (by positivity); omega) (B+2^n) (hB.trans_le (Nat.le_add_right _ _))
    have first := Compare.compare hC bound p n n B hB le_rfl
    rw [hs,Nat.mul_add,Nat.mul_add,block_add,block_add,←Nat.mul_add,←Nat.mul_add,
      mul_add ((3:ℝ)^b),mul_add ((2:ℝ)^a),add_sub_add_comm]
    apply (abs_add_le _ _).trans
    apply (add_le_add first acc).trans
    push_cast
    exact le_of_eq (by ring)
lemma Compare.short (p : Compare M a b f g) (L : ℕ) :
    |3^b * block f 0 (2^a * L) - 2^a * block g 0 (3^b * L)| ≤
      2^a * 3^b * (L:ℝ) := by
  have hx := mul_le_mul_of_nonneg_left (p.left.size 0 (2^a*L)).2
    (by positivity : (0:ℝ) ≤ 3^b)
  have hy := mul_le_mul_of_nonneg_left (p.right.size 0 (3^b*L)).2
    (by positivity : (0:ℝ) ≤ 2^a)
  have ha := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) b) (p.left.size 0 (2^a*L)).1
  have hb := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) a) (p.right.size 0 (3^b*L)).1
  push_cast at hx hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma Compare.prefix_scaled {C : ℝ} (hC : 1 ≤ C) (bound : WalkBound C)
    (p : Compare M a b f g) (n L : ℕ) :
    |3^b * block f 0 (2^a * L) - 2^a * block g 0 (3^b * L)| ≤
      2^a * 3^b * ((L:ℝ) * scaled C a b n + 2^n * (M+2:ℝ)) := by
  let B := 2^n*(M+1)
  have hB : 2^n*M < B := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self M) (by positivity)
  have cast : (B:ℝ) = (2:ℝ)^n*(M+1:ℝ) := by unfold B;push_cast;rfl
  have h0 := scaled_nonneg hC a b n
  by_cases h : L ≤ B
  · apply (p.short L).trans
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (L:ℝ) ≤ B := by exact_mod_cast h
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) h0, pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n]
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
  rw [Nat.mul_add,Nat.mul_add,block_add,block_add,zero_add,zero_add,
    mul_add ((3:ℝ)^b),mul_add ((2:ℝ)^a),add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (p.short B) (Compare.arbitrary hC bound p n B q hB)).trans
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) h0]

theorem Compare.prefix_average {C : ℝ} (hC : 1 ≤ C) (bound : WalkBound C)
    (p : Compare M a b f g) (n L : ℕ) (hL : L ≠ 0) :
    |average f 0 (2^a * L) - average g 0 (3^b * L)| ≤
      scaled C a b n + 2^n * (M+2:ℝ) / L := by
  have e : average f 0 (2^a * L) - average g 0 (3^b * L) =
      (3^b * block f 0 (2^a * L) - 2^a * block g 0 (3^b * L)) /
      (2^a * 3^b * L) := by
    unfold average
    push_cast
    field_simp
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^a * 3^b * L)]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (Compare.prefix_scaled hC bound p n L).trans
  exact le_of_eq (by field_simp)

lemma Compare.grid_bound {C : ℝ} (hC : 1 ≤ C) (bound : WalkBound C)
    (p : Compare M a b f g) (n : ℕ) (hl : 0 < L) (hx : 0 < X) (hY : 0 < Y)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : 3^b * L ≤ Y) (hl' : Y ≤ 3^b*(L+1))
    (h₁ : ratio a b ≤ (X:ℝ)/Y) (h₂ : (X:ℝ)/Y < (1+ε)*ratio a b) :
    |average f 0 X - average g 0 Y| ≤ ε + scaled C a b n + (2^n*(M+2:ℝ)+3)/L := by
  have m₁ := p.left.round_left hl hx hY he hs hl' h₁ h₂
  have m₂ := p.right.round_right hl hY hs hl'
  have m₃ := Compare.prefix_average hC bound p n L hl.ne'
  have m₄ := abs_sub_le (average f 0 X) (average f 0 (2^a*L)) (average g 0 Y)
  have m₅ := abs_sub_le (average f 0 (2^a*L)) (average g 0 (3^b*L)) (average g 0 Y)
  rw [abs_sub_comm] at m₂
  rw [add_div]
  rw [add_div] at m₁
  have aux : ε / L ≤ (1:ℝ) / L := div_le_div_of_nonneg_right he' (by positivity)
  linarith [show (3:ℝ) / L = 3*(1/(L:ℝ)) by ring]

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.Compare.grid_bound
