import BlockMean

/-!
# Prefix comparison with a finite error for small starts
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {M : ℕ} {f : ℕ → ℝ}

lemma Test.short (p : Test M f) (a b L : ℕ) :
    |3^b * block f 0 (2^a * L) - 2^a * block f 0 (3^b * L)| ≤
      2^a * 3^b * (L:ℝ) := by
  have hx := mul_le_mul_of_nonneg_left (p.size 0 (2^a*L)).2
    (by positivity : (0:ℝ) ≤ 3^b)
  have hy := mul_le_mul_of_nonneg_left (p.size 0 (3^b*L)).2
    (by positivity : (0:ℝ) ≤ 2^a)
  have ha := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 3) b) (p.size 0 (2^a*L)).1
  have hb := mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) a) (p.size 0 (3^b*L)).1
  push_cast at hx hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma Test.prefix_scaled {C : ℝ} (hC : 1 ≤ C) (bound : WalkBound C)
    (p : Test M f) (a b n L : ℕ) :
    |3^b * block f 0 (2^a * L) - 2^a * block f 0 (3^b * L)| ≤
      2^a * 3^b * ((L:ℝ) * scaled C a b n + 2^n * (M+2:ℝ)) := by
  let B := 2^n*(M+1)
  have hB : 2^n*M < B := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self M) (by positivity)
  have cast : (B:ℝ) = (2:ℝ)^n*(M+1:ℝ) := by unfold B;push_cast;rfl
  have h0 := scaled_nonneg hC a b n
  by_cases h : L ≤ B
  · apply (p.short a b L).trans
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (L:ℝ) ≤ B := by exact_mod_cast h
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) h0, pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n]
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
  rw [Nat.mul_add,Nat.mul_add,block_add,block_add,zero_add,zero_add,
    mul_add ((3:ℝ)^b),mul_add ((2:ℝ)^a),add_sub_add_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add (p.short a b B) (Test.arbitrary hC bound p a b n B q hB)).trans
  rw [←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) h0]

theorem Test.prefix_average {C : ℝ} (hC : 1 ≤ C) (bound : WalkBound C)
    (p : Test M f) (a b n L : ℕ) (hL : L ≠ 0) :
    |average f 0 (2^a * L) - average f 0 (3^b * L)| ≤
      scaled C a b n + 2^n * (M+2:ℝ) / L := by
  have e : average f 0 (2^a * L) - average f 0 (3^b * L) =
      (3^b * block f 0 (2^a * L) - 2^a * block f 0 (3^b * L)) /
      (2^a * 3^b * L) := by
    unfold average
    push_cast
    field_simp
  rw [e,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^a * 3^b * L)]
  apply (div_le_iff₀ (by positivity)).mpr
  apply (Test.prefix_scaled hC bound p a b n L).trans
  exact le_of_eq (by field_simp)

lemma Test.prefix_distance (p : Test M f) (X Y : ℕ) :
    (X:ℝ) * |average f 0 X - average f 0 Y| ≤ |(X:ℝ)-Y| := by
  by_cases hx : X = 0
  · simp [hx]
  have draw : (X:ℝ) * |average f 0 X - average f 0 Y| =
      |block f 0 X - X * average f 0 Y| := by
    rw [←abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X),←abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) X),
      mul_sub,average,mul_div_cancel₀ _ (by positivity)]
  have hY : Y * average f 0 Y = block f 0 Y := by
    by_cases h : Y = 0
    · simp [h,block]
    rw [average,mul_div_cancel₀ _ (by positivity)]
  rw [draw]
  rcases le_total X Y with h|h
  · obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [block_add,zero_add] at hY
    obtain ⟨low,high⟩ := p.size X q
    have hb := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (p.avg 0 (X+q)).1
    have ht := mul_le_mul_of_nonneg_left (p.avg 0 (X+q)).2 (Nat.cast_nonneg (α:=ℝ) q)
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr h))]
    rw [Nat.cast_add] at hY ⊢
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le h
  have hy := p.avg 0 Y
  obtain ⟨low,high⟩ := p.size Y q
  have hb := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hy.1
  have ht := mul_le_mul_of_nonneg_left hy.2 (Nat.cast_nonneg (α:=ℝ) q)
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),block_add,zero_add,Nat.cast_add]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.Test.prefix_average
