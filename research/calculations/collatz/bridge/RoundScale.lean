import Grid

/-!
# From multiples of the two scales to arbitrary endpoints
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {M : ℕ} {f : ℕ → ℝ} {X Y L a b : ℕ} {ε : ℝ}

lemma Test.rounding (p : Test M f) (hl : 0 < L) (hx : 0 < X) (he : 0 ≤ ε)
    (hd : L * (X:ℝ) ≤ (1+ε) * (L+1:ℝ) * Y) (hy : Y ≤ X) :
    |average f 0 X - average f 0 Y| ≤ ε + (1+ε) / L := by
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  have hy' : (Y:ℝ) ≤ X := by exact_mod_cast hy
  have h := p.prefix_distance X Y
  rw [abs_of_nonneg (sub_nonneg.mpr hy')] at h
  apply le_of_mul_le_mul_left _ (mul_pos hl' hx')
  calc
    _ ≤ L * ((X:ℝ) - Y) := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h hl'.le
    _ ≤ (ε * L + (1+ε)) * (X:ℝ) := by
      have hke : 0 ≤ ε * L + (1+ε) := by positivity
      linarith [mul_le_mul_of_nonneg_left hy' hke]
    _ = _ := by field_simp

lemma Test.round_right (p : Test M f) (hl : 0 < L) (hY : 0 < Y)
    (hs : 3^b * L ≤ Y) (hl' : Y ≤ 3^b*(L+1)) :
    |average f 0 Y - average f 0 (3^b*L)| ≤ 1 / (L:ℝ) := by
  apply le_trans (p.rounding hl hY (le_refl 0) _ hs)
  · simp
  have le : (Y:ℝ) ≤ 3^b*(L+1:ℝ) := by exact_mod_cast hl'
  push_cast
  linarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) L)]

lemma Test.round_left (p : Test M f) (hl : 0 < L) (hx : 0 < X) (hY : 0 < Y)
    (he : 0 < ε) (hs : 3^b * L ≤ Y) (hl' : Y ≤ 3^b*(L+1))
    (h₁ : ratio a b ≤ (X:ℝ)/Y) (h₂ : (X:ℝ)/Y < (1+ε)*ratio a b) :
    |average f 0 X - average f 0 (2^a * L)| ≤ ε + (1+ε)/L := by
  have hr : (0:ℝ) < Y := by exact_mod_cast hY
  rw [le_div_iff₀ hr] at h₁
  rw [div_lt_iff₀ hr] at h₂
  have le : (Y:ℝ) ≤ 3^b*(L+1:ℝ) := by exact_mod_cast hl'
  have ge : 3^b*(L:ℝ) ≤ Y := by exact_mod_cast hs
  have eq : ratio a b * 3^b = 2^a := div_mul_cancel₀ _ (by positivity)
  apply p.rounding hl hx he.le
  · have h := mul_le_mul_of_nonneg_left le
      (mul_nonneg (by linarith : 0 ≤ 1+ε) (ratio_pos a b).le)
    have hi := mul_le_mul_of_nonneg_left (h₂.le.trans h) (Nat.cast_nonneg (α:=ℝ) L)
    push_cast
    rw [←eq]
    linarith
  have ii := (mul_le_mul_of_nonneg_left ge (ratio_pos a b).le).trans h₁
  rw [←mul_assoc,eq] at ii
  exact_mod_cast ii

lemma Test.grid_bound {C : ℝ} (hC : 1 ≤ C) (bound : WalkBound C)
    (p : Test M f) (n : ℕ) (hl : 0 < L) (hx : 0 < X) (hY : 0 < Y)
    (he : 0 < ε) (he' : ε ≤ 1) (hs : 3^b * L ≤ Y) (hl' : Y ≤ 3^b*(L+1))
    (h₁ : ratio a b ≤ (X:ℝ)/Y) (h₂ : (X:ℝ)/Y < (1+ε)*ratio a b) :
    |average f 0 X - average f 0 Y| ≤ ε + scaled C a b n + (2^n*(M+2:ℝ)+3)/L := by
  have m₁ := p.round_left hl hx hY he hs hl' h₁ h₂
  have m₂ := p.round_right hl hY hs hl'
  have m₃ := Test.prefix_average hC bound p a b n L hl.ne'
  have m₄ := abs_sub_le (average f 0 X) (average f 0 (2^a*L)) (average f 0 Y)
  have m₅ := abs_sub_le (average f 0 (2^a*L)) (average f 0 (3^b*L)) (average f 0 Y)
  rw [abs_sub_comm] at m₂
  rw [add_div]
  rw [add_div] at m₁
  have aux : ε / L ≤ (1:ℝ) / L := div_le_div_of_nonneg_right he' (by positivity)
  linarith [show (3:ℝ) / L = 3*(1/(L:ℝ)) by ring]

end
end CollatzVisits.Transfer
