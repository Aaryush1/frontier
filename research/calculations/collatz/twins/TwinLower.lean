import TwinMoments
/-!
# The walk needs a tail of inverse square-root size

Two applications of Cauchy–Schwarz compare the surviving mass to the
first and third moments. Neither constant holding times nor independence
of the pauses are needed.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

lemma first_sq (n : ℕ) (s : S) :
    (run n height s)^2 ≤ run n live s * run n sqH s := by
  apply run_prod n s live_nonneg (by intro z; exact sq_nonneg _)
  intro z
  by_cases h : z = (0,0)
  · simp [h,height]
  rw [live_of_ne h,one_mul]
  exact le_rfl

lemma second_sq (n : ℕ) (s : S) :
    (run n sqH s)^2 ≤ run n height s * run n cubeH s := by
  apply run_prod n s height_nonneg (by intro z;exact pow_nonneg (height_nonneg z) _)
  intro z
  unfold sqH cubeH
  exact le_of_eq (by ring)

lemma first_le (n : ℕ) (s : S) :
    run n height s ≤ run n live s * √((floorH s)^2 + 3*n) := by
  let u := (floorH s)^2 + 3*n
  have hu : 0 ≤ u := by unfold u; positivity
  have hh := run_nonneg n height_nonneg s
  have hsq : (run n sqH s)^2 ≤ (run n height s * √u)^2 := by
    apply (second_sq n s).trans
    rw [mul_pow,sq_sqrt hu]
    exact (mul_le_mul_of_nonneg_left (cube_height n s) hh).trans (by unfold u; linarith)
  have hle : run n sqH s ≤ run n height s * √u := by
    nlinarith [mul_nonneg hh (sqrt_nonneg u)]
  have hl := run_nonneg n live_nonneg s
  change run n height s ≤ run n live s * √u
  rcases hh.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hl (sqrt_nonneg u)
  apply le_of_mul_le_mul_right _ h
  linarith [first_sq n s, mul_le_mul_of_nonneg_left hle hl]

lemma sharp_from_one {n : ℕ} {s : S} (hs : 1 ≤ run n height s) :
    1 ≤ run n live s * √(1 + 3*n) := by
  have hl := run_nonneg n live_nonneg s
  have ha : 0 ≤ (n:ℝ) := by positivity
  have hp : 0 ≤ floorH s := by linarith [floor_pos s]
  have h : √((floorH s)^2 + 3*n) ≤ √(1 + 3*n) * floorH s := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ 1 + 3*n)]
    have hsq : 0 ≤ (floorH s)^2 - 1 := by nlinarith [floor_pos s]
    exact ⟨by positivity, by linarith [mul_nonneg ha hsq]⟩
  apply le_of_mul_le_mul_right _ (show 0 < floorH s by linarith [floor_pos s])
  rw [one_mul,mul_assoc]
  exact (max_le hs (height_ge n s)).trans
    ((first_le n s).trans (mul_le_mul_of_nonneg_left h hl))

theorem sharp_lower (n : ℕ) (s : S) (hs : s ≠ (0,0)) :
    1 ≤ run n live s * √(1 + 3*n) := by
  induction n generalizing s with
  | zero => simp [live_of_ne hs]
  | succ n ih =>
    obtain ⟨m,k⟩ := s
    by_cases hm : m = 0
    · subst m
      by_cases hk : k % 2 = 0
      · have hl : left (0,k) ≠ (0,0) := by
          simp only [left,hk,if_true,ne_eq,Prod.mk.injEq,true_and]
          have : k ≠ 0 := by simpa using hs
          omega
        have hr : right (0,k) ≠ (0,0) := by
          simp only [right,hk,if_true,pow_zero,ne_eq,Prod.mk.injEq,true_and]
          have : k ≠ 0 := by simpa using hs
          omega
        have hb : √(1 + 3*(n:ℝ)) ≤ √(1 + 3*((n+1:ℕ):ℝ)) :=
          sqrt_le_sqrt (by push_cast; linarith)
        apply le_trans _ (mul_le_mul_of_nonneg_left hb (run_nonneg _ live_nonneg _))
        rw [run_succ]
        linarith [ih _ hl,ih _ hr]
      apply sharp_from_one
      rw [run_succ]
      have ha : height (left (0,k)) = 1 := by simp [height,left,hk]
      have hb : height (right (0,k)) = 1 := by simp [height,right,hk]
      linarith [height_ge n (left (0,k)),height_ge n (right (0,k))]
    apply sharp_from_one
    apply le_trans _ (height_ge _ _)
    simpa [height] using (show 1 ≤ (m:ℝ) by exact_mod_cast (by omega : 1 ≤ m))

end
end CollatzVisits.Twins
