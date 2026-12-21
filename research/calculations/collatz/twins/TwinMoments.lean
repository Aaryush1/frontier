import TwinWalk
/-!
# The difference of the two odd counts

The reflected walk may pause. Its first moment is nondecreasing and the
conditional second moment gains at most one per turn. The function x³−x
has no cost at a reflection, so its average gains at most three times
the current height. This will give a lower tail without a limit theorem.
-/
open Real
namespace CollatzVisits.Twins
noncomputable section

def sqH (s : S) := (height s)^2
def cubeH (s : S) := (height s)^3

lemma height_step (s : S) :
    height s ≤ run 1 height s ∧ run 1 sqH s ≤ sqH s + 1 ∧
    run 1 cubeH s - run 1 height s ≤ cubeH s - height s + 3 * height s := by
  obtain ⟨m,k⟩ := s
  by_cases hk : k % 2 = 0
  · simp only [run_one,sqH,cubeH,height,left,right,hk,if_true]
    have hm : 0 ≤ (m : ℝ) := by positivity
    exact ⟨by linarith, by linarith, by linarith⟩
  cases m with
  | zero => norm_num [run_one,sqH,cubeH,height,left,right,hk]
  | succ m =>
    simp only [run_one,sqH,cubeH,height,left,right,hk,if_false,Nat.succ_ne_zero,
      Nat.succ_sub_one,Nat.cast_succ]
    exact ⟨by linarith, by linarith, by ring_nf; exact le_rfl⟩

lemma height_incr (n : ℕ) (s : S) : run n height s ≤ run (n+1) height s := by
  rw [run_add_time]
  exact run_mono n (fun z => (height_step z).1) s

lemma height_ge (n : ℕ) (s : S) : height s ≤ run n height s := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans ih (height_incr n s)

lemma second_height (n : ℕ) (s : S) : run n sqH s ≤ (height s)^2 + n := by
  induction n with
  | zero => simp [sqH]
  | succ n ih =>
    rw [run_add_time]
    have h := run_mono (g := fun z => sqH z + 1) n (fun z => (height_step z).2.1) s
    rw [run_add n sqH (fun _ => 1), run_const] at h
    push_cast
    linarith

lemma height_mean (n : ℕ) (s : S) : run n height s ≤ height s + √(n:ℝ) := by
  have a := (run_square n height s).trans (second_height n s)
  nlinarith [sq_sqrt (show 0 ≤ (n:ℝ) by positivity), height_nonneg s, sqrt_nonneg (n:ℝ),
    mul_nonneg (height_nonneg s) (sqrt_nonneg (n:ℝ))]

lemma cube_step (n : ℕ) (s : S) :
    run (n+1) cubeH s - run (n+1) height s ≤
    run n cubeH s - run n height s + 3 * run n height s := by
  have h (z : S) : run 1 cubeH z + height z ≤
      cubeH z + run 1 height z + 3 * height z := by linarith [(height_step z).2.2]
  have a := run_mono n h s
  rw [run_add n (run 1 cubeH) height, run_add n _ (fun z => 3 * height z),
    run_add n cubeH (run 1 height), run_scale n height] at a
  rw [run_add_time,run_add_time n 1 height]
  linarith

def floorH (s : S) : ℝ := max 1 (height s)

lemma floor_pos (s : S) : 1 ≤ floorH s := le_max_left _ _

lemma cube_height (n : ℕ) (s : S) :
    run n cubeH s ≤ ((floorH s)^2 + 3*n)*run n height s := by
  induction n with
  | zero =>
    simp only [run_zero, Nat.cast_zero, mul_zero, add_zero, cubeH, pow_succ _ 2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (height_nonneg s)
      (show height s ≤ floorH s from le_max_right _ _) 2) (height_nonneg s)
  | succ n ih =>
    have hd : 0 ≤ (floorH s)^2 + 3*n - 1 := by nlinarith [floor_pos s]
    have ht := mul_le_mul_of_nonneg_left (height_incr n s) hd
    rw [Nat.cast_succ]
    linarith [cube_step n s,height_incr n s]

private lemma pair_prod {a b x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : a^2 ≤ x*u) (hb : b^2 ≤ y*v) :
    ((a + b)/2)^2 ≤ ((x + y)/2)*((u + v)/2) := by
  have hh := mul_le_mul ha hb (sq_nonneg b) (mul_nonneg hx hu)
  have hcross : 2*a*b ≤ x*v + y*u := by
    have : (2*a*b)^2 ≤ (x*v + y*u)^2 := by nlinarith [sq_nonneg (x*v-y*u)]
    nlinarith [mul_nonneg hx hv,mul_nonneg hy hu]
  nlinarith

lemma run_prod (n : ℕ) (s : S) {f g h : S → ℝ}
    (hg : ∀ z, 0 ≤ g z) (hh : ∀ z, 0 ≤ h z) (hf : ∀ z, (f z)^2 ≤ g z * h z) :
    (run n f s)^2 ≤ run n g s * run n h s := by
  induction n generalizing s with
  | zero => exact hf s
  | succ n ih =>
    rw [run_succ,run_succ,run_succ]
    exact pair_prod (run_nonneg n hg _) (run_nonneg n hg _)
      (run_nonneg n hh _) (run_nonneg n hh _) (ih _) (ih _)

end
end CollatzVisits.Twins
