import Maximum

/-!
# A rational lower bound on relative entropy and its clipped form

The tangent estimate 3(x−1)²/(2(x+2)) ≤ x log x − x + 1 follows by
differentiating a single logarithmic remainder. Applied to the clipped
density it gives a contraction coefficient small enough for t ≥ 6.
-/

open Real
namespace FranklPoint

private noncomputable def remainder (x : ℝ) :=
  log x - (x-1)*(5*x+1)/(2*x*(x+2))

private theorem rem_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt remainder ((x-1)^3/(x^2*(x+2)^2)) x := by
  have h := hasDerivAt_id' x
  have hh := ((h.sub_const 1).fun_mul ((h.const_mul 5).add_const 1)).fun_div
    ((h.const_mul 2).fun_mul (h.add_const 2)) (by dsimp; positivity)
  convert (hasDerivAt_log hx.ne').fun_sub hh using 1
  all_goals try rfl
  field_simp
  ring

private theorem rem_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ remainder x := by
  have he : remainder 1 = 0 := by simp [remainder]
  rw [← he]
  rcases le_total x 1 with h|h
  · have hp (z) (hz : z ∈ Set.Icc x 1) := rem_deriv (hx.trans_le hz.1)
    have hd : AntitoneOn remainder (Set.Icc x 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun z hz => (hp z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hp z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      intro z hz
      have hi : z ∈ Set.Icc x 1 := interior_subset hz
      rw [(hp z hi).deriv,show (z-1)^3 = (z-1)^2 * (z-1) by ring]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr hi.2)) (by positivity)
    exact hd (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
  · have hp (z) (hz : z ∈ Set.Ici (1:ℝ)) := rem_deriv (zero_lt_one.trans_le hz)
    have hd : MonotoneOn remainder (Set.Ici (1:ℝ)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici _)
        (fun z hz => (hp z hz).continuousAt.continuousWithinAt)
        (fun z hz => (hp z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      intro z hz
      have hi : 1 ≤ z := interior_subset hz
      rw [(hp z hi).deriv]
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr hi) 3) (by positivity)
    exact hd (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h

theorem rational_loss {x : ℝ} (hx : 0 ≤ x) :
    3*(x-1)^2 ≤ 2*(x+2)*(x*log x-x+1) := by
  rcases eq_or_lt_of_le hx with he|h
  · rw [← he]
    norm_num
  have hh := rem_nonneg h
  unfold remainder at hh
  have hl := (div_le_iff₀ (by positivity : 0 < 2*x*(x+2))).mp (sub_nonneg.mp hh)
  linarith only [hl]

noncomputable def clipFactor (a : ℝ) := 2*a*(1+2*a)/3

theorem clip_loss {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (ha' : a ≤ 0.3585) :
    (min 1 (a*x) - a)^2 ≤ clipFactor a * (x*log x-x+1) := by
  have hr : (x+2)*(min 1 (a*x) - a)^2 ≤ a*(1+2*a)*(x-1)^2 := by
    rcases le_total (a*x) 1 with h|h
    · rw [min_eq_right h]
      linarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr h)) (sq_nonneg (x-1))]
    · rw [min_eq_left h]
      have hn : 0 ≤ 2*a*x-5*a+x+2 := by linarith
      linarith only [mul_nonneg (sub_nonneg.mpr h) hn]
  apply le_of_mul_le_mul_left _ (show 0 < 3*(x+2) by positivity)
  unfold clipFactor
  linarith only [hr, mul_le_mul_of_nonneg_left (rational_loss hx)
    (by positivity : 0 ≤ a*(1+2*a))]

end FranklPoint
#print axioms FranklPoint.rational_loss
#print axioms FranklPoint.clip_loss
