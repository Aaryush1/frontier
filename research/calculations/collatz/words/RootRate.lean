import LateCloseness

/-!
# Exponentially fast approximation to a real algebraic number

The value of a rational polynomial at approximants of an actual root
decays at least as rapidly, up to a constant depending on the polynomial
and root. At the normalized logarithmic scale a fixed constant disappears.
-/

namespace Vocabulary.DigitOverlap
open Filter Topology Polynomial

variable {N : ℕ → ℕ} {f : ℕ → ℚ} {C L : ℝ} {P : Polynomial ℚ}

lemma aeval_germ (f : ℕ → ℚ) (P : Polynomial ℚ) :
    aeval (↑f:BoundaryField) P = ↑(fun n => P.eval (f n)) := by
  let ρ : (ℕ → ℚ) →+* BoundaryField := Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)
  let ψ : (ℕ → ℚ) →ₐ[ℚ] BoundaryField := {
    ρ with
    commutes' := by
      intro q
      exact DFunLike.congr_fun
        (Subsingleton.elim (ρ.comp (algebraMap ℚ (ℕ → ℚ))) (algebraMap ℚ BoundaryField)) q }
  have he : aeval f P = fun n => P.eval (f n) := funext fun n => aeval_fn_apply P f n
  exact (aeval_algHom_apply ψ f P).trans (congrArg ψ he)

lemma root_rate (hN : Tendsto N horizon atTop)
    (hu : Moderate N (↑f)) (hn : (↑f:BoundaryField) ≠ 0)
    (h : ∀ᶠ n in horizon, (2:ℝ)^(N n) * |(f n:ℝ)| ≤ C) :
    speed N 0 (↑f) ≤ -1/2 := by
  have hc := (tendsto_natCast_atTop_atTop.comp hN).eventually
    (eventually_ge_atTop (2*Real.logb 2 C))
  apply le_of_tendsto (speed_tendsto hN 0 f hu)
  filter_upwards [hN.eventually (eventually_gt_atTop 0),germ_nz hn,h,hc] with n hp hz hh hl
  have h1 := mag_pos 0 hz
  have hr : (2:ℝ)^(N n) * localMag 0 (f n) ≤ C := hh
  have hs := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (mul_pos (by positivity) h1) hr
  rw [Real.logb_mul (by positivity) h1.ne',
    Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hs
  change Real.logb 2 (localMag 0 (f n)) / (N n:ℝ) ≤ -1/2
  change 2*Real.logb 2 C ≤ N n at hl
  rw [div_le_iff₀ (by positivity : (0:ℝ) < N n)]
  linarith only [hl,hs]

theorem polynomial_rate (hN : Tendsto N horizon atTop)
    (hl : Tendsto (fun n => (f n:ℝ)) horizon (𝓝 L))
    (h : ∀ᶠ n in horizon, (2:ℝ)^(N n) * |L-(f n:ℝ)| ≤ C)
    (hr : aeval L P = 0) (hu : Moderate N (aeval (↑f:BoundaryField) P))
    (hn : aeval (↑f:BoundaryField) P ≠ 0) :
    speed N 0 (aeval (↑f:BoundaryField) P) ≤ -1/2 := by
  have hr' : IsRoot (P.map (algebraMap ℚ ℝ)) L := by
    rw [IsRoot,eval_map]
    exact hr
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr hr'
  have hm := (Q.continuous.continuousAt.tendsto.comp hl).abs.eventually
    (gt_mem_nhds (lt_add_one |Q.eval L|))
  rw [aeval_germ] at hu hn ⊢
  refine root_rate (C:=C * (|Q.eval L|+1)) hN hu hn ?_
  filter_upwards [hm,h] with n hh he
  change |Q.eval (f n:ℝ)| < |Q.eval L|+1 at hh
  have hp : ((P.eval (f n):ℚ):ℝ) = ((f n:ℝ)-L)*Q.eval (f n:ℝ) := by
    change algebraMap ℚ ℝ (P.eval (f n)) = _
    rw [←eval_map_apply,hQ,eval_mul,eval_sub,eval_X,eval_C]
    rfl
  change (2:ℝ)^(N n) * |((P.eval (f n):ℚ):ℝ)| ≤ _
  rw [hp,abs_mul,abs_sub_comm,← mul_assoc]
  exact mul_le_mul he hh.le (abs_nonneg _) (le_trans (by positivity) he)

end Vocabulary.DigitOverlap
