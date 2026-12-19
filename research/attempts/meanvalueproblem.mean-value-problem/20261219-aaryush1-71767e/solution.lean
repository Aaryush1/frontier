import FormalConjectures.Wikipedia.MeanValueProblem


/-!
# A cubic construction disproving Smale's mean value conjecture for constant 1

The original counterexample was found by GPT-6 Astra in an experiment
by Tom Adamczewski. We follow the cubic construction of Tom Adamczewski
and Matthew J. Colbrook, arXiv:2610.36158, Section 3. An earlier independent
formalization using this cubic is recorded in Open Math Agents PR 6415 by
AkiRA-COM-FP.

We rule out derivative zeros by taking real parts after division by w-1.
Two ordinary disk approximations and compactness suffice to construct a
polynomial model. Finally, the critical-point equation for the perturbed
polynomials forces every subsequential limit onto the cubic boundary.
-/


namespace CubicSeed
open Set Filter Polynomial Complex
open scoped Topology

abbrev Poly := Polynomial ℂ

def PApproximable (S : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ p : ℕ → Poly, TendstoUniformlyOn (fun n z => (p n).eval z) f atTop S

noncomputable def den (z : ℂ) : ℂ := 1 + 36*I*z^3
noncomputable def phase (z : ℂ) : ℂ := z^3 + 36*I
noncomputable def size : ℝ := Real.sqrt 1297
noncomputable def seed : Poly := C (size:ℂ)⁻¹ * (X^3 + C (36*I))
noncomputable def a : ℂ := 13/12 + 3*I
noncomputable def d : ℂ := 1+36*I

def K : Set ℂ := {z | ‖seed.eval z‖ ≤ 1}
def rim : Set ℂ := {z | ‖seed.eval z‖ = 1}

noncomputable def rootFactor (w : ℂ) : ℂ := w ^ (-1/3:ℂ)
noncomputable def w (z : ℂ) : ℂ := z * rootFactor (den z) / rootFactor d
noncomputable def w1 (z : ℂ) : ℂ := rootFactor (den z) / rootFactor d / den z
noncomputable def j (z : ℂ) : ℂ := (z-a) * w1 z
noncomputable def blas (r : ℝ) (u : ℂ) : ℂ := (u-r)/(1-r*u)
noncomputable def model (r : ℝ) (z : ℂ) : ℂ := (z-a) * blas r (w z)

end CubicSeed

namespace CubicSeed
open Set Filter Polynomial Complex
open scoped Topology

private lemma geom_size_pos : 0 < size := by unfold size; positivity

private lemma geom_size_square : size^2 = 1297 := Real.sq_sqrt (by norm_num)

private lemma geom_size_cast : (size : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr geom_size_pos.ne'

theorem seed_norm (z : ℂ) : ‖seed.eval z‖ = ‖phase z‖ / size := by
  have he : seed.eval z = phase z / (size : ℂ) := by
    simp [seed, phase, div_eq_mul_inv, mul_comm]
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos geom_size_pos]

theorem seed_in : ‖seed.eval a‖ < 1 := by
  rw [seed_norm, div_lt_iff₀ geom_size_pos, one_mul,
    ← sq_lt_sq₀ (norm_nonneg _) geom_size_pos.le, geom_size_square,
    Complex.sq_norm, Complex.normSq_apply]
  norm_num [phase, a, pow_succ, Complex.div_re, Complex.div_im, Complex.normSq_apply]

theorem seed_deg : 2 ≤ seed.natDegree := by
  rw [seed, natDegree_C_mul (inv_ne_zero geom_size_cast), natDegree_X_pow_add_C]
  decide

theorem seed_reg : ∀ z, 1 ≤ ‖seed.eval z‖ → seed.derivative.eval z ≠ 0 := by
  intro z hz
  have hne : z ≠ 0 := by
    rintro rfl
    have h36 : (36:ℝ) < size := by
      rw [← sq_lt_sq₀ (by norm_num) geom_size_pos.le, geom_size_square]
      norm_num
    rw [seed_norm, le_div_iff₀ geom_size_pos, one_mul] at hz
    norm_num [phase, norm_mul] at hz
    exact h36.not_ge hz
  simp [seed, geom_size_pos.ne', hne]
  norm_num

private lemma geom_phase_le (z : ℂ) (hz : z ∈ K) : ‖phase z‖ ≤ size := by
  change ‖seed.eval z‖ ≤ 1 at hz
  rwa [seed_norm, div_le_iff₀ geom_size_pos, one_mul] at hz

theorem den_bound (z : ℂ) (hz : z ∈ K) : ‖den z - (1297:ℂ)‖ ≤ 1296.9 := by
  have he : den z - 1297 = 36*I*phase z := by
    unfold den phase
    linear_combination (-1296 : ℂ) * Complex.I_sq
  calc
    _ = 36 * ‖phase z‖ := by rw [he]; norm_num [norm_mul]
    _ ≤ 36 * size := mul_le_mul_of_nonneg_left (geom_phase_le z hz) (by norm_num)
    _ ≤ 1296.9 := by
      rw [← sq_le_sq₀ (mul_nonneg (by norm_num) geom_size_pos.le) (by norm_num),
        mul_pow, geom_size_square]
      norm_num

theorem den_ne (z : ℂ) (hz : z ∈ K) : den z ≠ 0 := by
  intro he
  have h := den_bound z hz
  rw [he, zero_sub, norm_neg] at h
  norm_num at h

private lemma geom_d_ne : d ≠ 0 := by
  intro he
  have hh := congrArg Complex.re he
  norm_num [d] at hh

theorem root_d_ne : rootFactor d ≠ 0 :=
  Complex.cpow_ne_zero_iff.mpr (.inl geom_d_ne)

private lemma geom_cube_root (u : ℂ) : rootFactor u ^ 3 = u⁻¹ := by
  rw [rootFactor, ← Complex.cpow_mul_nat,
    show (-1 / 3 : ℂ) * ↑(3:ℕ) = -1 by norm_num, Complex.cpow_neg_one]

theorem w_cube (z : ℂ) (hz : z ∈ K) : w z ^ 3 * den z = d*z^3 := by
  rw [w, div_pow, mul_pow, geom_cube_root, geom_cube_root, div_inv_eq_mul]
  have he := den_ne z hz
  field_simp

/-- The cubic Möbius identity compares the two domain-defining functions
without a branch calculation for the inverse cube root. -/
private lemma geom_balance (z : ℂ) (hz : z ∈ K) :
    (‖w z‖^6 - 1) * ‖den z‖^2 = ‖phase z‖^2 - size^2 := by
  have h : ‖d*z^3‖^2 - ‖den z‖^2 = ‖phase z‖^2 - size^2 := by
    rw [geom_size_square]
    unfold d den phase
    generalize z^3 = u
    simp only [Complex.sq_norm, Complex.normSq_apply]
    norm_num [Complex.mul_re, Complex.mul_im]
    ring
  rw [← h, ← w_cube z hz, norm_mul, norm_pow, mul_pow, ← pow_mul,
    sub_mul, one_mul]

theorem w_bound (z : ℂ) (hz : z ∈ K) : ‖w z‖ ≤ 1 := by
  by_contra! h
  have h₁ : 1 < ‖w z‖ ^ 6 := one_lt_pow₀ h (by decide)
  have hp := mul_pos (sub_pos.mpr h₁) (sq_pos_of_pos (norm_pos_iff.mpr (den_ne z hz)))
  rw [geom_balance z hz, sub_pos, sq_lt_sq₀ geom_size_pos.le (norm_nonneg _)] at hp
  exact hp.not_ge (geom_phase_le z hz)

theorem w_rim (z : ℂ) (hz : z ∈ rim) : ‖w z‖ = 1 := by
  change ‖seed.eval z‖ = 1 at hz
  have hz' : z ∈ K := hz.le
  rw [seed_norm, div_eq_iff geom_size_pos.ne', one_mul] at hz
  have he := geom_balance z hz'
  rw [hz, sub_self] at he
  have hp := (mul_eq_zero.mp he).resolve_right
    (pow_ne_zero _ (norm_ne_zero_iff.mpr (den_ne z hz')))
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 6 ≠ 0)).mp
    ((sub_eq_zero.mp hp).trans (one_pow 6).symm)

theorem w_inner : ‖w a‖ < 1 := by
  by_contra! h
  have hs := seed_in
  have ha : a ∈ K := hs.le
  rw [seed_norm, div_lt_iff₀ geom_size_pos, one_mul] at hs
  have h₁ : 1 ≤ ‖w a‖ ^ 6 := one_le_pow₀ h
  have hp := mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg ‖den a‖)
  rw [geom_balance a ha, sub_nonneg, sq_le_sq₀ geom_size_pos.le (norm_nonneg _)] at hp
  exact hs.not_ge hp

theorem w_one : w 1 = 1 := by
  have hd : den 1 = d := by simp [den, d]
  rw [w, hd, one_mul, div_self root_d_ne]

theorem w_unique (z : ℂ) (hz : z ∈ K) (h : w z = 1) : z = 1 := by
  have he := w_cube z hz
  rw [h, one_pow, one_mul, d, den] at he
  have hz₃ : z^3 = 1 := by linear_combination -he
  have hd : den z = d := by simp [den, hz₃, d]
  rw [w, hd, mul_div_cancel_right₀ _ root_d_ne] at h
  exact h

end CubicSeed

namespace CubicSeed
open Complex

private lemma blas_balance (r : ℝ) (z : ℂ) :
    ‖1 - r*z‖^2 - ‖z - r‖^2 = (1-r^2) * (1-‖z‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

private lemma blas_denom_pos (r : ℝ) (hr : 0 < r) (hr' : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 < ‖1 - r*z‖ := by
  rw [norm_pos_iff]
  intro he
  have he' := congrArg norm (sub_eq_zero.mp he)
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at he'
  have hp : r * ‖z‖ ≤ r := mul_le_of_le_one_right hr.le hz
  exact (hp.trans_lt hr').ne he'.symm

theorem blas_rim (r : ℝ) (hr : 0 < r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖blas r z‖ = 1 := by
  have hd := blas_denom_pos r hr hr' hz.le
  have he := blas_balance r z
  rw [hz, one_pow, sub_self, mul_zero, sub_eq_zero] at he
  rw [blas, norm_div, div_eq_iff hd.ne', one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) hd.le).mp he.symm

theorem blas_in (r : ℝ) (hr : 0 < r) (hr' : r < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖blas r z‖ < 1 := by
  have hd := blas_denom_pos r hr hr' hz.le
  rw [blas, norm_div, div_lt_iff₀ hd, one_mul, ← sq_lt_sq₀ (norm_nonneg _) hd.le,
    ← sub_pos, blas_balance]
  exact mul_pos (sub_pos.mpr (by nlinarith)) (sub_pos.mpr (by nlinarith [norm_nonneg z]))

end CubicSeed

namespace CubicSeed
open Set Filter Polynomial Complex
open scoped Topology NNReal

/-- On any smaller closed disk the Cauchy power series gives a sequence
of polynomial approximants, by compactness and local uniform convergence. -/
theorem approx_disk (f : ℂ → ℂ) (c : ℂ) (r R : ℝ) (hr : 0 < r) (h : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R)) :
    PApproximable (Metric.closedBall c r) f := by
  obtain ⟨t, hrt, htR⟩ := exists_between h
  let ρ : ℝ≥0 := ⟨t, (hr.trans hrt).le⟩
  have hd : DifferentiableOn ℂ f (Metric.closedBall c ρ) :=
    hf.mono (Metric.closedBall_subset_ball htR)
  have hu := (hd.hasFPowerSeriesOnBall (R := ρ) (hr.trans hrt)).tendstoLocallyUniformlyOn'
  rw [Metric.eball_coe] at hu
  have hu' := (tendstoLocallyUniformlyOn_iff_forall_isCompact Metric.isOpen_ball).mp hu
    (Metric.closedBall c r) (Metric.closedBall_subset_ball hrt) (isCompact_closedBall c r)
  let p := cauchyPowerSeries f c ρ
  refine ⟨fun n => ∑ k ∈ Finset.range n, (X - C c) ^ k * C (p.coeff k), ?_⟩
  refine hu'.congr (Eventually.of_forall fun n z _ => ?_)
  simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul, eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_C, eval_X, p]

/-- Polynomial approximation is stable under composition on compact sets.
For each outer polynomial choose one sufficiently accurate inner polynomial. -/
theorem PApproximable.comp {S T : Set ℂ} {f g : ℂ → ℂ} (hg : PApproximable T g)
    (hf : PApproximable S f) (h : MapsTo f S T) (hs : IsCompact S) (hc : ContinuousOn f S) :
    PApproximable S (g ∘ f) := by
  obtain ⟨p, hp⟩ := hg
  obtain ⟨q, hq⟩ := hf
  have pick (n : ℕ) : ∃ k : ℕ, ∀ z ∈ S,
      dist ((p n).eval (f z)) ((p n).eval ((q k).eval z)) < 1 / ((n:ℝ) + 1) := by
    have he : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    have hu := (hs.image_of_continuousOn hc).uniformContinuousAt_of_continuousAt
      (fun z => (p n).eval z) (fun z _ => (p n).continuous.continuousAt)
      (Metric.dist_mem_uniformity he)
    obtain ⟨k, hk⟩ := (hq _ hu).exists
    exact ⟨k, fun z hz => hk z hz (mem_image_of_mem f hz)⟩
  choose k hk using pick
  refine ⟨fun n => (p n).comp (q (k n)), Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have he := half_pos hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hp _ he,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with n hn hn'
  intro z hz
  rw [Function.comp_apply, eval_comp]
  exact lt_of_le_of_lt (dist_triangle _ ((p n).eval (f z)) _)
    ((add_lt_add (hn _ (h hz)) ((hk n z hz).trans hn')).trans_eq (add_halves ε))

end CubicSeed

namespace CubicSeed
open Set Filter Polynomial Complex Metric
open scoped Topology

private theorem PApproximable.leftPoly {S : Set ℂ} {f : ℂ → ℂ} (hf : PApproximable S f)
    (hs : IsCompact S) (p : Poly) : PApproximable S (fun z => p.eval z * f z) := by
  obtain ⟨q, hq⟩ := hf
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuousOn p.continuous.continuousOn
  let B := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨fun n => p * q n, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hq _ (div_pos hε hB)] with n hn
  intro z hz
  rw [eval_mul, dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((hM z hz).trans (le_max_left M 1))
    dist_nonneg)
  rw [mul_comm]
  exact (lt_div_iff₀ hB).mp (hn z hz)

private theorem root_diff_disk :
    DifferentiableOn ℂ rootFactor (ball (1297:ℂ) 1297) := by
  apply differentiableOn_id.cpow_const
  intro z hz
  apply mem_slitPlane_iff.mpr
  left
  have h : (1297-z).re < 1297 := by
    refine lt_of_le_of_lt (re_le_norm _) ?_
    rw [← dist_eq_norm, dist_comm]
    exact mem_ball.mp hz
  rw [sub_re, re_ofNat] at h
  change 0 < z.re
  linarith

private theorem blas_diff_disk (r : ℝ) (hr : 0 < r) :
    DifferentiableOn ℂ (blas r) (ball 0 r⁻¹) := by
  have hd (z : ℂ) (hz : z ∈ ball (0:ℂ) r⁻¹) : 1 - r*z ≠ 0 := by
    have hu : ‖z‖ < r⁻¹ := by simpa using mem_ball.mp hz
    have hv : ‖(r:ℂ)*z‖ < 1 := by
      rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_lt_mul_of_pos_left hu hr).trans_eq (mul_inv_cancel₀ hr.ne')
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hv
    exact lt_irrefl _ hv
  unfold blas
  exact (differentiableOn_id.sub (differentiableOn_const (r:ℂ))).div
    ((differentiableOn_const (1:ℂ)).sub ((differentiableOn_const (r:ℂ)).mul differentiableOn_id)) hd

/-- Both non-polynomial factors can be approximated on round disks in their
own variables. The strict disk bounds persist on a compact neighborhood of K. -/
theorem model_approx (r : ℝ) (hr : 0 < r) (hr' : r < 1) (hK : IsCompact K)
    (hden : ∀ z ∈ K, ‖den z - (1297:ℂ)‖ ≤ 1296.9) (hw : ∀ z ∈ K, ‖w z‖ ≤ 1) :
    ∃ S : Set ℂ, K ⊆ interior S ∧ PApproximable S (model r) := by
  obtain ⟨t, ht, ht'⟩ := exists_between ((one_lt_inv₀ hr).mpr hr')
  have hc : Continuous den := by unfold den; fun_prop
  let U := den ⁻¹' ball (1297:ℂ) 1296.95
  have ho : IsOpen U := isOpen_ball.preimage hc
  have hmap : MapsTo den U (ball (1297:ℂ) 1297) := by
    intro z hz
    exact ball_subset_ball (by norm_num : (1296.95:ℝ) ≤ 1297) hz
  have hcw : ContinuousOn w U := by
    have hg := root_diff_disk.continuousOn.comp hc.continuousOn hmap
    exact (continuousOn_id.mul hg).div_const _
  have hu : K ⊆ U ∩ w ⁻¹' ball (0:ℂ) t := by
    intro z hz
    constructor
    · change den z ∈ ball (1297:ℂ) 1296.95
      rw [mem_ball, dist_eq_norm]
      exact (hden z hz).trans_lt (by norm_num)
    · change w z ∈ ball (0:ℂ) t
      rw [mem_ball, dist_zero_right]
      exact (hw z hz).trans_lt ht
  obtain ⟨S, hs, hks, hsu⟩ := exists_compact_between hK
    (hcw.isOpen_inter_preimage ho isOpen_ball) hu
  have hpd : PApproximable S den := by
    refine ⟨fun _ => 1 + C (36*I)*X^3, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
    intro ε hε
    exact Eventually.of_forall fun _ z _ => by simpa [den] using hε
  have hroot := approx_disk rootFactor 1297 1296.95 1297
    (by norm_num) (by norm_num) root_diff_disk
  have hpr := hroot.comp hpd (fun _ hz => ball_subset_closedBall (hsu hz).1) hs hc.continuousOn
  have hpw : PApproximable S w := by
    have hp := hpr.leftPoly hs (X * C (rootFactor d)⁻¹)
    unfold w
    simpa only [eval_mul, eval_X, eval_C, Function.comp_apply, div_eq_mul_inv,
      mul_right_comm] using hp
  have hbl := approx_disk (blas r) 0 t r⁻¹ (lt_trans zero_lt_one ht) ht' (blas_diff_disk r hr)
  have hpb := hbl.comp hpw (fun _ hz => ball_subset_closedBall (hsu hz).2)
    hs (hcw.mono fun _ hz => (hsu hz).1)
  refine ⟨S, hks, ?_⟩
  have eq : model r = fun z => (X - C a).eval z * blas r (w z) := by
    funext z
    have hz : (X - C a).eval z = z - a :=
      (Polynomial.eval_sub X (C a) z).trans (congrArg₂ (· - ·) (eval_X : X.eval z = z) eval_C)
    rw [hz]
    rfl
  rw [eq]
  exact hpb.leftPoly hs (X - C a)

end CubicSeed

namespace CubicSeed
open Set Filter Polynomial Complex
open scoped Topology

/-! Add a high power of the seed.  The factor 1/(n+1) makes its derivative
exactly the nth power times the derivative of the seed. -/
private noncomputable def perturb (p : Poly) (n : ℕ) : Poly :=
  p + C ((↑(n+1 : ℕ) : ℂ)⁻¹) * seed ^ (n+1)

private lemma perturb_der (p : Poly) (n : ℕ) (z : ℂ) :
    (perturb p n).derivative.eval z =
      p.derivative.eval z + seed.eval z ^ n * seed.derivative.eval z := by
  have hn : (↑(n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  simp only [perturb, map_add, derivative_C_mul, derivative_pow, Nat.add_sub_cancel,
    eval_add, eval_mul, eval_C, eval_pow, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private lemma perturb_degree (p : Poly) (hd : 2 ≤ seed.natDegree)
    {n : ℕ} (hn : p.natDegree < n) : 2 ≤ (perturb p n).degree := by
  have hc : (↑(n+1 : ℕ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
  have h : p.natDegree < (C ((↑(n+1 : ℕ) : ℂ)⁻¹) * seed ^ (n+1)).natDegree := by
    rw [natDegree_C_mul hc, natDegree_pow]
    nlinarith
  have h' : 2 ≤ (perturb p n).natDegree := by
    rw [perturb, natDegree_add_eq_right_of_natDegree_lt h, natDegree_C_mul hc, natDegree_pow]
    nlinarith
  rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (show 0 < (perturb p n).natDegree by omega))]
  exact_mod_cast h'

/-- Outside a common compact set the added derivative dominates the fixed one,
even at the smallest exponent used in the construction. -/
private lemma perturb_compact (p : Poly) (hd : 2 ≤ seed.natDegree) :
    ∃ S : Set ℂ, IsCompact S ∧ ∀ n, p.natDegree < n → ∀ z : ℂ,
      (perturb p n).derivative.eval z = 0 → z ∈ S := by
  let m := p.natDegree + 1
  have hs : 0 < seed.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  have hs' : 0 < seed.derivative.degree := natDegree_pos_iff_degree_pos.mp (by
    rw [natDegree_derivative]; omega)
  have h : p.derivative.degree < (seed ^ m).degree := by
    apply Polynomial.degree_lt_degree
    rw [natDegree_derivative, natDegree_pow]
    dsimp [m]
    nlinarith [Nat.sub_le p.natDegree 1]
  have h1 : ∀ᶠ z in Bornology.cobounded ℂ, 1 ≤ ‖seed.eval z‖ :=
    (seed.tendsto_norm_atTop hs tendsto_norm_cobounded_atTop).eventually (eventually_ge_atTop 1)
  have h2 : ∀ᶠ z in Bornology.cobounded ℂ, 1 ≤ ‖seed.derivative.eval z‖ :=
    (seed.derivative.tendsto_norm_atTop hs' tendsto_norm_cobounded_atTop).eventually
      (eventually_ge_atTop 1)
  have h3 : ∀ᶠ z in Bornology.cobounded ℂ, ‖p.derivative.eval z‖ < ‖(seed ^ m).eval z‖ := by
    apply (Polynomial.isLittleO_cobounded_of_degree_lt h).eventuallyLT_norm_of_eventually_pos
    filter_upwards [h1] with z hz
    rw [eval_pow, norm_pow]
    exact pow_pos (lt_of_lt_of_le zero_lt_one hz) m
  have h4 : ∀ᶠ z in cocompact ℂ, ∀ n, p.natDegree < n →
      (perturb p n).derivative.eval z ≠ 0 := by
    rw [← Metric.cobounded_eq_cocompact]
    filter_upwards [h1, h2, h3] with z hz hz' hz3
    intro n hn he
    rw [perturb_der, add_eq_zero_iff_eq_neg] at he
    rw [eval_pow, norm_pow, he, norm_neg, norm_mul, norm_pow] at hz3
    exact hz3.not_ge ((pow_le_pow_right₀ hz (show m ≤ n from hn)).trans
      (le_mul_of_one_le_right (by positivity) hz'))
  obtain ⟨S, hS, hsub⟩ := mem_cocompact.mp h4
  refine ⟨S, hS, ?_⟩
  intro n hn z hz
  by_contra hnot
  exact hsub (show z ∈ Sᶜ from hnot) n hn hz

private lemma tendsto_varying_power {f : ℕ → ℂ} {u : ℂ} {N : ℕ → ℕ}
    (hf : Tendsto f atTop (𝓝 u)) (hu : ‖u‖ < 1) (hN : Tendsto N atTop atTop) :
    Tendsto (fun i => f i ^ N i) atTop (𝓝 0) := by
  obtain ⟨r, hr, hr'⟩ := exists_between hu
  have hr0 := (norm_nonneg _).trans hr.le
  refine squeeze_zero_norm' ?_ ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr').comp hN)
  filter_upwards [hf.norm.eventually (gt_mem_nhds hr)] with i hi
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hi) _

/-- In the open sublevel set the added derivative decays to zero.  In
the open exterior, divide instead by the power of the seed.  Either
case would force a forbidden critical point at the limit. -/
private lemma critical_rim (p : Poly)
    (he : ∀ z, 1 ≤ ‖seed.eval z‖ → seed.derivative.eval z ≠ 0)
    (hp : ∀ z ∈ K, p.derivative.eval z ≠ 0)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {z : ℕ → ℂ} {c : ℂ}
    (hz : Tendsto z atTop (𝓝 c))
    (hc : ∀ i, p.derivative.eval (z i) + seed.eval (z i) ^ N i * seed.derivative.eval (z i) = 0) :
    c ∈ rim := by
  have hq := (seed.continuous.tendsto c).comp hz
  have hq' := (seed.derivative.continuous.tendsto c).comp hz
  have hp' := (p.derivative.continuous.tendsto c).comp hz
  rcases lt_trichotomy ‖seed.eval c‖ 1 with hlt | heq | hgt
  · have hpow := tendsto_varying_power hq hlt hN
    have h := tendsto_nhds_unique_of_eventuallyEq (hp'.add (hpow.mul hq'))
      (tendsto_const_nhds (x := (0 : ℂ))) (Eventually.of_forall hc)
    exact (hp c hlt.le (by simpa using h)).elim
  · exact heq
  · have hnz : seed.eval c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hgt)
    have hpow := tendsto_varying_power (hq.inv₀ hnz)
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt) hN
    have h : 0 * p.derivative.eval c + seed.derivative.eval c = 0 := by
      refine tendsto_nhds_unique_of_eventuallyEq ((hpow.mul hp').add hq') tendsto_const_nhds ?_
      filter_upwards [hq.eventually_ne hnz] with i hi
      change seed.eval (z i) ≠ 0 at hi
      have hh := congrArg (fun x => (seed.eval (z i) ^ N i)⁻¹ * x) (hc i)
      simpa only [Function.comp_apply, inv_pow, mul_add, inv_mul_cancel_left₀ (pow_ne_zero (N i) hi),
        mul_zero] using hh
    exact (he c hgt.le (by simpa using h)).elim

/-- At a critical point on a converging sequence, the powers themselves
have a finite limit because the derivative equation determines them. -/
private lemma critical_power (p : Poly)
    {N : ℕ → ℕ} {z : ℕ → ℂ} {c : ℂ} (hz : Tendsto z atTop (𝓝 c))
    (hreg : seed.derivative.eval c ≠ 0)
    (hc : ∀ i, p.derivative.eval (z i) + seed.eval (z i) ^ N i * seed.derivative.eval (z i) = 0) :
    Tendsto (fun i => seed.eval (z i) ^ N i) atTop
      (𝓝 (-p.derivative.eval c / seed.derivative.eval c)) := by
  have hp' := (p.derivative.continuous.tendsto c).comp hz
  have hq' := (seed.derivative.continuous.tendsto c).comp hz
  refine (hp'.neg.div hq' hreg).congr' ?_
  filter_upwards [hq'.eventually_ne hreg] with i hi
  apply (div_eq_iff hi).mpr
  exact (neg_eq_iff_add_eq_zero.mpr (hc i))

private lemma perturb_value (p : Poly)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {z : ℕ → ℂ} {c b : ℂ}
    (hz : Tendsto z atTop (𝓝 c))
    (hb : Tendsto (fun i => seed.eval (z i) ^ N i) atTop (𝓝 b)) :
    Tendsto (fun i => (perturb p (N i)).eval (z i)) atTop (𝓝 (p.eval c)) := by
  have hscale : Tendsto (fun i => (↑(N i + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp ((tendsto_add_atTop_nat 1).comp hN)
  have hq := (seed.continuous.tendsto c).comp hz
  have hp := (p.continuous.tendsto c).comp hz
  simpa only [perturb, eval_add, eval_mul, eval_C, eval_pow, pow_succ,
    Function.comp_apply, zero_mul, add_zero] using hp.add (hscale.mul (hb.mul hq))

theorem power_transfer (p : Poly) (ha : ‖seed.eval a‖ < 1)
    (hd : 2 ≤ seed.natDegree)
    (he : ∀ z, 1 ≤ ‖seed.eval z‖ → seed.derivative.eval z ≠ 0)
    (hp : ∀ z ∈ K, p.derivative.eval z ≠ 0)
    (hm : ∀ z ∈ rim, ‖a-z‖ * ‖p.derivative.eval a‖ < ‖p.eval a - p.eval z‖) :
    ∃ q : Poly, 2 ≤ q.degree ∧ ∀ c : ℂ, q.derivative.eval c = 0 →
      ‖q.derivative.eval a‖ < ‖q.eval a - q.eval c‖ / ‖a - c‖ := by
  by_contra! h
  let M : ℕ → ℕ := fun i => i + (p.natDegree + 1)
  have hM : Tendsto M atTop atTop := tendsto_add_atTop_nat _
  have hlarge (i : ℕ) : p.natDegree < M i := by dsimp [M]; omega
  choose z hz hbad using fun i : ℕ => h (perturb p (M i)) (perturb_degree p hd (hlarge i))
  obtain ⟨S, hS, hbound⟩ := perturb_compact p hd
  obtain ⟨c, _, φ, hφ, hzlim⟩ := hS.tendsto_subseq (fun i => hbound (M i) (hlarge i) (z i) (hz i))
  let N := M ∘ φ
  let y := z ∘ φ
  have hN : Tendsto N atTop atTop := hM.comp hφ.tendsto_atTop
  have hc (i : ℕ) : p.derivative.eval (y i) + seed.eval (y i) ^ N i *
      seed.derivative.eval (y i) = 0 := by
    rw [← perturb_der]
    exact hz (φ i)
  have hrim := critical_rim p he hp hN hzlim hc
  have hreg := he c (le_of_eq (show 1 = ‖seed.eval c‖ from Eq.symm hrim))
  have hpz := perturb_value p hN hzlim (critical_power p hzlim hreg hc)
  have ha0 : Tendsto (fun i => seed.eval a ^ N i) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).comp hN
  have hpa := perturb_value p hN (z := fun _ => a) tendsto_const_nhds ha0
  have hpa' : Tendsto (fun i => (perturb p (N i)).derivative.eval a) atTop
      (𝓝 (p.derivative.eval a)) := by
    simpa only [perturb_der, zero_mul, add_zero] using
      (tendsto_const_nhds (x := p.derivative.eval a)).add
        (ha0.mul (tendsto_const_nhds (x := seed.derivative.eval a)))
  have hac : a ≠ c := by
    rintro rfl
    exact ha.ne hrim
  have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr hac)
  have hh : ‖p.eval a - p.eval c‖ / ‖a-c‖ ≤ ‖p.derivative.eval a‖ :=
    le_of_tendsto_of_tendsto ((hpa.sub hpz).norm.div
      (((tendsto_const_nhds (x := a)).sub hzlim).norm) hpos.ne') hpa'.norm
      (Eventually.of_forall (fun i => hbad (φ i)))
  exact (hm c hrim).not_ge (by rw [mul_comm]; exact (div_le_iff₀ hpos).mp hh)

end CubicSeed


namespace CubicSeed
open Set Filter Polynomial Complex
open scoped Topology

lemma compactK (h : 2 ≤ seed.natDegree) : IsCompact K := by
  have hp := seed.isProperMap_eval (natDegree_pos_iff_degree_pos.mp (by omega))
  have he : K = seed.eval ⁻¹' Metric.closedBall 0 1 := by
    ext z
    simp [K, Metric.mem_closedBall]
  rw [he]
  exact hp.isCompact_preimage (isCompact_closedBall _ _)

lemma rim_subset : rim ⊆ K := fun _ h => le_of_eq h

lemma compact_rim (h : IsCompact K) : IsCompact rim :=
  h.of_isClosed_subset (isClosed_eq seed.continuous.norm continuous_const) rim_subset

/-- A local condition in both variables persists uniformly over a compact set. -/
lemma uniform_eventually {α : Type*} {l : Filter α} {S : Set ℂ} (hS : IsCompact S)
    {P : α → ℂ → Prop}
    (h : ∀ z ∈ S, ∀ᶠ y in l ×ˢ 𝓝 z, y.2 ∈ S → P y.1 y.2) :
    ∀ᶠ i in l, ∀ z ∈ S, P i z := by
  classical
  have hp (z : S) : ∃ U : Set ℂ, IsOpen U ∧ z.val ∈ U ∧
      ∀ᶠ i in l, ∀ y ∈ U, y ∈ S → P i y := by
    obtain ⟨a,ha,b,hb,hab⟩ := eventually_prod_iff.mp (h z z.property)
    obtain ⟨U,hU,ho,hu⟩ := eventually_nhds_iff.mp hb
    exact ⟨U,ho,hu,ha.mono fun i hi y hy => hab hi (hU _ hy)⟩
  choose U hu hz hb using hp
  obtain ⟨t,ht⟩ := hS.elim_finite_subcover U hu
    (fun z h => mem_iUnion.mpr ⟨⟨z,h⟩,hz ⟨z,h⟩⟩)
  have hh : ∀ᶠ i in l, ∀ z ∈ t, ∀ y ∈ U z, y ∈ S → P i y :=
    (eventually_all_finset t).mpr fun z _ => hb z
  filter_upwards [hh] with i hi
  intro y hy
  obtain ⟨z,hzt,hz'⟩ := mem_iUnion₂.mp (ht hy)
  exact hi z hzt y hz' hy

lemma loc_joint {p : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (h : TendstoLocallyUniformlyOn p f atTop U) (hp : ∀ i, Continuous (p i))
    (hu : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    Tendsto (fun y : ℕ × ℂ => p y.1 y.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) := by
  have hc : ContinuousAt f z :=
    (h.continuousOn (Eventually.of_forall (fun i => (hp i).continuousOn)).frequently).continuousAt
      (hu.mem_nhds hz)
  have hj := (tendstoLocallyUniformlyOn_iff_forall_tendsto.mp h) z hz
  rw [hu.nhdsWithin_eq hz] at hj
  exact (hc.tendsto.comp tendsto_snd).congr_uniformity hj

theorem obtain_polynomial {f : ℂ → ℂ} {S : Set ℂ} (hS : K ⊆ interior S)
    (h : PApproximable S f) (hK : IsCompact K) (ha : a ∈ K)
    (hd : ∀ z ∈ K, deriv f z ≠ 0)
    (hb : ∀ z ∈ rim, ‖a-z‖ * ‖deriv f a‖ < ‖f a - f z‖) :
    ∃ p : Poly, (∀ z ∈ K, p.derivative.eval z ≠ 0) ∧
      (∀ z ∈ rim, ‖a-z‖ * ‖p.derivative.eval a‖ < ‖p.eval a - p.eval z‖) := by
  obtain ⟨p,hp⟩ := h
  have h0 := hp.tendstoLocallyUniformlyOn.mono interior_subset
  have h1 : TendstoLocallyUniformlyOn (fun n z => (p n).derivative.eval z)
      (deriv f) atTop (interior S) := by
    have h' := h0.deriv (Eventually.of_forall fun n z _ =>
      ((p n).hasDerivAt z).differentiableAt.differentiableWithinAt) isOpen_interior
    simpa only [Function.comp_def, show ∀ n, deriv (fun z => (p n).eval z) =
      (fun z => (p n).derivative.eval z) from fun n => funext fun _ => (p n).deriv] using h'
  have hj0 := fun z hz => loc_joint h0 (fun i => (p i).continuous) isOpen_interior (hS (a:=z) hz)
  have hj1 := fun z hz => loc_joint h1 (fun i => (p i).derivative.continuous)
    isOpen_interior (hS (a:=z) hz)
  have hn : ∀ᶠ i in atTop, ∀ z ∈ K, (p i).derivative.eval z ≠ 0 := by
    apply uniform_eventually hK
    intro z hz
    exact ((hj1 z hz).eventually_ne (hd z hz)).mono fun _ h _ => h
  have hm : ∀ᶠ i in atTop, ∀ z ∈ rim,
      ‖a-z‖ * ‖(p i).derivative.eval a‖ < ‖(p i).eval a - (p i).eval z‖ := by
    apply uniform_eventually (compact_rim hK)
    intro z hz
    have ht : Tendsto (fun y : ℕ × ℂ => (y.1,a)) (atTop ×ˢ 𝓝 z) (atTop ×ˢ 𝓝 a) :=
      tendsto_fst.prodMk tendsto_const_nhds
    have hleft := (tendsto_const_nhds (x:=a) |>.sub
      (tendsto_snd (f:=atTop (α:=ℕ)) (g:=𝓝 z))).norm.mul ((hj1 a ha).comp ht).norm
    have hright := (((hj0 a ha).comp ht).sub (hj0 z (rim_subset hz))).norm
    exact (hleft.eventually_lt hright (hb z hz)).mono fun _ h _ => h
  obtain ⟨n,hn',hm'⟩ := (hn.and hm).exists
  exact ⟨p n,hn',hm'⟩

end CubicSeed


namespace CubicSeed
open Set Filter Polynomial Complex
open scoped Topology

lemma d_ne : d ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [d] at this

lemma deriv_den (z : ℂ) : HasDerivAt den (108*I*z^2) z := by
  convert (((hasDerivAt_id' z).pow 3).const_mul (36*I)).const_add 1 using 1 <;> try rfl
  norm_num
  ring

lemma den_slit {z : ℂ} (h : ‖den z - (1297:ℂ)‖ ≤ 1296.9) : den z ∈ slitPlane := by
  rw [← norm_neg,neg_sub] at h
  have hh := (Complex.re_le_norm _).trans h
  rw [Complex.mem_slitPlane_iff]
  left
  norm_num at hh
  linarith

lemma den_one : den 1 = d := by simp [den,d]

lemma den_good : den 1 ∈ slitPlane := by
  rw [den_one,Complex.mem_slitPlane_iff]
  left
  norm_num [d]

lemma root_deriv {z : ℂ} (h : den z ∈ slitPlane) :
    HasDerivAt (fun x => rootFactor (den x))
      (-36*I*z^2 * rootFactor (den z) / den z) z := by
  have hn : den z ≠ 0 := Complex.slitPlane_ne_zero h
  have hh := (deriv_den z).cpow_const (c:=(-1/3:ℂ)) h
  rw [Complex.cpow_sub _ _ hn, Complex.cpow_one] at hh
  convert hh using 1 <;> try rfl
  unfold rootFactor
  ring

lemma w_deriv {z : ℂ} (h : den z ∈ slitPlane) :
    HasDerivAt w (w1 z) z := by
  have hn : den z ≠ 0 := Complex.slitPlane_ne_zero h
  have hh := ((hasDerivAt_id' z).mul (root_deriv h)).div_const (rootFactor d)
  convert hh using 1 <;> try rfl
  unfold w1
  have hd : rootFactor d ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl d_ne)
  field_simp
  unfold den
  ring

lemma w1_one : w1 1 = 1/d := by
  have hd : rootFactor d ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl d_ne)
  rw [w1,den_one,div_self hd]

lemma j_one : j 1 = -1/12 := by
  rw [j,w1_one,show 1-a = -d/12 by unfold a d; ring]
  have := d_ne
  field_simp

lemma w1_deriv_one : HasDerivAt w1 (-144*I/d^2) 1 := by
  have hd : rootFactor d ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl d_ne)
  have hd' := d_ne
  have hz : den 1 ≠ 0 := den_one.symm ▸ hd'
  have hh := ((root_deriv den_good).div_const (rootFactor d)).div (deriv_den 1) hz
  convert hh using 1 <;> try rfl
  rw [den_one]
  field_simp
  ring

lemma j_deriv_one : HasDerivAt j ((1+12*I)/d) 1 := by
  have hh := ((hasDerivAt_id' (1:ℂ)).sub_const a).mul w1_deriv_one
  convert hh using 1 <;> try rfl
  rw [w1_one,show 1-a = -d/12 by unfold a d; ring]
  have := d_ne
  field_simp
  ring

/-- The real part of the divided slope of j with respect to w is positive near 1. -/
lemma local_slope (ho : w 1 = 1) :
    ∀ᶠ z in 𝓝 (1:ℂ), w z ≠ 1 → 0 < ((j z + 1/12)/(w z-1)).re := by
  have hw := (w_deriv den_good).tendsto_slope
  rw [w1_one] at hw
  have hd' := d_ne
  have h := j_deriv_one.tendsto_slope.div hw (by exact div_ne_zero one_ne_zero hd')
  have he : ((1+12*I)/d)/(1/d) = 1+12*I := by field_simp
  rw [he] at h
  have hl := (Complex.continuous_re.continuousAt.tendsto.comp h).eventually_const_lt
    (show 0 < (1+12*I).re by norm_num)
  have hh := eventually_nhdsWithin_iff.mp hl
  filter_upwards [hh] with z hz
  intro hwz
  have hn : z ≠ 1 := fun h => hwz (h.symm ▸ ho)
  have hu := hz hn
  change 0 < (slope j 1 z / slope w 1 z).re at hu
  rw [slope_def_field,slope_def_field,ho,j_one,neg_div,sub_neg_eq_add,
    div_div_div_cancel_right₀ (sub_ne_zero.mpr hn)] at hu
  exact hu

end CubicSeed


namespace CubicSeed
open Set Filter Polynomial Complex
open scoped Topology

noncomputable def critical (r : ℝ) (z : ℂ) : ℂ :=
  (w z-r)*(1-r*w z)+(1-(r:ℂ)^2)*j z

/-- Dividing by w-1 exhibits a strict real-part obstruction. -/
lemma critical_near {r : ℝ} (hl : 9/10 < r) (hr : r < 1) {z : ℂ}
    (hw : ‖w z‖ ≤ 1) (hu : w z = 1 → z = 1)
    (hs : w z ≠ 1 → 0 < ((j z + 1/12)/(w z-1)).re) : critical r z ≠ 0 := by
  let δ := (1-r)^2
  let B := 1-r^2
  let A := δ-B/12
  have hp : 0 < r := by linarith
  have hd : 0 < δ := sq_pos_of_ne_zero (sub_pos.mpr hr).ne'
  have hb : 0 < B := by unfold B; nlinarith
  have ha : A < 0 := by
    unfold A δ B
    nlinarith [mul_pos (show 0 < 13*r-11 by linarith) (sub_pos.mpr hr)]
  let x := w z - 1
  have he : critical r z =
      -(r:ℂ)*x^2 + (δ:ℂ)*x + (B:ℂ)*(j z + 1/12) + (A:ℂ) := by
    unfold critical x A B δ
    push_cast
    ring
  intro h
  rw [he] at h
  by_cases h0 : w z = 1
  · have hx : x = 0 := sub_eq_zero.mpr h0
    rw [hx,hu h0,j_one] at h
    have hA : (A:ℂ) = 0 := by simpa [neg_div] using h
    exact ha.ne (Complex.ofReal_eq_zero.mp hA)
  have hn : x ≠ 0 := sub_ne_zero.mpr h0
  have hlin : (r:ℂ)*x =
      (δ:ℂ) + (B:ℂ)*((j z + 1/12)/x) + (A:ℂ)*x⁻¹ := by
    field_simp
    linear_combination -12*h
  have hreal := congrArg Complex.re hlin
  simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hreal
  have hx : x.re ≤ 0 := by
    unfold x
    rw [Complex.sub_re,Complex.one_re]
    exact sub_nonpos.mpr ((Complex.re_le_norm _).trans hw)
  have hv : (x⁻¹).re ≤ 0 := by
    rw [Complex.inv_re]
    exact div_nonpos_of_nonpos_of_nonneg hx (Complex.normSq_nonneg _)
  have hy : 0 < ((j z + 1/12)/x).re := hs h0
  linarith only [hreal,mul_nonpos_of_nonneg_of_nonpos hp.le hx,hd,mul_pos hb hy,
    mul_nonneg_of_nonpos_of_nonpos ha.le hv]

lemma j_cont {z : ℂ} (h : den z ∈ slitPlane) : ContinuousAt j z := by
  exact (continuousAt_id.sub continuousAt_const).mul
    ((((root_deriv h).continuousAt.div_const (rootFactor d)).div
      (deriv_den z).continuousAt (Complex.slitPlane_ne_zero h)))

lemma critical_away {z : ℂ} (h : den z ∈ slitPlane) (hw : w z ≠ 1) :
    ∀ᶠ y in (𝓝[<] (1:ℝ)) ×ˢ 𝓝 z, critical y.1 y.2 ≠ 0 := by
  have ht : Tendsto (fun u : ℝ × ℂ => (u.1:ℂ)) ((𝓝[<] (1:ℝ)) ×ˢ 𝓝 z) (𝓝 (1:ℂ)) := by
    simpa [Function.comp_def] using! (Complex.continuous_ofReal.continuousWithinAt
      (x:=(1:ℝ)) (s:=Iio 1)).tendsto.comp (tendsto_fst (g:=𝓝 z))
  have hu := (w_deriv h).continuousAt.tendsto.comp
    (tendsto_snd (f:=𝓝[<] (1:ℝ)))
  have hv := (j_cont h).tendsto.comp (tendsto_snd (f:=𝓝[<] (1:ℝ)))
  have hn := ((hu.sub ht).mul ((tendsto_const_nhds (x:=(1:ℂ))).sub (ht.mul hu))).add
    (((tendsto_const_nhds (x:=(1:ℂ))).sub (ht.pow 2)).mul hv)
  apply hn.eventually_ne
  simp [sub_eq_zero,hw,Ne.symm hw]

lemma critical_free (hK : IsCompact K) (ho : w 1 = 1)
    (hb : ∀ z ∈ K, ‖w z‖ ≤ 1) (hu : ∀ z ∈ K, w z = 1 → z = 1)
    (hd : ∀ z ∈ K, ‖den z - (1297:ℂ)‖ ≤ 1296.9) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z ∈ K, critical r z ≠ 0 := by
  have hr : ∀ᶠ r in 𝓝[<] (1:ℝ), 9/10 < r ∧ r < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (by norm_num : (9:ℝ)/10 < 1))).and
      self_mem_nhdsWithin
  have hc : ∀ᶠ r in 𝓝[<] (1:ℝ), ∀ z ∈ K, critical r z ≠ 0 := by
    apply uniform_eventually hK
    intro z hz
    by_cases he : z = 1
    · subst z
      filter_upwards [(tendsto_fst (g:=𝓝 (1:ℂ))).eventually hr,
        (tendsto_snd (f:=𝓝[<] (1:ℝ))).eventually (local_slope ho)] with y h1 h2
      exact fun hy => critical_near h1.1 h1.2 (hb _ hy) (hu _ hy) h2
    exact (critical_away (den_slit (hd z hz)) (mt (hu _ hz) he)).mono fun _ h _ => h
  obtain ⟨r,⟨h1,h2⟩,h3⟩ := (hr.and hc).exists
  exact ⟨r,by linarith,h2,h3⟩

end CubicSeed


namespace CubicSeed
open Set Filter Polynomial Complex
open scoped Topology

lemma model_deriv (r : ℝ) (hr : 0 < r) (h1 : r < 1)
    {z : ℂ} (hz : z ∈ K) :
    deriv (model r) z = critical r z / (1-r*w z)^2 := by
  have hw := w_deriv (den_slit (den_bound _ hz))
  have hd := norm_pos_iff.mp (blas_denom_pos r hr h1 (w_bound _ hz))
  have hb := (hw.sub_const (r:ℂ)).div ((hw.const_mul (r:ℂ)).const_sub 1) hd
  have hh := ((hasDerivAt_id' z).sub_const a).mul hb
  have ht : HasDerivAt (model r) (critical r z / (1-r*w z)^2) z := by
    convert hh using 1 <;> try rfl
    unfold critical j
    simp only [Pi.div_apply]
    generalize hv : 1 - (r:ℂ)*w z = v at *
    field_simp [hd]
    rw [← hv]
    ring
  exact ht.deriv

lemma model_at_a (r : ℝ) (hr : 0 < r) (h1 : r < 1) :
    deriv (model r) a = blas r (w a) := by
  have hd := norm_pos_iff.mp (blas_denom_pos r hr h1 w_inner.le)
  rw [model_deriv r hr h1 (show a ∈ K from seed_in.le)]
  unfold critical j blas
  generalize hv : 1 - (r:ℂ)*w a = v at *
  field_simp [hd]
  ring

lemma model_margin (r : ℝ) (hr : 0 < r) (h1 : r < 1) {z : ℂ} (hz : z ∈ rim) :
    ‖a-z‖ * ‖deriv (model r) a‖ < ‖model r a - model r z‖ := by
  have hn : a ≠ z := fun h => seed_in.ne (h.symm ▸ hz)
  rw [model_at_a r hr h1, model, sub_self, zero_mul, zero_sub, norm_neg,
    model, norm_mul, blas_rim r hr h1 (w_rim _ hz),mul_one,norm_sub_rev z]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) (blas_in _ hr h1 w_inner)

theorem counterexample : ∃ q : Poly, 2 ≤ q.degree ∧ ∀ c : ℂ, q.derivative.eval c = 0 →
    ‖q.derivative.eval a‖ < ‖q.eval a - q.eval c‖ / ‖a - c‖ := by
  have hK := compactK seed_deg
  obtain ⟨r,hr,h1,hc⟩ := critical_free hK w_one w_bound w_unique den_bound
  obtain ⟨S,hS,h⟩ := model_approx r hr h1 hK den_bound w_bound
  have hd (z : ℂ) (hz : z ∈ K) : deriv (model r) z ≠ 0 := by
    rw [model_deriv r hr h1 hz]
    exact div_ne_zero (hc z hz) (pow_ne_zero _ (norm_pos_iff.mp (blas_denom_pos _ hr h1 (w_bound z hz))))
  obtain ⟨p,hp,hm⟩ := obtain_polynomial hS h hK seed_in.le hd (fun _ => model_margin r hr h1)
  exact power_transfer p seed_in seed_deg seed_reg hp hm

end CubicSeed


namespace OpenProblemsAttempt
open Polynomial

theorem solution : ¬ (∀ (p : Polynomial ℂ) (_ : 2 ≤ p.degree) (z : ℂ) (_ : ℝ),
    ∃ c : ℂ, p.derivative.eval c = 0 ∧
      ‖p.eval z - p.eval c‖ / ‖z - c‖ ≤ ‖p.derivative.eval z‖) := by
  obtain ⟨q,hq,hc⟩ := CubicSeed.counterexample
  intro h
  obtain ⟨z,hz,hl⟩ := h q hq CubicSeed.a 1
  exact (hc z hz).not_ge hl

end OpenProblemsAttempt

