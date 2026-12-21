import LogLaw
/-!
# A finite Weyl-sum bound, uniform over simple Collatz trajectories

Writing f for ordinary Collatz and b=6, or f for shortcut Collatz
and b=3, the weighted sum of every nonconstant Fourier mode of
log_b(f^[i] x) over a finite interval of distinct states is bounded
independently of its length or starting height.
-/
open CollatzConjecture Finset Filter Real
open scoped Topology
namespace CollatzVisits
noncomputable section

def mode (b : ℝ) (m : ℤ) := 2*π*m / log b

def wave (b : ℝ) (m : ℤ) (u : ℝ) := Complex.exp (Complex.I * (↑(mode b m*u):ℂ))

def rot (b : ℝ) (m : ℤ) := wave b m (-log 2)

lemma wnorm (b : ℝ) (m : ℤ) (u : ℝ) : ‖wave b m u‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

lemma wadd (b : ℝ) (m : ℤ) (u v : ℝ) : wave b m (u+v) = wave b m u * wave b m v := by
  simp only [wave,mul_add,Complex.ofReal_add,Complex.exp_add]

lemma wperiod {b : ℝ} (hb : 1 < b) (m : ℤ) : wave b m (log b) = 1 := by
  apply Complex.exp_eq_one_iff.mpr
  refine ⟨m,?_⟩
  rw [mode,div_mul_cancel₀ _ (log_pos hb).ne']
  push_cast
  ring

lemma incommensurable {b : ℕ} (hb : 1 < b) (h3 : 3 ∣ b)
    {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    (m:ℝ)*log 2 ≠ (n:ℝ)*log (b:ℝ) := by
  intro he
  have hb' := log_pos (show (1:ℝ) < b by exact_mod_cast hb)
  have nn : n ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero,zero_mul] at he
    exact (mul_ne_zero (by exact_mod_cast hm) (log_pos (by norm_num : (1:ℝ)<2)).ne') he
  have hv := congrArg abs he
  rw [abs_mul,abs_mul,abs_of_pos (log_pos (by norm_num : (1:ℝ) < 2)),abs_of_pos hb',
    ← Int.cast_abs,← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs,
    Int.cast_natCast,Int.cast_natCast] at hv
  have hh := congrArg exp hv
  rw [exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by positivity)] at hh
  have hn : (2:ℕ)^m.natAbs = b^n.natAbs := by exact_mod_cast hh
  have hdiv : 3 ∣ (2:ℕ)^m.natAbs := by
    rw [hn]
    exact h3.trans (dvd_pow_self _ (Int.natAbs_ne_zero.mpr nn))
  exact (by decide : ¬ 3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow hdiv)

lemma rot_ne {b : ℕ} (hb : 1 < b) (h3 : 3 ∣ b) {m : ℤ} (hm : m ≠ 0) :
    rot b m ≠ 1 := by
  intro h
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp h
  have he := congrArg Complex.im hn
  simp [Complex.mul_im] at he
  apply incommensurable hb h3 hm (-n)
  rw [mode] at he
  have hl : 0 < log (b:ℝ) := log_pos (by exact_mod_cast hb)
  field_simp at he
  rw [Complex.log_re] at he
  norm_num at he
  push_cast
  linarith

variable {f : ℕ → ℕ} {x : ℕ} {b : ℝ}

lemma Dynamics.wave_step (d : Dynamics f b) (hb : 1 < b) (hx : 0 < x) (m : ℤ) :
    ‖wave b m (log (f x : ℝ)) - rot b m * wave b m (log (x:ℝ))‖ ≤
      |mode b m| * fee x := by
  have he : wave b m (if Even x then 0 else log b) = 1 := by
    split
    · simp [wave]
    exact wperiod hb m
  rw [d.law hx,sub_eq_add_neg (log (x:ℝ)) (log 2),wadd,wadd,he,mul_one,wadd,mul_comm (wave _ _ (log (x:ℝ))),
    ← show rot b m = wave b m (-log 2) from rfl,← mul_sub_one, norm_mul, norm_mul]
  rw [rot, wnorm,wnorm,one_mul,one_mul]
  unfold wave
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (fee_nonneg x)]

lemma perturbed_sum (u : ℕ → ℂ) (r : ℂ) (t : ℕ) (hu : ∀ i, ‖u i‖ = 1) :
    ‖1-r‖ * ‖∑ i ∈ range t, u i‖ ≤ 2 + ∑ i ∈ range t, ‖u (i+1) - r*u i‖ := by
  have he : (1-r) * ∑ i ∈ range t, u i = (u 0 - u t) + ∑ i ∈ range t, (u (i+1) - r*u i) := by
    have hh := sum_range_sub u t
    rw [sum_sub_distrib] at hh
    rw [sum_sub_distrib,← mul_sum]
    linear_combination -hh
  rw [← norm_mul,he]
  exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (by rw [hu,hu];norm_num)) (norm_sum_le _ _))

theorem Dynamics.weyl_finite (d : Dynamics f b) (hb : 1 < b) (hx : 0 < x)
    (t k : ℕ) (hinj : Set.InjOn (fun i ↦ f^[i] x) ↑(range t))
    (hl : ∀ i ∈ range t, 2^k ≤ f^[i] x) (m : ℤ) :
    ‖1-rot b m‖ * ‖∑ i ∈ range t, wave b m (log (f^[i] x:ℝ))‖ ≤
      2 + |mode b m| * ((1190/9) * (85/88:ℝ)^k) := by
  apply (perturbed_sum _ _ _ (fun i ↦ wnorm _ _ _)).trans
  apply add_le_add le_rfl
  apply le_trans _ (mul_le_mul_of_nonneg_left (d.tail hinj k hl) (abs_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [Function.iterate_succ_apply']
  exact d.wave_step hb (d.positive hx _) _

lemma wave_fourier {b : ℝ} (m : ℤ) (a : ℝ) :
    fourier m ((logb b a:ℝ) : AddCircle (1:ℝ)) = wave b m (log a) := by
  rw [fourier_coe_apply, ← log_div_log, wave,mode]
  congr 1
  push_cast
  ring

open MeasureTheory AddCircle

/-- The logarithmic mantissa in base b as a point of the unit circle. -/
def phase (b : ℝ) (x : ℕ) : UnitAddCircle := (logb b (x:ℝ) : ℝ)

def discrepancy (f : ℕ → ℕ) (b : ℝ) (x t : ℕ) (F : C(UnitAddCircle, ℂ)) :=
  ∑ i ∈ range t, F (phase b (f^[i] x)) - (t:ℂ) * ∫ z, F z ∂haarAddCircle

def Bounded (f : ℕ → ℕ) (b : ℝ) (F : C(UnitAddCircle, ℂ)) : Prop :=
  ∃ C : ℝ, ∀ x : ℕ, 0 < x → ∀ t : ℕ, Set.InjOn (fun i ↦ f^[i] x) ↑(range t) →
    ‖discrepancy f b x t F‖ ≤ C

lemma Dynamics.bounded_monomial {a : ℕ} (d : Dynamics f a)
    (ha : 1 < a) (h3 : 3 ∣ a) (m : ℤ) :
    Bounded f a (fourier m) := by
  by_cases hm : m = 0
  · subst m
    refine ⟨0,fun x _ t _ ↦ ?_⟩
    simp [discrepancy, -fourier_apply, fourier_zero]
  have hi : (∫ z : UnitAddCircle, fourier m z ∂haarAddCircle) = 0 :=
    integral_eq_zero_of_add_right_eq_neg (μ:=haarAddCircle)
      (fourier_add_half_inv_index hm zero_lt_one)
  refine ⟨(2 + |mode a m| * (1190/9)) / ‖1-rot a m‖,fun x hx t ht ↦ ?_⟩
  have hp : 0 < ‖1-rot a m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (rot_ne ha h3 hm).symm)
  rw [discrepancy,hi,mul_zero,sub_zero,le_div_iff₀ hp,mul_comm]
  simp only [phase,wave_fourier]
  simpa using d.weyl_finite (by exact_mod_cast ha) hx t 0 ht
    (fun i _ ↦ by rw [pow_zero]; exact d.positive hx i) m

lemma integrable_test (F : C(UnitAddCircle, ℂ)) : Integrable F haarAddCircle := by
  simpa using F.continuous.continuousOn.integrableOn_compact
    (μ:=haarAddCircle) isCompact_univ

lemma discrepancy_add (x t : ℕ) (F G : C(UnitAddCircle, ℂ)) :
    discrepancy f b x t (F+G) = discrepancy f b x t F + discrepancy f b x t G := by
  simp only [discrepancy,ContinuousMap.add_apply,sum_add_distrib,
    integral_add (integrable_test F) (integrable_test G)]
  ring

lemma discrepancy_smul (x t : ℕ) (c : ℂ) (F : C(UnitAddCircle, ℂ)) :
    discrepancy f b x t (c • F) = c * discrepancy f b x t F := by
  simp only [discrepancy,ContinuousMap.smul_apply,smul_eq_mul,← mul_sum, integral_const_mul]
  ring

theorem Dynamics.bounded_poly {a : ℕ} (d : Dynamics f a) (ha : 1 < a) (h3 : 3 ∣ a)
    {F : C(UnitAddCircle, ℂ)} (hF : F ∈ Submodule.span ℂ (Set.range fourier)) :
    Bounded f a F := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨m,rfl⟩ := hF
    exact d.bounded_monomial ha h3 m
  | zero =>
    refine ⟨0,fun x _ t _ ↦ ?_⟩
    simp [discrepancy]
  | add F G _ _ ihF ihG =>
    obtain ⟨C,hc⟩ := ihF
    obtain ⟨D,hd⟩ := ihG
    refine ⟨C+D,fun x hx t ht ↦ ?_⟩
    rw [discrepancy_add]
    exact (norm_add_le _ _).trans (add_le_add (hc _ hx _ ht) (hd _ hx _ ht))
  | smul c F _ ih =>
    obtain ⟨C,hc⟩ := ih
    refine ⟨‖c‖*C,fun x hx t ht ↦ ?_⟩
    rw [discrepancy_smul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hc _ hx _ ht) (norm_nonneg _)

lemma discrepancy_norm (x t : ℕ) (F : C(UnitAddCircle, ℂ)) :
    ‖discrepancy f b x t F‖ ≤ 2*t*‖F‖ := by
  have hi : ‖∫ z, F z ∂haarAddCircle‖ ≤ ‖F‖ := by
    simpa using norm_integral_le_of_norm_le_const
      (μ:=haarAddCircle) (f:=F) (ae_of_all _ (fun z ↦ F.norm_coe_le_norm z))
  unfold discrepancy
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_natCast,show 2*(t:ℝ)*‖F‖ = t*‖F‖+t*‖F‖ by ring]
  apply add_le_add _ (mul_le_mul_of_nonneg_left hi (by positivity))
  apply (norm_sum_le _ _).trans
  simpa using sum_le_card_nsmul (range t)
    (fun i ↦ ‖F (phase b (f^[i] x))‖) ‖F‖ (fun _ _ ↦ F.norm_coe_le_norm _)

theorem Dynamics.uniform_error {a : ℕ} (d : Dynamics f a) (ha : 1 < a)
    (h3 : 3 ∣ a) (F : C(UnitAddCircle, ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, ∀ x : ℕ, 0 < x → ∀ t : ℕ, Set.InjOn (fun i ↦ f^[i] x) ↑(range t) →
      ‖discrepancy f a x t F‖ ≤ C + ε*t := by
  have mem : F ∈ closure (↑(Submodule.span ℂ (Set.range (@fourier 1))) :
      Set C(UnitAddCircle, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe,span_fourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨G,hG,hd⟩ := Metric.mem_closure_iff.mp mem (ε/2) (by positivity)
  obtain ⟨C,hc⟩ := d.bounded_poly ha h3 hG
  rw [dist_eq_norm] at hd
  refine ⟨C,fun x hx t ht ↦ ?_⟩
  have hh : discrepancy f a x t F =
      discrepancy f a x t G + discrepancy f a x t (F-G) := by
    rw [← discrepancy_add,add_sub_cancel]
  rw [hh]
  apply (norm_add_le _ _).trans
  apply add_le_add (hc _ hx _ ht)
  refine (discrepancy_norm _ _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left hd.le (by positivity : (0:ℝ) ≤ 2*t)).trans (le_of_eq (by ring))

/-- Empirical distributions of the base-a logarithms converge to Haar
measure, uniformly over finite simple trajectories of growing length. -/
theorem Dynamics.uniform_benford {a : ℕ} (d : Dynamics f a) (ha : 1 < a)
    (h3 : 3 ∣ a) (F : C(UnitAddCircle, ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ x : ℕ, 0 < x → ∀ t ≥ N, Set.InjOn (fun i ↦ f^[i] x) ↑(range t) →
      dist ((∑ i ∈ range t, F (phase a (f^[i] x))) / (t:ℂ))
        (∫ z, F z ∂haarAddCircle) < ε := by
  obtain ⟨C,hc⟩ := d.uniform_error ha h3 F (half_pos he)
  obtain ⟨N,hN⟩ := exists_nat_gt (C/(ε/2))
  refine ⟨N+1,fun x hx t ht hinj ↦ ?_⟩
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  rw [dist_eq_norm,div_sub' (by exact_mod_cast ht'.ne'),norm_div,
    Complex.norm_natCast,div_lt_iff₀ ht']
  have h := (div_lt_iff₀ (half_pos he)).mp
    (hN.trans_le (Nat.cast_le.mpr (show N ≤ t by omega)))
  apply (hc _ hx _ hinj).trans_lt
  linarith

theorem Dynamics.benford {a : ℕ} (d : Dynamics f a) (ha : 1 < a)
    (h3 : 3 ∣ a) (F : C(UnitAddCircle, ℂ)) (hx : 0 < x)
    (hinj : Function.Injective (fun i ↦ f^[i] x)) :
    Tendsto (fun t : ℕ ↦ (∑ i ∈ range t, F (phase a (f^[i] x))) / (t:ℂ))
      atTop (𝓝 (∫ z, F z ∂haarAddCircle)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,hN⟩ := d.uniform_benford ha h3 F he
  exact (eventually_ge_atTop N).mono (fun t ht ↦ hN x hx t ht hinj.injOn)

theorem benford_ordinary (F : C(UnitAddCircle, ℂ)) (hx : 0 < x)
    (hinj : Function.Injective (fun i ↦ collatzStep^[i] x)) :
    Tendsto (fun t : ℕ ↦ (∑ i ∈ range t, F (phase 6 (collatzStep^[i] x))) / (t:ℂ))
      atTop (𝓝 (∫ z, F z ∂haarAddCircle)) := by
  have h : Dynamics collatzStep ((6:ℕ):ℝ) := by norm_num;exact ordinaryDynamics
  simpa using h.benford (by decide) (by decide) F hx hinj

theorem benford_shortcut (F : C(UnitAddCircle, ℂ)) (hx : 0 < x)
    (hinj : Function.Injective (fun i ↦ T^[i] x)) :
    Tendsto (fun t : ℕ ↦ (∑ i ∈ range t, F (phase 3 (T^[i] x))) / (t:ℂ))
      atTop (𝓝 (∫ z, F z ∂haarAddCircle)) := by
  have h : Dynamics T ((3:ℕ):ℝ) := by norm_num;exact shortcutDynamics
  simpa using h.benford (by decide) (by decide) F hx hinj

end
end CollatzVisits

