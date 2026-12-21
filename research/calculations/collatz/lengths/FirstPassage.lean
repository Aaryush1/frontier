import SlopeLaw
import GainAsymptotics

/-! Gaussian shortest path laws, simultaneous growing gains and the boundedness barrier. -/

section Shortest

/-
# The shortest qualifying path to a target

The finite-horizon density and its remaining deficit both satisfy
upper bounds by the predecessor operator. Distinct incoming paths
may coalesce. The proof counts only what is still missing.
-/
open Filter Finset
open scoped Classical Topology

namespace CollatzVisits
noncomputable section
namespace Scales

lemma full_ratio {r : ℝ} (hr : r ≤ 1) (J : ℕ) : ratio r J = 1 := by
  have ht (n : ℕ) : attained r J n := ⟨n,0,by omega,rfl,by simpa⟩
  apply tendsto_nhds_unique (ratio_spec r J)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : 0 < N := hN
  simp [frequency,hits,ht,hn.ne']

lemma void_ratio {r : ℝ} (hr : 1 < r) : ratio r 0 = 0 := by
  have ht (n : ℕ) : ¬attained r 0 n := by
    rintro ⟨m,j,hj,_,hg⟩
    simp [show j=0 by omega] at hg
    linarith
  apply tendsto_nhds_unique (ratio_spec r 0)
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall (fun N ↦ by simp [frequency,hits,ht])

lemma ratio_succ {r : ℝ} (hr : 1 < r) (J : ℕ) :
    ratio r (J+1) ≤ ratio (2*r) J + ratio (2*r/3) J / 3 := by
  have h : Tri (0+1) (fun _ ↦ True) := fun _ ↦ Iff.rfl
  have hs (s : ℝ) (L : ℕ) : part (fun _ ↦ True) s L = ratio s L := by
    apply tendsto_nhds_unique (part_spec h _ _)
    rw [show screen (fun _ ↦ True) s L = attained s L by funext n; simp [screen]]
    exact ratio_spec s L
  rw [← hs,← hs,← hs]
  exact tri_step hr h J

def gapTest (P Q : ℕ → Prop) := fun n ↦ P n ∧ ¬Q n

lemma gap_spec {P Q : ℕ → Prop} {p q : ℝ}
    (h : ∀ n, Q n → P n)
    (hp : Tendsto (frequency P) atTop (𝓝 p))
    (hq : Tendsto (frequency Q) atTop (𝓝 q)) :
    Tendsto (frequency (gapTest P Q)) atTop (𝓝 (p-q)) := by
  apply (hp.sub hq).congr'
  refine Eventually.of_forall (fun N ↦ ?_)
  have he : (fun n ↦ P n ∧ Q n) = Q := funext fun n ↦ propext (and_iff_right_of_imp (h n))
  have hh := freq_partition P Q N
  rw [he] at hh
  change frequency P N - frequency Q N = frequency (fun n ↦ P n ∧ neg Q n) N
  linarith

lemma extend_even {r : ℝ} {J x : ℕ} (ha : ev (2*r) J x) : attained r (J+1) (T x) := by
  obtain ⟨⟨m,j,hj,rfl,hs⟩,he⟩ := ha
  refine ⟨m,j+1,by omega,Function.iterate_succ_apply' _ _ _,?_⟩
  rw [odds_last,if_pos he,add_zero,pow_succ]
  linarith

lemma extend_odd {r : ℝ} {J x : ℕ} (ha : od (2*r/3) J x) : attained r (J+1) (T x) := by
  obtain ⟨⟨m,j,hj,rfl,hs⟩,he⟩ := ha
  refine ⟨m,j+1,by omega,Function.iterate_succ_apply' _ _ _,?_⟩
  rw [odds_last,if_neg (Nat.not_even_iff_odd.mpr he),pow_succ,pow_succ]
  linarith

lemma gap_count {r : ℝ} (hr : 1 < r) (J K N : ℕ) :
    hits (gapTest (attained r (K+1)) (attained r (J+1))) (3*N) ≤
      hits (gapTest (ev (2*r) K) (ev (2*r) J)) (6*N) +
      hits (gapTest (od (2*r/3) K) (od (2*r/3) J)) (2*N) := by
  let E := upto (gapTest (ev (2*r) K) (ev (2*r) J)) (6*N)
  let O := upto (gapTest (od (2*r/3) K) (od (2*r/3) J)) (2*N)
  have hs : upto (gapTest (attained r (K+1)) (attained r (J+1))) (3*N) ⊆
      E.image T ∪ O.image T := by
    intro y hy
    obtain ⟨hn,ha,hc⟩ := joint_mem.mp hy
    have hu := mem_range.mp hn
    rcases split_step hr ha with h|⟨x,hx,he⟩
    · have ht : T (2*y) = y := by rw [T,if_pos h.2];omega
      exact mem_union_left _ (mem_image.mpr ⟨2*y,joint_mem.mpr
        ⟨mem_range.mpr (by omega),h,fun h' ↦ hc (ht ▸ extend_even h')⟩,ht⟩)
    have h1 := peel_odd (Nat.not_even_iff_odd.mpr hx.2)
    have ht : T x = y := by omega
    exact mem_union_right _ (mem_image.mpr ⟨x,joint_mem.mpr
      ⟨mem_range.mpr (by omega),hx,fun h' ↦ hc (ht ▸ extend_odd h')⟩,ht⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

lemma attained_mono {J K : ℕ} (h : J ≤ K) {r : ℝ} {x : ℕ} (ha : attained r J x) :
    attained r K x := by
  obtain ⟨m,j,hj,he,hq⟩ := ha
  exact ⟨m,j,hj.trans h,he,hq⟩

lemma gap_ratio {r : ℝ} (hr : 1 < r) {J K : ℕ} (h : J ≤ K) :
    ratio r (K+1) - ratio r (J+1) ≤
      (ratio (2*r) K - ratio (2*r) J) + (ratio (2*r/3) K - ratio (2*r/3) J) / 3 := by
  have h0 := ((gap_spec (fun _ ↦ attained_mono (Nat.succ_le_succ h))
    (ratio_spec r (K+1)) (ratio_spec r (J+1))).comp (at_scale 3 (by decide))).const_mul 3
  have h1 := ((gap_spec (fun _ hh ↦ ⟨attained_mono h hh.1,hh.2⟩)
    (even_density (2*r) K) (even_density (2*r) J)).comp (at_scale 6 (by decide))).const_mul 6
  have h2 := ((gap_spec (fun _ hh ↦ ⟨attained_mono h hh.1,hh.2⟩)
    (odd_density (2*r/3) K) (odd_density (2*r/3) J)).comp (at_scale 2 (by decide))).const_mul 2
  let A := gapTest (attained r (K+1)) (attained r (J+1))
  let E := gapTest (ev (2*r) K) (ev (2*r) J)
  let O := gapTest (od (2*r/3) K) (od (2*r/3) J)
  have hh (N : ℕ) : (3:ℝ)*frequency A (3*N) ≤
      6*frequency E (6*N) + 2*frequency O (2*N) := by
    have h3 := scale_frequency A (k:=3) (by decide) N
    have h6 := scale_frequency E (k:=6) (by decide) N
    have h2' := scale_frequency O (k:=2) (by decide) N
    norm_num only [Nat.cast_ofNat] at h3 h6 h2'
    rw [h3,h6,h2',← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast gap_count hr J K N) (by positivity)
  linarith [le_of_tendsto_of_tendsto' h0 (h1.add h2) hh]

lemma gap_density {r : ℝ} (hr : 1 < r) (J : ℕ) :
    density r - ratio r (J+1) ≤
      (density (2*r) - ratio (2*r) J) + (density (2*r/3) - ratio (2*r/3) J) / 3 := by
  apply le_of_tendsto_of_tendsto
    (((tendsto_add_atTop_iff_nat 1).mpr (ratio_limit r)).sub_const _)
    (((ratio_limit (2*r)).sub_const _).add (((ratio_limit (2*r/3)).sub_const _).div_const _))
  filter_upwards [eventually_ge_atTop J] with K hK
  exact gap_ratio hr hK

end Scales
end
end CollatzVisits

end Shortest

section CenteredWalk

/-
# Centered comparison walk

One step is +3 with probability 1/4 and −1 with probability 3/4.
This auxiliary walk will be used to compare two deterministic recurrences.
-/
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Classical Topology NNReal ENNReal ProbabilityTheory
namespace CollatzVisits
noncomputable section
namespace Scales

def centered : Measure ℝ :=
  ENNReal.ofReal (1/4) • Measure.dirac 3 + ENNReal.ofReal (3/4) • Measure.dirac (-1)

instance centered_probability : IsProbabilityMeasure centered := by
  constructor
  rw [centered,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul,smul_eq_mul,mul_one,mul_one,← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

def walk : ℕ → ℝ → ℝ
  | 0, x => if 0 ≤ x then 1 else 0
  | n+1, x => (walk n (x-3) + 3*walk n (x+1))/4

lemma walk_bounds (n : ℕ) (x : ℝ) : 0 ≤ walk n x ∧ walk n x ≤ 1 := by
  induction n generalizing x with
  | zero => rw [walk];split <;> norm_num
  | succ n ih =>
    rw [walk]
    constructor <;> linarith [(ih (x-3)).1,(ih (x+1)).1,(ih (x-3)).2,(ih (x+1)).2]

lemma centered_integral (f : ℝ → ℝ) :
    (∫ z, f z ∂centered) = (f 3 + 3*f (-1))/4 := by
  unfold centered
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]
  · ring
  · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  · exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

lemma centered_mean : (∫ z, z ∂centered) = 0 := by
  rw [centered_integral]
  norm_num

lemma centered_variance : Var[id;centered] = 3 := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq,centered_mean,sub_zero]
  rw [centered_integral]
  norm_num

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma centered_support {Y : Ω → ℝ} (h : HasLaw Y centered P) :
    ∀ᵐ ω ∂P, Y ω = 3 ∨ Y ω = -1 := by
  rw [ae_iff,h.measure_eq (p:=fun x ↦ ¬(x = 3 ∨ x = -1)) (by measurability)]
  simp [centered,Measure.dirac_apply,Set.indicator]

lemma centered_lp {Y : Ω → ℝ} (h : HasLaw Y centered P) : MemLp Y 2 P := by
  apply MemLp.of_bound h.aemeasurable.aestronglyMeasurable 3
  filter_upwards [centered_support h] with w hw
  rcases hw with h|h <;> norm_num [h]

omit [IsProbabilityMeasure P] in
lemma centered_prob {Y : Ω → ℝ} (h : HasLaw Y centered P) :
    P.real (Y ⁻¹' {3}) = 1/4 ∧ P.real (Y ⁻¹' {-1}) = 3/4 := by
  change P.real {ω | Y ω = 3} = _ ∧ P.real {ω | Y ω = -1} = _
  rw [h.measureReal_eq (p:=fun x ↦ x = 3) (by measurability),
    h.measureReal_eq (p:=fun x ↦ x = -1) (by measurability)]
  norm_num [Measure.real,centered,Measure.dirac_apply,Set.indicator]

lemma walk_eq (hM : ∀ i, Measurable (X i)) (hL : ∀ i, HasLaw (X i) centered P)
    (hI : iIndepFun X P) (n : ℕ) (x : ℝ) :
    walk n x = P.real ((∑ j ∈ range n, X j) ⁻¹' Set.Iic x) := by
  induction n generalizing x with
  | zero =>
    rw [walk]
    split
    · rename_i h
      simp [Set.preimage,h]
    rename_i h
    simp [Set.preimage,h]
  | succ n ih =>
    let S := ∑ j ∈ range n, X j
    let Y := X n
    have hy : Measurable Y := hM n
    have hs : Measurable S := by unfold S;fun_prop
    have hi : IndepFun S Y P := hI.indepFun_finsetSum_of_notMem hM (by simp)
    let K := (S ⁻¹' Set.Iic (x-3)) ∩ (Y ⁻¹' {3})
    let L := (S ⁻¹' Set.Iic (x+1)) ∩ (Y ⁻¹' {-1})
    have he : (S+Y) ⁻¹' Set.Iic x =ᵐ[P] (K ∪ L : Set Ω) := by
      filter_upwards [centered_support (hL n)] with ω hω
      change Y ω = 3 ∨ Y ω = -1 at hω
      apply propext
      change S ω + Y ω ≤ x ↔ (S ω ≤ x-3 ∧ Y ω = 3) ∨ (S ω ≤ x+1 ∧ Y ω = -1)
      rcases hω with h|h <;> norm_num [h]
      constructor <;> intro <;> linarith
    have hd : Disjoint K L := by
      apply Set.disjoint_left.mpr
      intro ω h1 h2
      have h3 : Y ω = 3 := h1.2
      have h4 : Y ω = -1 := h2.2
      linarith
    have intersection (c t : ℝ) :
        P.real (S ⁻¹' Set.Iic c ∩ Y ⁻¹' {t}) = P.real (S ⁻¹' Set.Iic c) * P.real (Y ⁻¹' {t}) := by
      simp only [Measure.real_def,hi.measure_inter_preimage_eq_mul _ _
        measurableSet_Iic (measurableSet_singleton t),ENNReal.toReal_mul]
    rw [walk,ih,ih,sum_range_succ,measureReal_congr he,
      measureReal_union hd ((measurableSet_Iic.preimage hs).inter ((measurableSet_singleton _).preimage hy))]
    unfold K L
    rw [intersection,intersection]
    change (P.real (S ⁻¹' Set.Iic (x-3)) + 3*P.real (S ⁻¹' Set.Iic (x+1)))/4 =
      P.real (S ⁻¹' Set.Iic (x-3)) * P.real (X n ⁻¹' {3}) +
      P.real (S ⁻¹' Set.Iic (x+1)) * P.real (X n ⁻¹' {-1})
    rw [(centered_prob (hL n)).1,(centered_prob (hL n)).2]
    ring
end Scales
end
end CollatzVisits

end CenteredWalk

section WalkCLT

/-
# Diffusive scaling of the centered comparison walk

The proof uses the central limit theorem from Mathlib. An additive
deterministic adjustment handles arbitrary moving thresholds.
-/
open Filter Finset MeasureTheory ProbabilityTheory
open scoped Classical Topology NNReal ENNReal ProbabilityTheory Real
namespace CollatzVisits
noncomputable section
namespace Scales

def normalCDF (z : ℝ) := (gaussianReal 0 3).real (Set.Iic z)

variable {ι : Type} {l : Filter ι}

lemma fixed_limit {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ι → Ω → ℝ}
    (ht : TendstoInDistribution Y l id (fun _ ↦ P) (gaussianReal 0 3)) (z : ℝ) :
    Tendsto (fun n ↦ P.real (Y n ⁻¹' Set.Iic z)) l (𝓝 (normalCDF z)) := by
  have he : (gaussianReal 0 3).map id (frontier (Set.Iic z)) = 0 := by
    rw [Measure.map_id,frontier_Iic]
    exact gaussianReal_absolutelyContinuous _ (by norm_num) (measure_singleton z)
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht.tendsto
    (E:=Set.Iic z) he
  change Tendsto (fun n ↦ P.map (Y n) (Set.Iic z)) l
    (𝓝 ((gaussianReal 0 3).map id (Set.Iic z))) at h
  rw [Measure.map_id] at h
  apply ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h).congr'
  refine Eventually.of_forall (fun n ↦ ?_)
  simp only [Function.comp_apply,Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n)
    measurableSet_Iic,Measure.real_def]

lemma walk_limit [l.IsCountablyGenerated] {j : ι → ℕ} {f : ι → ℝ} {z : ℝ}
    (hj : Tendsto j l atTop)
    (hf : Tendsto (fun i ↦ (√(j i))⁻¹*f i) l (𝓝 z)) :
    Tendsto (fun i ↦ walk (j i) (f i)) l (𝓝 (normalCDF z)) := by
  obtain ⟨Ω,m,P,X,hM,hL,hI,hP⟩ := exists_iid ℕ centered
  let S (n : ℕ) := ∑ j ∈ range n, X j
  let U := fun (n : ℕ) (ω : Ω) ↦ (√n)⁻¹*S n ω
  have hvar : Var[X 0;P].toNNReal = 3 := by
    rw [(hL 0).variance_eq,centered_variance]
    norm_num
  have hmean : (∫ ω, X 0 ω ∂P) = 0 := by rw [(hL 0).integral_eq,centered_mean]
  have hid : HasLaw id (gaussianReal 0 Var[X 0;P].toNNReal) (gaussianReal 0 3) := by
    rw [hvar];exact .id
  have hclt : TendstoInDistribution U atTop id (fun _ ↦ P) (gaussianReal 0 3) := by
    have hh := tendstoInDistribution_inv_sqrt_mul_sum_sub hid (centered_lp (hL 0)) hI
      (fun i ↦ (hL i).identDistrib (hL 0))
    simpa only [hmean,mul_zero,sub_zero,U,S,Finset.sum_apply] using hh
  have hsub : TendstoInDistribution (fun i ↦ U (j i)) l id
      (fun _ ↦ P) (gaussianReal 0 3) :=
    ⟨fun i ↦ hclt.forall_aemeasurable (j i),hclt.aemeasurable_limit,hclt.tendsto.comp hj⟩
  let V := fun (i : ι) (_ : Ω) ↦ z - (√(j i))⁻¹*f i
  have hv : TendstoInMeasure P V l (fun _ ↦ 0) := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.mp hf ε hε] with i hi
    have hh : dist (z-(√(j i))⁻¹*f i) 0 < ε := by
      rw [dist_zero_right,← dist_eq_norm_sub,dist_comm]
      exact hi
    rw [Real.dist_eq,sub_zero] at hh
    simp [V,hh.not_ge]
  have hshift : TendstoInDistribution (fun i ↦ U (j i) + V i) l id
      (fun _ ↦ P) (gaussianReal 0 3) := by
    simpa only [add_zero] using hsub.add_of_tendstoInMeasure_const hv (fun _ ↦ aemeasurable_const)
  apply (fixed_limit hshift z).congr'
  filter_upwards [hj.eventually (eventually_gt_atTop 0)] with i hi
  rw [walk_eq hM hL hI]
  apply congrArg P.real
  ext ω
  change (√(j i))⁻¹*S (j i) ω + (z - (√(j i))⁻¹*f i) ≤ z ↔ S (j i) ω ≤ f i
  have hp : 0 < (√(j i))⁻¹ := by positivity
  apply Iff.trans _ (mul_le_mul_iff_right₀ hp)
  constructor <;> intro <;> linarith
end Scales
end
end CollatzVisits

end WalkCLT

section Comparison

/-
# Two-sided comparison with a biased walk

The shortest-path CDF and its complement both have submean inequalities.
Above a barrier B, the total profile is at most K. A positive exponential
solution absorbs the possibility of crossing B and then returning.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def speed := (3*down-up)/4

def stepSize := (up+down)/4

lemma speed_pos : 0 < speed := by unfold speed;linarith [drift]

lemma stepSize_pos : 0 < stepSize := by unfold stepSize;linarith [up_pos,down_pos]

def cutoff (n : ℕ) (x : ℝ) := (n*speed-x)/stepSize

def heat (n : ℕ) (x : ℝ) := walk n (cutoff n x)

lemma heat_zero (x : ℝ) : heat 0 x = if x ≤ 0 then 1 else 0 := by
  simp only [heat,walk,cutoff,Nat.cast_zero,zero_mul,zero_sub,le_div_iff₀ stepSize_pos,zero_mul,
    neg_nonneg]

lemma heat_step (n : ℕ) (x : ℝ) :
    4*heat (n+1) x = heat n (x+up) + 3*heat n (x-down) := by
  have h1 : cutoff (n+1) x - 3 = cutoff n (x+up) := by
    unfold cutoff
    push_cast
    have h := stepSize_pos
    field_simp
    unfold speed stepSize
    ring
  have h2 : cutoff (n+1) x + 1 = cutoff n (x-down) := by
    unfold cutoff
    push_cast
    have h := stepSize_pos
    field_simp
    unfold speed stepSize
    ring
  rw [heat,walk,h1,h2,heat,heat]
  ring

lemma heat_range (n : ℕ) (x : ℝ) : 0 ≤ heat n x ∧ heat n x ≤ 1 := walk_bounds _ _

lemma exp_up (x : ℝ) : exp (x+up) = 2*exp x := by
  rw [exp_add,up,exp_log (by norm_num),mul_comm]

lemma exp_down (x : ℝ) : exp (x-down) = 2*exp x/3 := by
  rw [exp_sub,down,exp_log (by norm_num)]
  ring

lemma heat_barrier (n : ℕ) (x : ℝ) : 1 ≤ heat n x + exp x := by
  induction n generalizing x with
  | zero =>
    rw [heat_zero]
    split
    · linarith [exp_pos x]
    rename_i h
    simpa using exp_le_exp.mpr (lt_of_not_ge h).le
  | succ n ih =>
    have h1 := ih (x+up)
    have h2 := ih (x-down)
    rw [exp_up] at h1
    rw [exp_down] at h2
    linarith only [h1,h2,heat_step n x]

def early (n : ℕ) (x : ℝ) := (exp x)^2 * ratio (exp x) n

def late (n : ℕ) (x : ℝ) := profile x - early n x

lemma early_le (n : ℕ) (x : ℝ) : early n x ≤ profile x :=
  mul_le_mul_of_nonneg_left (ratio_le_density _ _) (sq_nonneg _)

lemma early_zero {x : ℝ} (hx : 0 < x) : early 0 x = 0 := by
  rw [early,void_ratio (one_lt_exp_iff.mpr hx),mul_zero]

lemma late_zero (n : ℕ) {x : ℝ} (hx : x ≤ 0) : late n x = 0 := by
  have he : exp x ≤ 1 := exp_le_one_iff.mpr hx
  have hh := ratio_le_density (exp x) n
  rw [full_ratio he] at hh
  rw [late,early,profile,full_ratio he,le_antisymm (density_le _) hh,sub_self]

lemma early_step (n : ℕ) {x : ℝ} (hx : 0 < x) :
    4*early (n+1) x ≤ early n (x+up) + 3*early n (x-down) := by
  unfold early
  rw [exp_up,exp_down]
  linarith only [mul_le_mul_of_nonneg_left (ratio_succ (one_lt_exp_iff.mpr hx) n)
    (sq_nonneg (exp x))]

lemma late_step (n : ℕ) (x : ℝ) :
    4*late (n+1) x ≤ late n (x+up) + 3*late n (x-down) := by
  by_cases hx : 0 < x
  · unfold late early profile
    rw [exp_up,exp_down]
    linarith only [mul_le_mul_of_nonneg_left (gap_density (one_lt_exp_iff.mpr hx) n)
      (sq_nonneg (exp x))]
  rw [late_zero _ (le_of_not_gt hx)]
  unfold late
  linarith only [early_le n (x+up),early_le n (x-down)]

lemma early_compare {B K : ℝ} (hB : 0 < B) (hK : 0 ≤ K)
    (h : ∀ x ≥ B, profile x ≤ K) (n : ℕ) (x : ℝ) (hx : B ≤ x) :
    early n x ≤ K * heat n (x-(2*B+down)) + K*exp (-B) := by
  induction n generalizing x with
  | zero =>
    rw [early_zero (hB.trans_le hx)]
    exact add_nonneg (mul_nonneg hK (heat_range _ _).1) (by positivity)
  | succ n ih =>
    by_cases h0 : x ≤ B+down
    · have h1 := heat_barrier (n+1) (x-(2*B+down))
      have h2 : exp (x-(2*B+down)) ≤ exp (-B) := exp_le_exp.mpr (by linarith)
      have h3 : 1 ≤ heat (n+1) (x-(2*B+down)) + exp (-B) := by linarith
      apply (early_le _ _).trans
      apply (h x hx).trans
      rw [←mul_add]
      exact le_mul_of_one_le_right hK h3
    have h1 := ih (x+up) (by linarith [up_pos])
    have h2 := ih (x-down) (by linarith)
    rw [show x+up-(2*B+down)=x-(2*B+down)+up by ring] at h1
    rw [show x-down-(2*B+down)=x-(2*B+down)-down by ring] at h2
    linarith only [early_step n (hB.trans_le hx),h1,h2,
      congrArg (K*·) (heat_step n (x-(2*B+down)))]

lemma late_compare {B K : ℝ} (hB : 0 < B) (hK : 0 ≤ K)
    (h : ∀ x ≥ B, profile x ≤ K) (n : ℕ) (x : ℝ) :
    late n x ≤ K*(1-heat n x) + 5*(heat n (x-B)-heat n x) := by
  induction n generalizing x with
  | zero =>
    rw [heat_zero,heat_zero]
    by_cases hx : x ≤ 0
    · rw [if_pos hx,if_pos (by linarith : x-B ≤ 0),late_zero _ hx]
      linarith
    have hp := lt_of_not_ge hx
    rw [if_neg hx,late,early_zero hp]
    split
    · linarith [profile_bound x hp.le]
    rename_i hg
    linarith [h x (by linarith)]
  | succ n ih =>
    have h1 := ih (x+up)
    have h2 := ih (x-down)
    rw [show x+up-B=x-B+up by ring] at h1
    rw [show x-down-B=x-B-down by ring] at h2
    linarith only [late_step n x,h1,h2,heat_step n (x-B),heat_step n x,
      congrArg (K*·) (heat_step n x)]

end Scales
end
end CollatzVisits

end Comparison

section Threshold

/-
# A Gaussian limit for the early density

Work on the square-root scale around the expected displacement.
Both sides of the deterministic comparison converge to the same value.
-/
open Filter Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
  {j : ι → ℕ} {x : ι → ℝ} {z : ℝ}

def centeredCut (n : ℕ) (y : ℝ) := (√n)⁻¹*cutoff n y

lemma heat_tendsto (hj : Tendsto j l atTop)
    (hc : Tendsto (fun i ↦ centeredCut (j i) (x i)) l (𝓝 z)) (B : ℝ) :
    Tendsto (fun i ↦ heat (j i) (x i-B)) l (𝓝 (normalCDF z)) := by
  apply walk_limit hj
  have ht : Tendsto (fun i ↦ (√(j i))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hj))
  have hu := hc.add (ht.mul_const (B/stepSize))
  rw [zero_mul,add_zero] at hu
  apply hu.congr'
  refine Eventually.of_forall (fun _ ↦ ?_)
  unfold centeredCut cutoff
  ring

lemma barrier_exists {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ (constant+δ)*exp (-B) ≤ δ ∧
      ∀ y ≥ B, profile y ≤ constant+δ := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (profile_limit.eventually (gt_mem_nhds
    (show constant < constant+δ by linarith)))
  have hK : 0 < constant+δ := add_pos constant_pos hδ
  let b := max B (1+|log (δ/(constant+δ))|)
  have h0 : 0 < b := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have h1 : -b ≤ log (δ/(constant+δ)) := by
    have h := le_max_right B (1+|log (δ/(constant+δ))|)
    unfold b
    linarith [neg_le_abs (log (δ/(constant+δ)))]
  refine ⟨b,h0,?_,fun y hy ↦ (hB y ((le_max_left _ _).trans hy)).le⟩
  rw [mul_comm,← le_div_iff₀ hK]
  simpa only [exp_log (by positivity : 0 < δ/(constant+δ))] using exp_le_exp.mpr h1

theorem early_limit [l.NeBot] (hj : Tendsto j l atTop) (hx : Tendsto x l atTop)
    (hc : Tendsto (fun i ↦ centeredCut (j i) (x i)) l (𝓝 z)) :
    Tendsto (fun i ↦ early (j i) (x i)) l (𝓝 (constant*normalCDF z)) := by
  have hh : Tendsto (fun i ↦ heat (j i) (x i)) l (𝓝 (normalCDF z)) := walk_limit hj hc
  have h0 : 0 ≤ normalCDF z :=
    ge_of_tendsto hh (Eventually.of_forall (fun _ ↦ (heat_range _ _).1))
  have h1 : normalCDF z ≤ 1 :=
    le_of_tendsto hh (Eventually.of_forall (fun _ ↦ (heat_range _ _).2))
  apply tendsto_order.2
  constructor
  · intro a ha
    let δ := (constant*normalCDF z-a)/2
    have hδ : 0 < δ := by unfold δ;linarith
    obtain ⟨B,hB,_,hp⟩ := barrier_exists hδ
    have hK := (add_pos constant_pos hδ).le
    have ht := (profile_limit.comp hx).sub (((hh.const_sub 1).const_mul (constant+δ)).add
      (((heat_tendsto hj hc B).sub hh).const_mul 5))
    have he : a < constant-((constant+δ)*(1-normalCDF z)+5*(normalCDF z-normalCDF z)) := by
      have h2 := mul_nonneg hδ.le h0
      unfold δ at *
      nlinarith
    filter_upwards [ht.eventually (lt_mem_nhds he)] with i hi
    have hg := late_compare hB hK hp (j i) (x i)
    unfold late at hg
    simp only [Function.comp_apply] at hi
    linarith
  intro b hb
  let δ := (b-constant*normalCDF z)/3
  have hδ : 0 < δ := by unfold δ;linarith
  obtain ⟨B,hB,hsmall,hp⟩ := barrier_exists hδ
  have hK := (add_pos constant_pos hδ).le
  have ht := ((heat_tendsto hj hc (2*B+down)).const_mul (constant+δ)).add_const
    ((constant+δ)*exp (-B))
  have he : (constant+δ)*normalCDF z + (constant+δ)*exp (-B) < b := by
    have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
    unfold δ at *
    linarith
  filter_upwards [hx.eventually (eventually_ge_atTop B),
    ht.eventually (gt_mem_nhds he)] with i hi hu
  exact (early_compare hB hK hp (j i) (x i) hi).trans_lt hu

theorem threshold_limit [l.NeBot] (hj : Tendsto j l atTop) (hx : Tendsto x l atTop)
    (hc : Tendsto (fun i ↦ centeredCut (j i) (x i)) l (𝓝 z)) :
    Tendsto (fun i ↦ ratio (exp (x i)) (j i)/density (exp (x i))) l
      (𝓝 (normalCDF z)) := by
  have ht := (early_limit hj hx hc).div (profile_limit.comp hx) constant_pos.ne'
  rw [mul_div_cancel_left₀ _ constant_pos.ne'] at ht
  apply ht.congr'
  refine Eventually.of_forall (fun i ↦ ?_)
  exact mul_div_mul_left _ _ (by positivity : (exp (x i))^2 ≠ 0)

end Scales
end
end CollatzVisits

end Threshold

section TimeScale

/-
# The central limit window in units of shortcut steps

Write t for the predicted first passage time. Rounding t + b√t down
to an integer perturbs the standardized cutoff by a vanishing amount.
-/
open Filter Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def edgeTime (b t : ℝ) := t+b*√t

def horizon (b t : ℝ) := ⌊edgeTime b t⌋₊

lemma edge_ratio (b : ℝ) :
    Tendsto (fun t : ℝ ↦ edgeTime b t / t) atTop (𝓝 1) := by
  have ht := (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop).const_mul b
  have hu := ht.const_add 1
  rw [mul_zero,add_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_apply,edgeTime]
  field_simp
  linear_combination -b * sq_sqrt ht.le

lemma edge_top (b : ℝ) : Tendsto (edgeTime b) atTop atTop := by
  apply ((edge_ratio b).pos_mul_atTop zero_lt_one tendsto_id).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact div_mul_cancel₀ _ ht.ne'

lemma horizon_top (b : ℝ) : Tendsto (horizon b) atTop atTop :=
  tendsto_nat_floor_atTop.comp (edge_top b)

lemma horizon_ratio (b : ℝ) :
    Tendsto (fun t : ℝ ↦ (horizon b t:ℝ)/t) atTop (𝓝 1) := by
  have ht := (tendsto_nat_floor_div_atTop.comp (edge_top b)).mul (edge_ratio b)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [(edge_top b).eventually (eventually_gt_atTop 0)] with t ht
  simp only [Function.comp_apply,horizon]
  rw [div_mul_div_cancel₀ ht.ne']

lemma horizon_sqrt (b : ℝ) :
    Tendsto (fun t : ℝ ↦ √t/√(horizon b t)) atTop (𝓝 1) := by
  have ht := (horizon_ratio b).sqrt.inv₀ (by simp)
  rw [sqrt_one,inv_one] at ht
  exact ht.congr' (Eventually.of_forall fun t ↦ by rw [sqrt_div (by positivity),inv_div])

lemma rounding_limit (b : ℝ) :
    Tendsto (fun t : ℝ ↦ ((horizon b t:ℝ)-edgeTime b t)/√(horizon b t)) atTop (𝓝 0) := by
  have hh : Tendsto (fun t : ℝ ↦ √(horizon b t)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (horizon_top b))
  have h1 : Tendsto (fun t : ℝ ↦ (-1:ℝ)/√(horizon b t)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds
  · exact Eventually.of_forall fun t ↦ div_le_div_of_nonneg_right
      (by unfold horizon;linarith [Nat.lt_floor_add_one (edgeTime b t)]) (by positivity)
  filter_upwards [(edge_top b).eventually (eventually_ge_atTop 0)] with t ht
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.floor_le ht)) (by positivity)

def width (z : ℝ) := z * stepSize / speed

lemma cutoff_limit (z : ℝ) :
    Tendsto (fun t : ℝ ↦ centeredCut (horizon (width z) t) (speed*t)) atTop (𝓝 z) := by
  let b := width z
  have ht := (((rounding_limit b).add ((horizon_sqrt b).const_mul b)).const_mul speed).div_const
    stepSize
  have hh : speed*(0+b*1)/stepSize = z := by
    have hv := speed_pos
    have hs := stepSize_pos
    unfold b width
    field_simp
    ring
  rw [hh] at ht
  apply ht.congr'
  refine Eventually.of_forall (fun t ↦ ?_)
  unfold centeredCut cutoff edgeTime b
  ring

def center (r : ℝ) := log r / speed

def deadline (z r : ℝ) := horizon (width z) (center r)

lemma center_top : Tendsto center atTop atTop := tendsto_log_atTop.atTop_div_const speed_pos

theorem deadline_limit (z : ℝ) :
    Tendsto (fun r : ℝ ↦ ratio r (deadline z r)/density r) atTop (𝓝 (normalCDF z)) := by
  have hh := threshold_limit ((horizon_top (width z)).comp center_top)
    (center_top.const_mul_atTop speed_pos) ((cutoff_limit z).comp center_top)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [Function.comp_apply,deadline,center,mul_div_cancel₀ _ speed_pos.ne',exp_log hr]

end Scales
end
end CollatzVisits

end TimeScale

section LengthLaw

/-
# The conditional central limit law of shortest incoming paths

A target y is marked at gain r if some m with r·m < y reaches y.
For each such y, ask for the smallest possible number of shortcut steps.
Every marked target has unit weight, independent of witness multiplicity.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def byTime (r : ℝ) (J y : ℕ) := ∃ m j : ℕ, j ≤ J ∧ r*m < y ∧ T^[j] m = y

lemma gain_by_time {r : ℝ} (hr : 1 < r) {J y : ℕ} (ha : attained r J y) :
    byTime r J y := by
  obtain ⟨m,j,hj,rfl,hq⟩ := ha
  have ho : 0 < odds j m := by
    by_contra! hn
    rw [show odds j m=0 by omega,pow_zero] at hq
    have hh : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    nlinarith
  have hh : 3^(odds j m)*m < 2^j*T^[j] m := by
    rw [← lift_error_id]
    exact Nat.lt_add_of_pos_left (correction_positive ho)
  have h1 : (3:ℝ)^(odds j m)*m < 2^j*T^[j] m := by exact_mod_cast hh
  refine ⟨m,j,hj,?_,rfl⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 2^j)
  rw [←mul_assoc,mul_comm (2^j)]
  exact (mul_le_mul_of_nonneg_right hq (by positivity)).trans_lt h1

lemma time_density {r : ℝ} (hr : 1 < r) (J : ℕ) :
    Tendsto (frequency (byTime r J)) atTop (𝓝 (ratio r J)) := by
  have he (y : ℕ) (hy : floorHeight r J ≤ y) : byTime r J y ↔ attained r J y := by
    refine ⟨?_,gain_by_time hr⟩
    rintro ⟨m,j,hj,hm,h⟩
    exact short_slope hr hy hj hm h
  obtain ⟨d,hd⟩ := translated_density (P:=byTime r J) (B:=floorHeight r J)
    (by positivity : 0 < 3^J) (fun y hy h ↦ gain_by_time hr (translate ((he y hy).mp h)))
  rw [← equal_on_tail hd (ratio_spec r J) _ he]
  exact hd

def fastFraction (z r : ℝ) (N : ℕ) :=
  (hits (byTime r (deadline z r)) N:ℝ)/hits (past r) N

lemma fast_limit {r : ℝ} (hr : 1 < r) (z : ℝ) :
    Tendsto (fastFraction z r) atTop (𝓝 (ratio r (deadline z r)/density r)) := by
  have hh := (time_density hr (deadline z r)).div (past_density hr) (density_pos hr).ne'
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  exact div_div_div_cancel_right₀ hn _ _

lemma available_time {r : ℝ} {y : ℕ} (hp : past r y) :
    ∃ j : ℕ, ∃ m : ℕ, r*m < y ∧ T^[j] m = y := by
  obtain ⟨m,j,h⟩ := hp
  exact ⟨j,m,h⟩

def shortest (r : ℝ) (y : ℕ) :=
  if h : past r y then Nat.find (available_time h) else 0

lemma shortest_spec {r : ℝ} {y : ℕ} (hp : past r y) :
    ∃ m : ℕ, r*m < y ∧ T^[shortest r y] m = y := by
  rw [shortest,dif_pos hp]
  exact Nat.find_spec (available_time hp)

lemma shortest_iff {r : ℝ} {J y : ℕ} :
    byTime r J y ↔ past r y ∧ shortest r y ≤ J := by
  constructor
  · rintro ⟨m,j,hj,hm,he⟩
    have hp : past r y := ⟨m,j,hm,he⟩
    refine ⟨hp,?_⟩
    rw [shortest,dif_pos hp]
    exact (Nat.find_min' (available_time hp) ⟨m,hm,he⟩).trans hj
  rintro ⟨hp,hj⟩
  obtain ⟨m,hm,he⟩ := shortest_spec hp
  exact ⟨m,_,hj,hm,he⟩

lemma shortest_pos {r : ℝ} (hr : 1 < r) {y : ℕ} (hp : past r y) : 0 < shortest r y := by
  obtain ⟨m,hm,he⟩ := shortest_spec hp
  by_contra! h
  rw [show shortest r y=0 by omega,Function.iterate_zero_apply] at he
  subst m
  exact hm.not_ge (le_mul_of_one_le_left (by positivity) hr.le)

def standardized (r : ℝ) (y : ℕ) :=
  ((shortest r y:ℝ) - center r)/(stepSize/speed * √(center r))

lemma standardized_iff {r : ℝ} (hr : 1 < r) (z : ℝ) (y : ℕ) :
    byTime r (deadline z r) y ↔ past r y ∧ standardized r y ≤ z := by
  have hv := speed_pos
  have hs := stepSize_pos
  have hc : 0 < center r := div_pos (log_pos hr) hv
  rw [shortest_iff,deadline,horizon,standardized,div_le_iff₀ (by positivity)]
  apply and_congr_right
  intro hp
  rw [sub_le_iff_le_add',show z*(stepSize/speed * √(center r))=width z*√(center r) by
    unfold width;ring]
  change shortest r y ≤ ⌊edgeTime (width z) (center r)⌋₊ ↔
    (shortest r y:ℝ) ≤ edgeTime (width z) (center r)
  by_cases he : 0 ≤ edgeTime (width z) (center r)
  · exact Nat.le_floor_iff he
  rw [Nat.floor_of_nonpos (le_of_not_ge he)]
  have hh := shortest_pos hr hp
  have ht : 0 < (shortest r y:ℝ) := by exact_mod_cast hh
  constructor <;> intro <;> exfalso <;> first | omega | linarith

def lengthCDF (z r : ℝ) (N : ℕ) :=
  (hits (fun y ↦ past r y ∧ standardized r y ≤ z) N:ℝ)/hits (past r) N

/-- The shortest shortcut length needed to reach a high-gain target,
centered at log(r)/speed and scaled by (stepSize/speed) times the
square root of that center, has limiting Gaussian law of variance 3.
Height tends to infinity first, and both thresholds use actual paths. -/
theorem shortest_path_clt (z : ℝ) :
    (∀ r : ℝ, 1 < r → Tendsto (lengthCDF z r) atTop
      (𝓝 (ratio r (deadline z r)/density r))) ∧
    Tendsto (fun r : ℝ ↦ ratio r (deadline z r)/density r) atTop (𝓝 (normalCDF z)) := by
  refine ⟨?_,deadline_limit z⟩
  intro r hr
  have he : byTime r (deadline z r) = fun y ↦ past r y ∧ standardized r y ≤ z :=
    funext fun y ↦ propext (standardized_iff hr z y)
  have hh := fast_limit hr z
  unfold fastFraction at hh
  rw [he] at hh
  exact hh
end Scales
end
end CollatzVisits

end LengthLaw

section UniformSlope

/-
# Explicit discrepancy for the finite multiplier test

At horizon J the test is exactly periodic from height 3^J.
This gives a uniform comparison for every real gain threshold.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma untranslate {r : ℝ} {J y : ℕ} (hy : 3^J ≤ y) (ha : attained r J (y+3^J)) :
    attained r J y := by
  obtain ⟨m,j,hj,he,hq⟩ := ha
  have hu : 2^j*(y+3^J) ≤ 3^(odds j m)*m + 3^J := by
    rw [← he]
    have hh := affine_cap j m
    rw [mul_add,mul_one] at hh
    exact (Nat.le_add_right _ _).trans (hh.trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hj) _))
  let k := 3^(J-odds j m)
  have hk : 3^(odds j m)*k = 3^J := by
    unfold k
    rw [← pow_add,Nat.add_sub_of_le ((odds_le _ _).trans hj)]
  have hm : 2^j*k ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^(odds j m))
    rw [mul_left_comm,hk]
    rw [mul_add] at hu
    have := hy.trans (Nat.le_mul_of_pos_left _ (by positivity : 0<2^j))
    omega
  obtain ⟨a,hm⟩ := Nat.exists_eq_add_of_le hm
  have hh : odds j m = odds j a := by rw [hm,(lift_block _ _ _).1]
  refine ⟨a,j,hj,?_,by rwa [←hh]⟩
  rw [hm,(lift_block _ _ _).2,← hh,hk,add_comm] at he
  exact Nat.add_right_cancel he

lemma period_discrepancy {P : ℕ → Prop} {p N : ℕ} {μ : ℝ}
    (hp : 0 < p) (hN : p ≤ N) (hP : ∀ n ≥ p, P (n+p) ↔ P n)
    (hμ : Tendsto (frequency P) atTop (𝓝 μ)) (h0 : 0 ≤ μ) (h1 : μ ≤ 1) :
    |(hits P N:ℝ) - N*μ| ≤ 2*p := by
  obtain ⟨d,hd⟩ := recurring_count hP
  have hlim := ((hμ.comp ((at_scale 2 (by decide)).comp (at_scale p hp))).const_mul 2).sub
    (hμ.comp (at_scale p hp))
  rw [show (2:ℝ)*μ-μ=μ by ring] at hlim
  have he : μ = (d:ℝ)/p := by
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpk := Nat.le_mul_of_pos_right p hk
    have h2 : hits P (2*(p*k)) = hits P (p*k) + d*k := by
      rw [two_mul,hd _ hpk]
    simp only [Function.comp_apply,frequency,h2]
    have h3 : 0 < k := hk
    push_cast
    field_simp
    ring
  let a := p + (N-p)%p
  let k := (N-p)/p
  have ha : p ≤ a := Nat.le_add_right _ _
  have hb : a ≤ p+p := Nat.add_le_add_left (Nat.mod_lt _ hp).le _
  have hnk : N = a+p*k := by
    unfold a k;rw [add_assoc,Nat.mod_add_div,Nat.add_sub_of_le hN]
  have hcnt : hits P N = hits P a + d*k := by rw [hnk];exact hd _ ha k
  have heq : (hits P N:ℝ) - N*μ = (hits P a:ℝ) - a*μ := by
    rw [hcnt,hnk,he]
    push_cast
    field_simp
    ring
  have hle : (hits P a:ℝ) ≤ a := by exact_mod_cast hits_le P a
  have ha' : (a:ℝ) ≤ p+(p:ℝ) := by exact_mod_cast hb
  rw [heq,abs_le]
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg a) h0,
    mul_le_of_le_one_right (Nat.cast_nonneg a) h1,show (0:ℝ)≤hits P a by positivity]

lemma slope_discrepancy (r : ℝ) {J N : ℕ} (hN : 3^J ≤ N) :
    |(hits (attained r J) N:ℝ) - N*ratio r J| ≤ 2*3^J := by
  have h := period_discrepancy (by positivity : 0<3^J) hN
    (fun _ hn ↦ ⟨untranslate hn,translate⟩) (ratio_spec r J) (ratio_nonneg _ _) (ratio_le _ _)
  simpa using h

end Scales
end
end CollatzVisits

end UniformSlope

section VisitScales

/-
# Sparse unions at a height growing with the gain threshold

The lower height requirement is N ≥ 2^(40h). The sparse-visit bound
suffices up to height 2^(195h). At yet larger heights we use a second
fixed advance, so the factor multiplying the number of roots stays
quadratic in h however large N gets.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def survival := (85:ℝ)/88

lemma survival_pos : 0 < survival := by norm_num [survival]

lemma visited_mid {N h : ℕ} (hN : 2^(40*h) ≤ N) (hm : N < 2^(195*h)) (R : Finset ℕ) :
    ((visited R N).card:ℝ) ≤ 14*N*survival^(40*h) + R.card*(195*(h:ℝ))^2 := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  let k := Nat.log 2 N+1
  have h1 : N < 2^k := Nat.lt_pow_succ_log_self (by decide : 1<2) N
  have h2 : 2^k ≤ 2*N := by
    unfold k
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')
  have h3 : 40*h ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (hN.trans h1.le)
  have h4 : k ≤ 195*h := Nat.succ_le_of_lt
    ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.pow_log_le_self 2 hn.ne').trans_lt hm))
  have hsub : visited R N ⊆ visited R (2^k) :=
    fun _ hx ↦ mem_visited.mpr ⟨(mem_visited.mp hx).1.trans h1,(mem_visited.mp hx).2⟩
  have hp := (Rat.cast_le (K:=ℝ)).mpr (visited_bound R k)
  push_cast at hp
  apply ((Nat.cast_le.mpr (card_le_card hsub)).trans hp).trans
  apply add_le_add
  · rw [show (rate:ℝ) = 2*survival by norm_num [rate,survival],mul_pow]
    have ha : (2:ℝ)^k ≤ 2*N := by exact_mod_cast h2
    have hg : survival^k ≤ survival^(40*h) :=
      pow_le_pow_of_le_one survival_pos.le (by norm_num [survival]) h3
    have hs := survival_pos
    linarith only [mul_le_mul ha hg (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h4) 2) (by positivity)

lemma visited_high {N h : ℕ} (hh : 1 ≤ h) (hN : 2^(195*h) ≤ N) (R : Finset ℕ) :
    ((visited R N).card:ℝ) ≤ 6*N/2^(3*h) + R.card*(195*(h:ℝ))^2 := by
  have ht : 2^(3*h+64*(3*h)) ≤ N := by rwa [show 3*h+64*(3*h)=195*h by omega]
  have hl : 2^(64*(3*h)) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (by omega : 64*(3*h) ≤ 195*h)).trans hN
  have hp : 2^(3*h) ≤ N :=
    (Nat.pow_le_pow_right (by decide) (by omega : 3*h ≤ 195*h)).trans hN
  have he := dense_small (by omega : 3*h+3*h ≤ 2*(3*h)) hl
  have hb := Nat.mul_le_mul_right (2^(3*h)) (transfer_count ht R)
  rw [add_mul,add_mul,add_mul,one_mul] at hb
  have hd := Nat.div_mul_le_self N (2^(3*h))
  have hu : (visited R N).card * 2^(3*h) ≤
      6*N + R.card*(195*h)^2*2^(3*h) := by
    have h1 : 64*(3*h) ≤ (195*h)^2 := by nlinarith
    have := Nat.mul_le_mul_right (2^(3*h)) (Nat.mul_le_mul_left R.card h1)
    omega
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity),sub_mul,sub_le_iff_le_add]
  exact_mod_cast hu

def rareRoots (N h : ℕ) := denseTail (N/2^h+1) (22*h) 0

lemma rare_bound {N h : ℕ} (hN : 2^(40*h) ≤ N) :
    ((rareRoots N h).card:ℝ)*2^h ≤ 6*N*survival^(22*h) := by
  have hp : 2^h ≤ N :=
    (Nat.pow_le_pow_right (by decide) (by omega : h ≤ 40*h)).trans hN
  have hj : 2^(22*h)*2^h ≤ N := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega : 22*h+h ≤ 40*h)).trans hN
  have h1 : (N/2^h+1+2^(22*h))*2^h ≤ 3*N := by
    rw [add_mul,add_mul,one_mul]
    have := Nat.div_mul_le_self N (2^h)
    omega
  have hh : (((N/2^h+1:ℕ):ℝ) + 2^(22*h))*2^h ≤ 3*N := by exact_mod_cast h1
  have hr := (Rat.cast_le (K:=ℝ)).mpr (dense_bound (N/2^h+1) (22*h) 0)
  rw [pow_zero,mul_one] at hr
  push_cast at hr
  unfold rareRoots survival
  apply (mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ)≤2^h)).trans
  push_cast at hh
  linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (85/88:ℝ)^(22*h))]

lemma all_visits {N h : ℕ} (hh : 1 ≤ h) (hN : 2^(40*h) ≤ N) (R : Finset ℕ) :
    ((visited R N).card:ℝ) ≤
      14*N*survival^(40*h) + 6*N/2^(3*h) + R.card*(195*(h:ℝ))^2 := by
  by_cases hg : N < 2^(195*h)
  · exact (visited_mid hN hg _).trans
      (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
  have hs := survival_pos
  linarith [visited_high hh (le_of_not_gt hg) R,show 0 ≤ 14*N*survival^(40*h) by positivity]
end Scales
end
end CollatzVisits

end VisitScales

section MovingBounds

/-
# Integer target counts at moving cutoffs

At horizon 22h, a target y ≥ 2^(36h) reached in time has a
multiplier at least (1−2⁻ʰ) times the actual ratio.
A later first success comes from a sparse set of possible roots.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def reduced (h : ℕ) (r : ℝ) := (1-(1/2:ℝ)^h)*r

lemma period_size {h J : ℕ} (hj : J ≤ 22*h) : 3^J ≤ 2^(35*h) := by
  apply (Nat.pow_le_pow_right (by decide) hj).trans
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

lemma short_reduced {h J y : ℕ} {r : ℝ} (hr : 0 < r) (hj : J ≤ 22*h)
    (hy : 2^(36*h) ≤ y) (hp : byTime r J y) : attained (reduced h r) J y := by
  obtain ⟨m,j,hj',hm,he⟩ := hp
  refine ⟨m,j,hj',he,?_⟩
  have h0 : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hs : 3^J*2^h ≤ y := by
    apply (Nat.mul_le_mul_right _ (period_size hj)).trans
    rwa [← pow_add,show 35*h+h=36*h by omega]
  have hh : (3:ℝ)^J ≤ (1/2:ℝ)^h*y := by
    rw [div_pow,one_pow,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact_mod_cast hs
  have ht : 2^j*y ≤ 3^(odds j m)*m + 3^J := by
    rw [← he]
    have hv := affine_cap j m
    rw [mul_add,mul_one] at hv
    exact (Nat.le_add_right _ _).trans (hv.trans
      (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hj') _))
  have hu : (2:ℝ)^j*y ≤ 3^(odds j m)*m + (1/2:ℝ)^h*y :=
    le_trans (by exact_mod_cast ht) (add_le_add le_rfl hh)
  have he' : (1/2:ℝ)^h*y ≤ 2^j*((1/2:ℝ)^h*y) :=
    le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<y)
  unfold reduced
  linarith only [mul_le_mul_of_nonneg_left hu hr.le,mul_le_mul_of_nonneg_left he' hr.le,
    mul_lt_mul_of_pos_left hm (by positivity : (0:ℝ)<3^(odds j m))]

lemma not_short {h N y : ℕ} {r : ℝ} (hh : 1 ≤ h) (hr : (2:ℝ)^h ≤ r)
    (hu : r ≤ 4*2^h) (hy : y<N) (hl : 2^(36*h) ≤ y)
    (hp : past r y) (hn : ¬ byTime r (22*h) y) :
    y ∈ visited (rareRoots N h) N := by
  have hr' : 1 < r := (one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : h≠0)).trans_le hr
  have hr0 : 0 < r := zero_lt_one.trans hr'
  obtain ⟨m,j,hm,he⟩ := hp
  have hx : m < ⌈(y:ℝ)/r⌉₊ := Nat.lt_ceil.mpr ((lt_div_iff₀ hr0).mpr (by rwa [mul_comm]))
  obtain ⟨x,k,hx,hk,hh'⟩ := last_merge hx he
  have hx' : r*x < y := by
    rw [mul_comm]
    exact (lt_div_iff₀ hr0).mp (Nat.lt_ceil.mp hx)
  have hk' : 22*h < k := lt_of_not_ge (fun h ↦ hn ⟨x,k,h,hx',hk⟩)
  have h1 : (y:ℝ) ≤ r*T^[22*h] x := by
    rw [mul_comm]
    exact (div_le_iff₀ hr0).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hh' (22*h) (by omega) hk'.le)))
  have h2 : r*2^(22*h) ≤ (y:ℝ) := by
    apply (mul_le_mul_of_nonneg_right hu (by positivity)).trans
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_add,← pow_add]
    exact_mod_cast (Nat.pow_le_pow_right (by decide) (by omega : 2+h+22*h ≤ 36*h)).trans hl
  have h3 : 2^h*x ≤ N := by
    have hx2 : (2:ℝ)^h*x < y := (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt hx'
    exact (show 2^h*x < y by exact_mod_cast hx2).le.trans hy.le
  have h4 : x < N/2^h+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).mpr (by rwa [mul_comm]))
  have h5 := long_origin hr' hy h2 hx' h1
  exact mem_visited.mpr ⟨hy,x,mem_filter.mpr ⟨mem_range.mpr h4,(mem_filter.mp h5).2⟩,k,hk⟩

lemma times_count {h J N : ℕ} {r : ℝ} (hr : 1 < r) (hj : J ≤ 22*h) (hN : 2^(40*h) ≤ N) :
    (N:ℝ)*ratio r J - 3*2^(36*h) ≤ hits (byTime r J) N ∧
    (hits (byTime r J) N:ℝ) ≤ N*ratio (reduced h r) J + 3*2^(36*h) := by
  have ht : 3^J ≤ 2^(36*h) := (period_size hj).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have ht' : (3:ℝ)^J ≤ 2^(36*h) := by exact_mod_cast ht
  have hu := ht.trans ((Nat.pow_le_pow_right (by decide) (by omega : 36*h ≤ 40*h)).trans hN)
  have hs : hits (attained r J) N ≤ hits (byTime r J) N := by
    apply card_le_card
    intro y hy
    exact joint_mem.mpr ⟨(joint_mem.mp hy).1,gain_by_time hr (joint_mem.mp hy).2⟩
  have hb : hits (byTime r J) N ≤ hits (attained (reduced h r) J) N + 2^(36*h) := by
    have hsub : upto (byTime r J) N ⊆ upto (attained (reduced h r) J) N ∪ range (2^(36*h)) := by
      intro y hy
      obtain ⟨hy,hp⟩ := joint_mem.mp hy
      by_cases hl : y < 2^(36*h)
      · exact mem_union_right _ (mem_range.mpr hl)
      exact mem_union_left _ (joint_mem.mpr
        ⟨hy,short_reduced (zero_lt_one.trans hr) hj (le_of_not_gt hl) hp⟩)
    simpa only [card_range,upto,hits] using (card_le_card hsub).trans (card_union_le _ _)
  have h1 := (Nat.cast_le (α:=ℝ)).mpr hs
  have h2 := (Nat.cast_le (α:=ℝ)).mpr hb
  push_cast at h2
  constructor
  · linarith only [h1,ht',(abs_le.mp (slope_discrepancy r hu)).1,
      show 0 ≤ (2:ℝ)^(36*h) by positivity]
  linarith only [h2,ht',(abs_le.mp (slope_discrepancy (reduced h r) hu)).2]

lemma missed_count {h N : ℕ} {r : ℝ} (hh : 1 ≤ h) (hr : (2:ℝ)^h ≤ r)
    (hu : r ≤ 4*2^h) :
    hits (past r) N ≤ hits (byTime r (22*h)) N + 2^(36*h) + (visited (rareRoots N h) N).card := by
  have hsub : upto (past r) N ⊆ (upto (byTime r (22*h)) N ∪ range (2^(36*h))) ∪
      visited (rareRoots N h) N := by
    intro y hy
    obtain ⟨hy,hp⟩ := joint_mem.mp hy
    by_cases hb : byTime r (22*h) y
    · exact mem_union_left _ (mem_union_left _ (joint_mem.mpr ⟨hy,hb⟩))
    by_cases hl : y < 2^(36*h)
    · exact mem_union_left _ (mem_union_right _ (mem_range.mpr hl))
    exact mem_union_right _ (not_short hh hr hu (mem_range.mp hy) (le_of_not_gt hl) hp hb)
  have hv := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  simpa only [card_range,upto,hits] using hv

end Scales
end
end CollatzVisits

end MovingBounds

section MovingError

/-
# A uniform error term for growing gain thresholds

Each base in the error bound is strictly below one.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def residual (h : ℕ) :=
  16 * (4*(1/4:ℝ)^h + 14*(4*survival^40)^h + 6*(1/2:ℝ)^h +
    6*195^2*((h:ℝ)^2*(2*survival^22)^h))

lemma residual_zero : Tendsto residual atTop (𝓝 0) := by
  have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/4) (by norm_num)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num [survival] : (0:ℝ)≤4*survival^40) (by norm_num [survival])
  have h3 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have h4 := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (by norm_num [survival] : (0:ℝ)≤2*survival^22) (by norm_num [survival])
  unfold residual
  simpa only [mul_zero,add_zero] using
    (((((h1.const_mul 4).add (h2.const_mul 14)).add (h3.const_mul 6)).add
      (h4.const_mul (6*195^2))).const_mul 16)

lemma residual_bound {N h : ℕ} {r : ℝ} (hh : 1 ≤ h) (hN : 2^(40*h) ≤ N)
    (hr : 0 ≤ r) (hu : r ≤ 4*2^h) :
    r^2 * (4*2^(36*h) + (visited (rareRoots N h) N).card) ≤ residual h * N := by
  have h1 : ((2:ℝ)^h)^2 * 2^(36*h) ≤ (1/4:ℝ)^h * N := by
    rw [div_pow,one_pow,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_mul,← pow_add,← pow_add,
      show h*2+36*h+2*h=40*h by omega]
    exact_mod_cast hN
  have h2 : ((2:ℝ)^h)^2 * (14*N*survival^(40*h)) = 14*(4*survival^40)^h * N := by
    rw [show (4:ℝ)=2^2 by norm_num,mul_pow,← pow_mul,← pow_mul,← pow_mul,
      show h*2=2*h by omega]
    ring
  have h3 : ((2:ℝ)^h)^2 * (6*N/2^(3*h)) = 6*(1/2:ℝ)^h * N := by
    rw [div_pow,one_pow,show 3*h=h*3 by omega,pow_mul]
    field_simp
  have h4 : ((2:ℝ)^h)^2 * ((rareRoots N h).card*(195*(h:ℝ))^2) ≤
      6*195^2*((h:ℝ)^2*(2*survival^22)^h) * N := by
    have ht := mul_le_mul_of_nonneg_right (rare_bound hN) (by positivity :
      (0:ℝ) ≤ 2^h*(195*(h:ℝ))^2)
    rw [mul_pow (2:ℝ) (survival^22),← pow_mul survival 22 h]
    linarith only [ht]
  have hv := mul_le_mul_of_nonneg_left (all_visits hh hN (rareRoots N h))
    (sq_nonneg ((2:ℝ)^h))
  unfold residual
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hu 2) (by positivity :
    (0:ℝ) ≤ 4*2^(36*h) + (visited (rareRoots N h) N).card)).trans
  linarith only [h1,h2,h3,h4,hv]

end Scales
end
end CollatzVisits

end MovingError

section Simultaneous

/-
# Simultaneous height and gain cutoffs

The order of limits can be removed throughout N ≥ r^40.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def empirical (r : ℝ) (N : ℕ) := r^2*frequency (past r) N

lemma time_compare {h N J : ℕ} {r : ℝ} (hh : 1 ≤ h) (hN : 2^(40*h) ≤ N)
    (hr : 1 < r) (hu : r ≤ 4*2^h) (hj : J ≤ 22*h) :
    r^2*ratio r J - residual h ≤ r^2*frequency (byTime r J) N ∧
    r^2*frequency (byTime r J) N ≤ r^2*ratio (reduced h r) J + residual h := by
  have h0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hc := residual_bound hh hN (zero_lt_one.trans hr).le hu
  obtain ⟨ha,hb⟩ := times_count hr hj hN
  have h1 : 0 ≤ r^2*(2^(36*h) + (visited (rareRoots N h) N).card) := by positivity
  rw [frequency,←mul_div_assoc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · linarith only [hc,h1,mul_le_mul_of_nonneg_left ha (sq_nonneg r)]
  linarith only [hc,h1,mul_le_mul_of_nonneg_left hb (sq_nonneg r)]

lemma empirical_compare {h N : ℕ} {r : ℝ} (hh : 1 ≤ h) (hN : 2^(40*h) ≤ N)
    (hr : (2:ℝ)^h ≤ r) (hu : r ≤ 4*2^h) :
    r^2*ratio r (22*h) - residual h ≤ empirical r N ∧
    empirical r N ≤ r^2*ratio (reduced h r) (22*h) + residual h := by
  have h0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hr' : 1 < r := (one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : h≠0)).trans_le hr
  constructor
  · apply (time_compare hh hN hr' hu le_rfl).1.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply compare_frequency
    rintro _ ⟨m,j,_,hm,he⟩
    exact ⟨m,j,hm,he⟩
  have hc := residual_bound hh hN (zero_lt_one.trans hr').le hu
  have h1 := (times_count hr' (le_refl (22*h)) hN).2
  have h2 := (Nat.cast_le (α:=ℝ)).mpr (missed_count (N:=N) hh hr hu)
  push_cast at h2
  rw [empirical,frequency,←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hc,mul_le_mul_of_nonneg_left h1 (sq_nonneg r),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg r)]

lemma density_compare {h : ℕ} {r : ℝ} (hh : 1 ≤ h) (hr : (2:ℝ)^h ≤ r)
    (hu : r ≤ 4*2^h) :
    allMass r ≤ r^2*ratio (reduced h r) (22*h) + residual h := by
  have hr' : 1 < r := (one_lt_pow₀ (by norm_num : (1:ℝ)<2) (by omega : h≠0)).trans_le hr
  apply le_of_tendsto ((past_density hr').const_mul (r^2))
  filter_upwards [eventually_ge_atTop (2^(40*h))] with N hN
  exact (empirical_compare hh hN hr hu).2

def slack (h : ℕ) := 1-(1/2:ℝ)^h

lemma slack_range {h : ℕ} (hh : 1 ≤ h) : 1/2 ≤ slack h ∧ slack h ≤ 1 := by
  unfold slack
  have ht := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hh
  constructor <;> linarith [show 0 ≤ (1/2:ℝ)^h by positivity]

lemma empirical_squeeze {h N : ℕ} {r : ℝ} (hh : 1 ≤ h) (hN : 2^(40*h) ≤ N)
    (hr : (2:ℝ)^h ≤ r) (hu : r ≤ 2*2^h) :
    slack h ^ 2 * (allMass (r/slack h) - residual h) - residual h ≤ empirical r N ∧
    empirical r N ≤ allMass (slack h * r)/(slack h)^2 + residual h := by
  obtain ⟨hlo,hhi⟩ := slack_range hh
  have hs : 0 < slack h := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hv : r ≤ 4*2^h := by linarith
  have ht := empirical_compare hh hN hr hv
  constructor
  · have h1 : (2:ℝ)^h ≤ r/slack h :=
      hr.trans (le_div_self hr0.le hs hhi)
    have h2 : r/slack h ≤ 4*2^h := by
      rw [div_le_iff₀ hs]
      nlinarith [mul_le_mul_of_nonneg_right hlo (by positivity : (0:ℝ)≤2^h)]
    have hd := density_compare hh h1 h2
    rw [show reduced h (r/slack h) = r by
      change slack h * (r/slack h) = r
      exact mul_div_cancel₀ _ hs.ne'] at hd
    apply le_trans _ ht.1
    apply sub_le_sub _ le_rfl
    apply (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hd) (sq_nonneg (slack h))).trans
    rw [←mul_assoc,←mul_pow,mul_div_cancel₀ _ hs.ne']
  apply ht.2.trans
  apply add_le_add _ le_rfl
  rw [allMass,mul_pow,mul_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ hs.ne')]
  exact mul_le_mul_of_nonneg_left (ratio_le_density _ _) (sq_nonneg _)

def band (r : ℝ) := Nat.log 2 ⌊r⌋₊

lemma band_size {r : ℝ} (hr : 1 ≤ r) : (2:ℝ)^(band r) ≤ r ∧ r ≤ 2*2^(band r) := by
  have h : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by simpa using hr)
  have h2 : ⌊r⌋₊ < 2^(band r+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  constructor
  · apply le_trans _ (Nat.floor_le (by linarith : 0 ≤ r))
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊r⌋₊ ≠ 0)
  apply (Nat.lt_floor_add_one r).le.trans
  rw [pow_succ'] at h2
  exact_mod_cast Nat.succ_le_of_lt h2

lemma band_top : Tendsto band atTop atTop := by
  apply tendsto_atTop.2
  intro h
  filter_upwards [eventually_ge_atTop ((2:ℝ)^h)] with r hr
  exact Nat.le_log_of_pow_le (by decide : 1<2) (Nat.le_floor (by exact_mod_cast hr))

lemma band_height {r : ℝ} {N : ℕ} (hr : 1 ≤ r) (hN : r^40 ≤ N) :
    2^(40*band r) ≤ N := by
  have ht := (pow_le_pow_left₀ (by positivity) (band_size hr).1 40).trans hN
  rw [←pow_mul,mul_comm (band r)] at ht
  exact_mod_cast ht

lemma slack_limit : Tendsto slack atTop (𝓝 1) := by
  unfold slack
  simpa only [sub_zero] using half_limit.const_sub 1

theorem simultaneous_inverse_square {ι : Type} {l : Filter ι} {r : ι → ℝ} {N : ι → ℕ}
    (hr : Tendsto r l atTop) (hN : ∀ᶠ i in l, (r i)^40 ≤ N i) :
    Tendsto (fun i ↦ empirical (r i) (N i)) l (𝓝 constant) := by
  have hb := band_top.comp hr
  have hs := slack_limit.comp hb
  have he := residual_zero.comp hb
  have h1 := inverse_square_limit.comp (hs.pos_mul_atTop zero_lt_one hr)
  have h2 := inverse_square_limit.comp (hr.atTop_mul_pos (by simp : 0 < (1:ℝ)⁻¹)
    (hs.inv₀ one_ne_zero))
  have hut := (h1.div (hs.pow 2) (by norm_num)).add he
  have hlt := ((hs.pow 2).mul (h2.sub he)).sub he
  rw [one_pow,div_one,add_zero] at hut
  rw [one_pow,sub_zero,one_mul,sub_zero] at hlt
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlt hut
  · filter_upwards [hN,hb.eventually (eventually_ge_atTop 1),
      hr.eventually (eventually_ge_atTop 1)] with i hi hbi hri
    have hh := empirical_squeeze hbi (band_height hri hi) (band_size hri).1 (band_size hri).2
    simpa only [allMass,Function.comp_apply,div_eq_mul_inv] using hh.1
  filter_upwards [hN,hb.eventually (eventually_ge_atTop 1),
    hr.eventually (eventually_ge_atTop 1)] with i hi hbi hri
  exact (empirical_squeeze hbi (band_height hri hi) (band_size hri).1 (band_size hri).2).2

end Scales
end
end CollatzVisits

end Simultaneous

section MovingNormal

/-
# A simultaneous Gaussian limit for the shortest path

The window in shortcut steps is eventually inside the period horizon.
A vanishing adjustment to the multiplier leaves its limit unchanged.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma speed_estimate : up ≤ 6*speed := by
  have ht : 10*up ≤ 18*down := by
    rw [← exp_le_exp,up,down]
    rw [show (10:ℝ)=(10:ℕ) by norm_num,show (18:ℝ)=(18:ℕ) by norm_num,
      exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]
    norm_num
  unfold speed
  linarith

lemma deadline_top (z : ℝ) : Tendsto (deadline z) atTop atTop :=
  (horizon_top _).comp center_top

lemma deadline_center (z : ℝ) :
    Tendsto (fun r : ℝ ↦ (deadline z r:ℝ)/center r) atTop (𝓝 1) :=
  (horizon_ratio (width z)).comp center_top

lemma early_enough (z : ℝ) : ∀ᶠ r : ℝ in atTop, deadline z r ≤ 22*band r := by
  filter_upwards [eventually_gt_atTop (1:ℝ),band_top.eventually (eventually_ge_atTop 2),
    (deadline_center z).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))] with r hr hb ht
  have hs := speed_pos
  have hc : 0 < center r := div_pos (log_pos hr) hs
  have hl : log r ≤ ((band r:ℝ)+1)*up := by
    have hh := log_le_log (zero_lt_one.trans hr) (band_size hr.le).2
    rw [log_mul (by norm_num) (by positivity),log_pow] at hh
    unfold up
    linarith
  have h1 : center r ≤ 6*((band r:ℝ)+1) := by
    rw [center,div_le_iff₀ hs]
    apply hl.trans
    linarith only [mul_le_mul_of_nonneg_left speed_estimate
      (by positivity : 0 ≤ (band r:ℝ)+1)]
  have h2 := (div_lt_iff₀ hc).mp ht
  have h3 : (2:ℝ) ≤ band r := by exact_mod_cast hb
  exact_mod_cast (show (deadline z r:ℝ) ≤ 22*band r by linarith)

lemma adjustment {a : ℝ → ℝ} (ha : Tendsto a atTop (𝓝 1)) (z : ℝ) :
    Tendsto (fun r : ℝ ↦ centeredCut (deadline z r) (log (a r*r))) atTop (𝓝 z) := by
  have hi := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (deadline_top z)))
  have hh := ((cutoff_limit z).comp center_top).sub
    ((hi.mul (ha.log one_ne_zero)).div_const stepSize)
  rw [zero_mul,zero_div,sub_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ha.eventually (lt_mem_nhds zero_lt_one)] with r hr h1
  simp only [Function.comp_apply,centeredCut,cutoff,deadline,log_mul h1.ne' hr.ne',
    center,mul_div_cancel₀ _ speed_pos.ne']
  ring

lemma adjusted_mass {a : ℝ → ℝ} (ha : Tendsto a atTop (𝓝 1)) (z : ℝ) :
    Tendsto (fun r : ℝ ↦ r^2 * ratio (a r*r) (deadline z r)) atTop
      (𝓝 (constant*normalCDF z)) := by
  have ht := tendsto_log_atTop.comp (ha.pos_mul_atTop zero_lt_one tendsto_id)
  have hh := (early_limit (deadline_top z) ht (adjustment ha z)).div (ha.pow 2) (by norm_num)
  rw [one_pow,div_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),
    ha.eventually (lt_mem_nhds zero_lt_one)] with r hr h1
  simp only [Pi.div_apply,Function.comp_apply,id_eq,early,exp_log (mul_pos h1 hr)]
  rw [mul_pow,mul_assoc,mul_div_cancel_left₀ _ (pow_ne_zero 2 h1.ne')]

lemma plain_mass (z : ℝ) :
    Tendsto (fun r : ℝ ↦ r^2 * ratio r (deadline z r)) atTop (𝓝 (constant*normalCDF z)) := by
  simpa only [one_mul] using adjusted_mass (a:=fun _ ↦ 1) tendsto_const_nhds z

theorem simultaneous_fast {ι : Type} {l : Filter ι} {r : ι → ℝ} {N : ι → ℕ}
    (hr : Tendsto r l atTop) (hN : ∀ᶠ i in l, (r i)^40 ≤ N i) (z : ℝ) :
    Tendsto (fun i ↦ (r i)^2 * frequency (byTime (r i) (deadline z (r i))) (N i))
      l (𝓝 (constant*normalCDF z)) := by
  have hs := slack_limit.comp band_top
  have he := residual_zero.comp (band_top.comp hr)
  have hh := ((adjusted_mass hs z).comp hr).add he
  have hl := ((plain_mass z).comp hr).sub he
  rw [add_zero] at hh
  rw [sub_zero] at hl
  have ht : ∀ᶠ i in l,
      (r i)^2*ratio (r i) (deadline z (r i)) - residual (band (r i)) ≤
        (r i)^2*frequency (byTime (r i) (deadline z (r i))) (N i) ∧
      (r i)^2*frequency (byTime (r i) (deadline z (r i))) (N i) ≤
        (r i)^2*ratio (reduced (band (r i)) (r i)) (deadline z (r i)) +
          residual (band (r i)) := by
    filter_upwards [hN,(band_top.comp hr).eventually (eventually_ge_atTop 1),
      hr.eventually (eventually_gt_atTop 1),hr.eventually (early_enough z)] with i hn hb hi hj
    have hu := (band_size hi.le).2
    exact time_compare hb (band_height hi.le hn) hi (by linarith) hj
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
    (ht.mono fun _ h ↦ h.1) (ht.mono fun _ h ↦ h.2)

theorem simultaneous_path_clt {ι : Type} {l : Filter ι} {r : ι → ℝ} {N : ι → ℕ}
    (hr : Tendsto r l atTop) (hN : ∀ᶠ i in l, (r i)^40 ≤ N i) (z : ℝ) :
    Tendsto (fun i ↦ lengthCDF z (r i) (N i)) l (𝓝 (normalCDF z)) := by
  have hh := (simultaneous_fast hr hN z).div (simultaneous_inverse_square hr hN) constant_pos.ne'
  rw [mul_div_cancel_left₀ _ constant_pos.ne'] at hh
  apply hh.congr'
  filter_upwards [hr.eventually (eventually_gt_atTop 1),hN] with i hi hn
  have hrp : 0 < r i := zero_lt_one.trans hi
  have hnp : (0:ℝ) < N i := lt_of_lt_of_le (by positivity) hn
  have he : byTime (r i) (deadline z (r i)) = fun y ↦ past (r i) y ∧ standardized (r i) y ≤ z :=
    funext fun y ↦ propext (standardized_iff hi z y)
  rw [Pi.div_apply,empirical,he,mul_div_mul_left _ _ (pow_ne_zero 2 hrp.ne')]
  exact div_div_div_cancel_right₀ hnp.ne' _ _
end Scales
end
end CollatzVisits

end MovingNormal

section ShortPeriod

/-
# A shorter period for the union of incoming word tests

Delete unnecessary initial steps. The slope at the first successful
inverse crossing barely overshoots the threshold. Thus the relevant
ternary period is at most 2r times the binary horizon period.
-/
open Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def digits (r : ℝ) (J : ℕ) := Nat.log 3 ⌊2*r*2^J⌋₊

def durationPeriod (r : ℝ) (J : ℕ) := 3^(digits r J)

lemma clipped_word {r : ℝ} (hr : 1 < r) {J y : ℕ} (hy : attained r J y) :
    ∃ m j : ℕ, j ≤ J ∧ T^[j] m = y ∧ r*2^j ≤ (3:ℝ)^(odds j m) ∧
      odds j m ≤ digits r J := by
  have h0 : 0 < r := zero_lt_one.trans hr
  obtain ⟨m,j,hj,he,hs⟩ := hy
  induction j generalizing m with
  | zero => simp at hs;linarith
  | succ j ih =>
    by_cases h : r*2^j ≤ (3:ℝ)^(odds j (T m))
    · exact ih (T m) (by omega) (by rwa [←Function.iterate_succ_apply]) h
    refine ⟨m,j+1,hj,he,hs,Nat.le_log_of_pow_le (by decide) (Nat.le_floor ?_)⟩
    push_cast
    have hc : odds (j+1) m ≤ odds j (T m)+1 := by rw [odds_succ];split <;> omega
    apply (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hc).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj) (by positivity : 0 ≤ 2*r))
    rw [pow_succ,pow_succ]
    linarith [show 0 < r*2^j by positivity]

lemma durationPeriod_bound {r : ℝ} (hr : 1 < r) (J : ℕ) :
    (durationPeriod r J:ℝ) ≤ 2*r*2^J := by
  have h1 : 1 ≤ 2*r*2^J :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have h : 1 ≤ ⌊2*r*2^J⌋₊ := Nat.le_floor (by simpa using h1)
  apply le_trans _ (Nat.floor_le (zero_le_one.trans h1))
  apply Nat.cast_le.mpr
  exact Nat.pow_log_le_self 3 (by omega : ⌊2*r*2^J⌋₊ ≠ 0)

lemma short_shift {r : ℝ} (hr : 1 < r) {J y : ℕ} (ha : attained r J y) :
    attained r J (y+durationPeriod r J) := by
  obtain ⟨m,j,hj,rfl,hs,hq⟩ := clipped_word hr ha
  let k := 3^(digits r J-odds j m)
  obtain ⟨hp,hu⟩ := lift_block j k m
  refine ⟨2^j*k+m,j,hj,?_,by rw [hp];exact hs⟩
  rw [hu,add_comm]
  unfold k durationPeriod
  rw [← pow_add,Nat.add_sub_of_le hq]

lemma short_back {r : ℝ} (hr : 1 < r) {J y : ℕ} (hy : durationPeriod r J ≤ y)
    (ha : attained r J (y+durationPeriod r J)) : attained r J y := by
  obtain ⟨m,j,hj,he,hs,hq⟩ := clipped_word hr ha
  let k := 3^(digits r J-odds j m)
  have hk : 3^(odds j m)*k = durationPeriod r J := by
    unfold k durationPeriod
    rw [←pow_add,Nat.add_sub_of_le hq]
  have hm : 2^j*k ≤ m := by
    have hu := upper j m
    have hh : 3^(odds j m) ≤ y :=
      (Nat.pow_le_pow_right (by decide) hq).trans hy
    have hh' := Nat.mul_le_mul_left (2^j) hh
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^(odds j m))
    rw [mul_left_comm,hk]
    rw [he,mul_add,mul_add,mul_comm (3^(odds j m)) (2^j)] at hu
    omega
  obtain ⟨a,hm⟩ := Nat.exists_eq_add_of_le hm
  have hh : odds j m = odds j a := by rw [hm,(lift_block _ _ _).1]
  refine ⟨a,j,hj,?_,by rwa [←hh]⟩
  rw [hm,(lift_block _ _ _).2,←hh,hk,add_comm] at he
  exact Nat.add_right_cancel he

lemma first_period {P : ℕ → Prop} {p : ℕ} (h : ∀ n, P n → P (n+p)) :
    2 * hits P p ≤ hits P (p+p) := by
  let U := upto P p
  let V := U.image (fun n ↦ n+p)
  have hs : U ∪ V ⊆ upto P (p+p) := by
    intro y hy
    rcases mem_union.mp hy with hy|hy
    · obtain ⟨he,hp⟩ := joint_mem.mp hy
      exact joint_mem.mpr ⟨mem_range.mpr ((mem_range.mp he).trans_le (Nat.le_add_right _ _)),hp⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨he,hp⟩ := joint_mem.mp hx
    exact joint_mem.mpr ⟨mem_range.mpr (Nat.add_lt_add_right (mem_range.mp he) _),h x hp⟩
  have hd : Disjoint U V := by
    apply disjoint_left.mpr
    intro y hy hw
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    have := mem_range.mp (joint_mem.mp hy).1
    omega
  have hv : V.card = U.card := card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h)
  have hu := card_le_card hs
  rw [card_union_of_disjoint hd,hv,← two_mul] at hu
  exact hu

lemma hits_mono {P : ℕ → Prop} {m n : ℕ} (h : m ≤ n) : hits P m ≤ hits P n :=
  card_le_card (filter_subset_filter _ (range_mono h))

lemma relative_period {P : ℕ → Prop} {p N : ℕ} {μ : ℝ} (hp : 0 < p)
    (hP : ∀ n, P n → P (n+p)) (hQ : ∀ n ≥ p, P (n+p) → P n)
    (hμ : Tendsto (frequency P) atTop (𝓝 μ)) (h0 : 0 ≤ μ) :
    ((N:ℝ) - 2*p)*μ ≤ hits P N ∧ (hits P N:ℝ) ≤ ((N:ℝ)+p)*μ := by
  obtain ⟨d,hd⟩ := recurring_count (D:=p) (p:=p) (P:=P)
    (fun n hn ↦ ⟨hQ n hn,hP n⟩)
  have hlim := ((hμ.comp ((at_scale 2 (by decide)).comp (at_scale p hp))).const_mul 2).sub
    (hμ.comp (at_scale p hp))
  rw [show (2:ℝ)*μ-μ=μ by ring] at hlim
  have he : μ = (d:ℝ)/p := by
    apply tendsto_nhds_unique hlim
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpk := Nat.le_mul_of_pos_right p hk
    have h2 : hits P (2*(p*k)) = hits P (p*k) + d*k := by
      rw [two_mul,hd _ hpk]
    simp only [Function.comp_apply,frequency,h2]
    have h3 : 0 < k := hk
    push_cast
    field_simp
    ring
  have hpd : (p:ℝ)*μ = d := by rw [he,mul_div_cancel₀ _ (by positivity)]
  have h1 : hits P p ≤ d := by
    have ht := first_period hP
    have hu := hd p le_rfl 1
    rw [mul_one,mul_one] at hu
    omega
  let k := N/p
  have hk1 : p*k ≤ N := Nat.mul_div_le N p
  have hk2 : N < p*(k+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have h2 : hits P N ≤ d*(k+1) := by
    apply (hits_mono hk2.le).trans
    rw [Nat.mul_succ,add_comm,hd p le_rfl k,Nat.mul_succ]
    omega
  have h3 : d*k ≤ hits P N + d := by
    apply le_trans _ (Nat.add_le_add_right (hits_mono hk1) _)
    cases k with
    | zero => simp
    | succ l =>
      rw [Nat.mul_succ p,add_comm (p*l) p,hd p le_rfl l,Nat.mul_succ]
      omega
  have hk : ((p:ℝ)*k ≤ N) ∧ ((N:ℝ) < p*(k+1)) :=
    ⟨by exact_mod_cast hk1,by exact_mod_cast hk2⟩
  have he1 : (hits P N:ℝ) ≤ d*(k+1) := by exact_mod_cast h2
  have he2 : (d:ℝ)*k ≤ hits P N + d := by exact_mod_cast h3
  rw [← hpd] at he1 he2
  constructor <;> linarith only [he1,he2,mul_le_mul_of_nonneg_right hk.1 h0,
    mul_le_mul_of_nonneg_right hk.2.le h0]

lemma relative_slope {r : ℝ} (hr : 1 < r) (J N : ℕ) :
    ((N:ℝ) - 4*r*2^J)*ratio r J ≤ hits (attained r J) N ∧
    (hits (attained r J) N:ℝ) ≤ ((N:ℝ)+2*r*2^J)*ratio r J := by
  have hp : 0 < durationPeriod r J := by unfold durationPeriod; positivity
  obtain ⟨h1,h2⟩ := relative_period (N:=N) hp (fun _ ↦ short_shift hr)
    (fun _ hn ↦ short_back hr hn) (ratio_spec r J) (ratio_nonneg r J)
  have hh := mul_le_mul_of_nonneg_right (durationPeriod_bound hr J) (ratio_nonneg r J)
  constructor <;> linarith only [h1,h2,hh]
end Scales
end
end CollatzVisits

end ShortPeriod

section TightClock

/-
# A comparison with error controlled by r times the binary period

The additive correction for a j-step word is at most (3/2)^j.
It fits into the height allowance 2^(J-h) times (27/32)^h
whenever 3h ≤ J and j ≤ J.
-/
open Filter Finset Real
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def driftSlack (r : ℝ) := 1 - (27/32:ℝ)^(band r)

lemma driftSlack_limit : Tendsto driftSlack atTop (𝓝 1) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (27/32:ℝ)) (by norm_num)).comp band_top
  unfold driftSlack
  simpa only [Function.comp_apply,sub_zero] using hh.const_sub 1

lemma driftSlack_high : ∀ᶠ r : ℝ in atTop, 1 < driftSlack r * r :=
  (driftSlack_limit.pos_mul_atTop zero_lt_one tendsto_id).eventually (eventually_gt_atTop 1)

lemma deadline_lower (z : ℝ) : ∀ᶠ r : ℝ in atTop, 3*band r ≤ deadline z r := by
  have hs : 4*speed ≤ up := by
    have ht : 3*down ≤ 2*up := by
      rw [←exp_le_exp,up,down,
        show (3:ℝ)=(3:ℕ) by norm_num,show (2:ℝ)=(2:ℕ) by norm_num,
        exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]
      norm_num
    unfold speed
    linarith
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (deadline_center z).eventually (lt_mem_nhds (by norm_num : (3:ℝ)/4<1))] with r hr ht
  have hc : 0 < center r := div_pos (log_pos hr) speed_pos
  have h1 := log_le_log (by positivity : 0<(2:ℝ)^(band r)) (band_size hr.le).1
  rw [log_pow] at h1
  have hg : 4*(band r:ℝ) ≤ center r := by
    rw [center,le_div_iff₀ speed_pos]
    unfold up at hs
    linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (band r))]
  have h2 := (lt_div_iff₀ hc).mp ht
  exact_mod_cast (show 3*(band r:ℝ) ≤ deadline z r by linarith)

lemma clock_room {j J h : ℕ} (hh : 3*h ≤ J) (hj : j ≤ J) :
    (3/2:ℝ)^j ≤ (27/32:ℝ)^h * 2^(J-h) := by
  apply (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3/2) hj).trans
  rw [show (3/2:ℝ)=3/4*2 by norm_num,mul_pow]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤3/4) (by norm_num) hh) (by positivity :
    0 ≤ (2:ℝ)^J)).trans
  rw [show (27/32:ℝ)=(3/4)^3*2 by norm_num,mul_pow,pow_mul,mul_assoc,←pow_add,
    Nat.add_sub_of_le (by omega)]

lemma tight_slope {r : ℝ} {J y : ℕ} (hr : 1 < r) (hJ : 3*band r ≤ J)
    (hy : 2^(J-band r) ≤ y) (hp : byTime r J y) :
    attained (driftSlack r*r) J y := by
  obtain ⟨m,j,hj,hm,he⟩ := hp
  have h0 : 0 < r := zero_lt_one.trans hr
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hg : (3/2:ℝ)^j ≤ (27/32:ℝ)^(band r) * y :=
    (clock_room hJ hj).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hy) (by positivity))
  rw [div_pow,div_le_iff₀ (by positivity)] at hg
  have ht : 2^j*y ≤ 3^(odds j m)*m + 3^j := by
    rw [← he]
    have hv := affine_cap j m
    rw [mul_add,mul_one] at hv
    exact (Nat.le_add_right _ _).trans hv
  have ht' : (2:ℝ)^j*y ≤ 3^(odds j m)*m + 3^j := by exact_mod_cast ht
  refine ⟨m,j,hj,he,?_⟩
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < y)
  unfold driftSlack
  linarith only [mul_le_mul_of_nonneg_left ht' h0.le,mul_le_mul_of_nonneg_left hg h0.le,
    mul_lt_mul_of_pos_left hm (by positivity : (0:ℝ)<3^(odds j m))]

def relativeCost (r : ℝ) (J N : ℕ) := r*2^J/N

lemma tight_window {r : ℝ} {J N : ℕ} (hr : 1 < r) (hJ : 3*band r ≤ J)
    (hn : 0 < N) (ha : 1 < driftSlack r*r) :
    (1-4*relativeCost r J N)*(r^2*ratio r J) ≤ r^2*frequency (byTime r J) N ∧
    r^2*frequency (byTime r J) N ≤
      (1+2*relativeCost r J N)*(r^2*ratio (driftSlack r*r) J) + 2*relativeCost r J N := by
  have h0 : 0 < r := zero_lt_one.trans hr
  have hl : hits (attained r J) N ≤ hits (byTime r J) N := by
    apply card_le_card
    intro y hy
    exact joint_mem.mpr ⟨(joint_mem.mp hy).1,gain_by_time hr (joint_mem.mp hy).2⟩
  have hu : hits (byTime r J) N ≤ hits (attained (driftSlack r*r) J) N + 2^(J-band r) := by
    have hs : upto (byTime r J) N ⊆ upto (attained (driftSlack r*r) J) N ∪ range (2^(J-band r)) := by
      intro y hy
      obtain ⟨hy,hp⟩ := joint_mem.mp hy
      by_cases h : y < 2^(J-band r)
      · exact mem_union_right _ (mem_range.mpr h)
      exact mem_union_left _ (joint_mem.mpr ⟨hy,tight_slope hr hJ (le_of_not_gt h) hp⟩)
    simpa only [card_range,hits,upto] using (card_le_card hs).trans (card_union_le _ _)
  have hi : r*2^(J-band r) ≤ 2*2^J := by
    apply (mul_le_mul_of_nonneg_right (band_size hr.le).2 (by positivity :
      (0:ℝ)≤2^(J-band r))).trans
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]
  have hk : driftSlack r*r ≤ r :=
    mul_le_of_le_one_left h0.le (sub_le_self _ (by positivity))
  have h1 := (relative_slope hr J N).1.trans (Nat.cast_le.mpr hl)
  have h2 := (Nat.cast_le (α:=ℝ)).mpr hu
  push_cast at h2
  have h3 := (relative_slope ha J N).2
  have h4 := mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ 2*2^J)
  have h5 := mul_le_mul_of_nonneg_right h4 (ratio_nonneg (driftSlack r*r) J)
  unfold frequency relativeCost
  constructor
  · field_simp
    linarith only [h1]
  field_simp
  rw [mul_comm r (driftSlack r)]
  linarith only [mul_le_mul_of_nonneg_left h2 h0.le,mul_le_mul_of_nonneg_left h3 h0.le,
    mul_le_mul_of_nonneg_left h5 h0.le,hi]
end Scales
end
end CollatzVisits

end TightClock

section WideLaw

/-
# Counting timely paths in a larger range

For Gaussian deadlines it suffices that the binary period times the
ratio is small compared to the height. Every exponent strictly above
1 + (log 2)/speed, in particular 6.3, suffices.
-/
open Filter Finset Real ProbabilityTheory
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

def periodExponent := 1 + up/speed

lemma exponent_bound : periodExponent < 63/10 := by
  have ht : 93*up < 159*down := by
    rw [←exp_lt_exp,up,down,
      show (93:ℝ)=(93:ℕ) by norm_num,show (159:ℝ)=(159:ℕ) by norm_num,
      exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]
    norm_num
  rw [periodExponent,← lt_sub_iff_add_lt',div_lt_iff₀ speed_pos]
  unfold speed
  linarith

lemma deadline_ratio {α : ℝ} (hα : periodExponent < α) (z : ℝ) :
    Tendsto (fun r : ℝ ↦ r*2^(deadline z r)/r^α) atTop (𝓝 0) := by
  have hh := (((deadline_center z).mul_const (up/speed)).const_add 1).const_sub α
  rw [one_mul] at hh
  have hv := tendsto_exp_neg_atTop_nhds_zero.comp ((hh.pos_mul_atTop (sub_pos.mpr hα)
    tendsto_log_atTop))
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have hs := speed_pos
  have hr' := zero_lt_one.trans hr
  have hl := log_pos hr
  simp only [Function.comp_apply,center]
  rw [show -((α-(1+(deadline z r:ℝ)/(log r/speed)*(up/speed)))*log r) =
    (log r + (deadline z r:ℝ)*up) - log r*α by field_simp;ring]
  rw [exp_sub,exp_add,exp_nat_mul,up,exp_log hr',exp_log (by norm_num),
    Real.rpow_def_of_pos hr']

variable {ι : Type} {l : Filter ι} {r : ι → ℝ} {N : ι → ℕ}

theorem timely_limit (hr : Tendsto r l atTop) (z : ℝ)
    (hn : ∀ᶠ i in l, 0 < N i)
    (hc : Tendsto (fun i ↦ relativeCost (r i) (deadline z (r i)) (N i)) l (𝓝 0)) :
    Tendsto (fun i ↦ (r i)^2*frequency (byTime (r i) (deadline z (r i))) (N i))
      l (𝓝 (constant*normalCDF z)) := by
  have hc2 := hc.const_mul 2
  have hh := (((hc2.const_add 1).mul ((adjusted_mass driftSlack_limit z).comp hr))).add hc2
  have hl := ((hc.const_mul 4).const_sub 1).mul ((plain_mass z).comp hr)
  simp only [mul_zero,add_zero,one_mul] at hh
  rw [mul_zero,sub_zero,one_mul] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
  · filter_upwards [hn,hr.eventually (eventually_gt_atTop 1),hr.eventually (deadline_lower z),
      hr.eventually driftSlack_high] with i hi h1 hj ha
    exact (tight_window h1 hj hi ha).1
  filter_upwards [hn,hr.eventually (eventually_gt_atTop 1),hr.eventually (deadline_lower z),
    hr.eventually driftSlack_high] with i hi h1 hj ha
  exact (tight_window h1 hj hi ha).2

theorem timely_power {α : ℝ} (hα : periodExponent < α)
    (hr : Tendsto r l atTop) (hN : ∀ᶠ i in l, (r i)^α ≤ N i) (z : ℝ) :
    Tendsto (fun i ↦ (r i)^2*frequency (byTime (r i) (deadline z (r i))) (N i))
      l (𝓝 (constant*normalCDF z)) := by
  apply timely_limit hr z
  · filter_upwards [hN,hr.eventually (eventually_gt_atTop 0)] with i hi hh
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity : 0 < (r i)^α) hi)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((deadline_ratio hα z).comp hr)
  · filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    unfold relativeCost
    positivity
  filter_upwards [hN,hr.eventually (eventually_gt_atTop 0)] with i hi hh
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hi

lemma normal_full : Tendsto normalCDF atTop (𝓝 1) := by
  have ht := tendsto_cdf_atTop (gaussianReal 0 3)
  apply ht.congr'
  exact Eventually.of_forall (fun z ↦ cdf_eq_real _ z)

theorem simultaneous_lower {α : ℝ} (hα : periodExponent < α)
    (hr : Tendsto r l atTop) (hN : ∀ᶠ i in l, (r i)^α ≤ N i)
    {c : ℝ} (hc : c < constant) : ∀ᶠ i in l, c < empirical (r i) (N i) := by
  have ht := normal_full.const_mul constant
  rw [mul_one] at ht
  obtain ⟨z,hz⟩ := (ht.eventually (lt_mem_nhds hc)).exists
  filter_upwards [(timely_power hα hr hN z).eventually (lt_mem_nhds hz)] with i hi
  apply hi.trans_le
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply compare_frequency
  rintro _ ⟨m,j,_,hm,he⟩
  exact ⟨m,j,hm,he⟩
end Scales
end
end CollatzVisits

end WideLaw

section Diagonal

/-
# The logarithmic diagonal and boundedness

If a single positive ordinary trajectory is unbounded then, at gain
2^h and height h·4^h, at least h distinct marked targets are present
for every h greater than its start. This contradicts even subsequential
convergence to the inverse-square constant.
-/
open CollatzConjecture Filter Finset
open scoped Classical Topology
namespace CollatzVisits
noncomputable section
namespace Scales

lemma next_shell {x B : ℕ} (hx : escapes x) (hb : x ≤ B) :
    ∃ j : ℕ, B < T^[j] x ∧ T^[j] x ≤ 2*B := by
  obtain ⟨i,hi⟩ := hx (3*B+1)
  obtain ⟨j,hj⟩ := ordinary_decomposition x i
  have h : ∃ j : ℕ, B < T^[j] x := by
    refine ⟨j,?_⟩
    rcases hj with h|⟨_,h⟩ <;> omega
  let k := Nat.find h
  have hk : B < T^[k] x := Nat.find_spec h
  refine ⟨k,hk,?_⟩
  have h0 : k ≠ 0 := by
    intro he
    rw [he,Function.iterate_zero_apply] at hk
    omega
  have h1 := Nat.find_min h (show k-1 < k by omega)
  have h2 : T^[k] x = T (T^[k-1] x) := by
    rw [← Function.iterate_succ_apply' T,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  rw [h2,T]
  split <;> omega

lemma escape_shells {x : ℕ} (hx : escapes x) (h k : ℕ) :
    k ≤ hits (past ((2:ℝ)^h)) (2^k*(2^h*x)+1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    let B := 2^k*(2^h*x)
    have hb : 2^h*x ≤ B := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨j,hj,hu⟩ := next_shell hx ((Nat.le_mul_of_pos_left _ (by positivity)).trans hb)
    have hp : past ((2:ℝ)^h) (T^[j] x) := ⟨x,j,by exact_mod_cast hb.trans_lt hj,rfl⟩
    have he := hits_step (past ((2:ℝ)^h)) (T^[j] x)
    rw [if_pos hp] at he
    have hl := ih.trans (hits_mono hj)
    have hm : T^[j] x+1 ≤ 2^(k+1)*(2^h*x)+1 := by
      rw [pow_succ',mul_assoc]
      exact Nat.succ_le_succ hu
    exact le_trans (by rw [he];omega : k+1 ≤ hits (past ((2:ℝ)^h)) (T^[j] x+1))
      (hits_mono hm)

def diagonal (h : ℕ) := empirical ((2:ℝ)^h) (h*4^h)

theorem escape_diagonal {x h : ℕ} (hx : escapes x) (hh : x < h) : 1 ≤ diagonal h := by
  have he : 2^h*(2^h*x)+1 ≤ h*4^h := by
    rw [←mul_assoc,←mul_pow,show (2:ℕ)*2=4 by decide,mul_comm (4^h)]
    exact Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right hh (by positivity))
  have hm : (h:ℝ) ≤ hits (past ((2:ℝ)^h)) (h*4^h) :=
    Nat.cast_le.mpr ((escape_shells hx h h).trans (hits_mono he))
  have hn : 0 < h := by omega
  rw [diagonal,empirical,frequency,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    ← pow_mul,mul_comm h,pow_mul,show (2:ℝ)^2=4 by norm_num]
  field_simp
  exact hm

theorem bounded_of_subunit
    (hu : ∃ᶠ h in atTop, diagonal h < 1) :
    ∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K := by
  intro x
  by_contra! hx
  obtain ⟨h,h1,h2⟩ := (hu.and_eventually (eventually_gt_atTop x)).exists
  exact h1.not_ge (escape_diagonal hx h2)

theorem bounded_of_diagonal {ι : Type} {l : Filter ι} [l.NeBot] {h : ι → ℕ}
    (hh : Tendsto h l atTop) (hd : Tendsto (fun i ↦ diagonal (h i)) l (𝓝 constant)) :
    ∀ x : ℕ, ∃ K : ℕ, ∀ j : ℕ, collatzStep^[j] x ≤ K := by
  intro x
  by_contra! hx
  obtain ⟨i,h1,h2⟩ := ((hh.eventually (eventually_gt_atTop x)).and
    (hd.eventually (gt_mem_nhds (show constant < 1 by linarith [constant_sharp])))).exists
  exact h2.not_ge (escape_diagonal hx h1)

end Scales
end
end CollatzVisits

end Diagonal
