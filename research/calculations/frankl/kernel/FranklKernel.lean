import FranklSeven

/-!
# A dimension bound for union-closed families from a reproducing kernel

Author: OpenAI GPT-6, December 2026.
For a family of m distinct rows with r distinct maximal nonempty columns,
and no point in more than half the rows, the leading coefficient of the
quadratic upper bound on log₂ m is 1−φ/2. A normalized evaluation kernel
removes collisions from a two-sample projection estimate. The normalization
uses the fixed-point idea of ℓ¹ Lewis weights.
-/

/-
# Normalized evaluation on a weighted space of real functions

For positive masses p and log scale t, minimize the weighted square
norm of a function with value one at a specified point. The logarithm
of the resulting minimum norm is a contraction with constant one half.
-/

noncomputable section
namespace FranklKernel
open Finset Real

variable {ι : Type*} [Fintype ι]
variable {p t u f : ι → ℝ} {W : Submodule ℝ (ι → ℝ)} {i : ι}

def energy (p t f : ι → ℝ) : ℝ := ∑ i, p i * exp (t i) * (f i)^2

lemma energy_pos (hp : ∀ i, 0 < p i) (t : ι → ℝ) (hi : f i = 1) : 0 < energy p t f := by
  apply sum_pos'
  · intro x _
    exact mul_nonneg (mul_pos (hp x) (exp_pos _)).le (sq_nonneg _)
  exact ⟨i,mem_univ _,by rw [hi,one_pow,mul_one]; exact mul_pos (hp i) (exp_pos _)⟩

lemma energy_coord (hp : ∀ i, 0 < p i) (t f : ι → ℝ) (i : ι) :
    p i * exp (t i) * (f i)^2 ≤ energy p t f :=
  single_le_sum (fun x _ => mul_nonneg (mul_pos (hp x) (exp_pos _)).le (sq_nonneg _)) (mem_univ i)

lemma energy_cont (p t : ι → ℝ) : Continuous (energy p t) := by
  unfold energy
  fun_prop

lemma energy_compare (hp : ∀ i, 0 < p i) (t u f : ι → ℝ) :
    energy p t f ≤ exp (dist t u) * energy p u f := by
  unfold energy
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h : t i - u i ≤ dist t u := by
    have h' := dist_le_pi_dist t u i
    rw [Real.dist_eq] at h'
    exact (le_abs_self _).trans h'
  have e := Real.exp_le_exp.mpr (show t i ≤ dist t u + u i by linarith)
  rw [Real.exp_add] at e
  linarith [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left e (hp i).le) (sq_nonneg (f i))]

def optimal (W : Submodule ℝ (ι → ℝ)) (p t : ι → ℝ) (i : ι) (f : ι → ℝ) : Prop :=
  f ∈ W ∧ f i = 1 ∧ ∀ g ∈ W, g i = 1 → energy p t f ≤ energy p t g

lemma exists_optimal (hp : ∀ i, 0 < p i) (one : (1 : ι → ℝ) ∈ W) (t : ι → ℝ) (i : ι) :
    ∃ f, optimal W p t i f := by
  let M := energy p t 1
  let b := fun x => Real.sqrt (M / (p x * exp (t x)))
  let K := Set.Icc (-b) b
  have box (f : ι → ℝ) (h : energy p t f ≤ M) : f ∈ K := by
    have hb (x : ι) : |f x| ≤ b x := by
      have h1 : f x ^ 2 ≤ M / (p x * exp (t x)) := by
        rw [le_div_iff₀ (mul_pos (hp x) (exp_pos _)),mul_comm]
        exact (energy_coord hp t f x).trans h
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h1
    exact ⟨fun x => (abs_le.mp (hb x)).1,fun x => (abs_le.mp (hb x)).2⟩
  let L : Set (ι → ℝ) := K ∩ (↑W ∩ {g | g i = 1})
  have hc : IsCompact L := isCompact_Icc.inter_right
    (W.closed_of_finiteDimensional.inter (isClosed_eq (continuous_apply i) continuous_const))
  have hm : (1 : ι → ℝ) ∈ L := ⟨box _ le_rfl,one,rfl⟩
  obtain ⟨f,hf,min⟩ := hc.exists_isMinOn ⟨1,hm⟩ (energy_cont p t).continuousOn
  refine ⟨f,hf.2.1,hf.2.2,?_⟩
  intro g hg gi
  by_cases ge : energy p t g ≤ M
  · exact min ⟨box g ge,hg,gi⟩
  exact (min hm).trans (le_of_not_ge ge)

lemma energy_log (hp : ∀ i, 0 < p i) {g : ι → ℝ}
    (a : optimal W p t i f) (b : optimal W p u i g) :
    log (energy p t f) - log (energy p u g) ≤ dist t u := by
  have h := (a.2.2 g b.1 b.2.1).trans (energy_compare hp t u g)
  have ep := energy_pos hp t a.2.1
  have eq := energy_pos hp u b.2.1
  have h' := log_le_log ep h
  rw [log_mul (exp_pos _).ne' eq.ne',log_exp] at h'
  linarith

theorem normalize (hp : ∀ i, 0 < p i) (one : (1 : ι → ℝ) ∈ W) :
    ∃ (t : ι → ℝ) (f : ι → ι → ℝ), ∀ i,
      optimal W p t i (f i) ∧ energy p t (f i) = exp (t i) ^ 2 := by
  choose g hg using exists_optimal hp one
  let step := fun (t : ι → ℝ) (i : ι) => log (energy p t (g t i)) / 2
  have h : ContractingWith (1/2) step := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro t u
    norm_num
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    rw [Real.dist_eq,abs_le]
    have h₁ := energy_log hp (hg t i) (hg u i)
    have h₂ := energy_log hp (hg u i) (hg t i)
    rw [dist_comm] at h₂
    unfold step
    constructor <;> linarith
  let t := ContractingWith.fixedPoint step h
  have eq : step t = t := h.fixedPoint_isFixedPt
  refine ⟨t,g t,fun i => ⟨hg _ _,?_⟩⟩
  have e : log (energy p t (g t i)) / 2 = t i := congrFun eq i
  have e' : log (energy p t (g t i)) = t i + t i := by linarith
  rw [pow_two,← Real.exp_add,← e',exp_log (energy_pos hp _ (hg t i).2.1)]

end FranklKernel
#print axioms FranklKernel.normalize

end


/-
# Reproducing kernel

Normalize the minimizers to have unit norm. The resulting functions
reproduce scalar multiples of evaluation, giving a symmetric kernel
with diagonal one.
-/

noncomputable section
namespace FranklKernel
open Finset Real

variable {ι : Type*} [Fintype ι]
variable {p t u f : ι → ℝ} {W : Submodule ℝ (ι → ℝ)} {i : ι}

lemma zero_slope {a b : ℝ} (ha : 0 ≤ a) (h : ∀ x : ℝ, 0 ≤ 2*x*b+x^2*a) : b = 0 := by
  specialize h (-b / (a+1))
  have p : 0 < a+1 := by linarith
  field_simp at h
  nlinarith [mul_nonneg ha (sq_nonneg b)]

lemma vanishes (hp : ∀ i, 0 < p i) (opt : optimal W p t i f) (g : ι → ℝ)
    (hg : g ∈ W) (gi : g i = 0) :
    (∑ j, p j * exp (t j) * f j * g j) = 0 := by
  have ha : 0 ≤ energy p t g := sum_nonneg (fun j _ =>
    mul_nonneg (mul_pos (hp j) (exp_pos _)).le (sq_nonneg _))
  apply zero_slope ha
  intro x
  have hm := opt.2.2 (f + x • g) (W.add_mem opt.1 (W.smul_mem x hg))
    (by simp [gi,opt.2.1])
  have eq : energy p t (f + x • g) =
      energy p t f + (2*x*(∑ j, p j * exp (t j) * f j * g j) + x^2*energy p t g) := by
    simp only [energy,mul_sum,← sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [eq] at hm
  exact (le_add_iff_nonneg_right _).mp hm

lemma optimum_eval (hp : ∀ i, 0 < p i) (opt : optimal W p t i f)
    (g : ι → ℝ) (hg : g ∈ W) :
    (∑ j, p j * exp (t j) * f j * g j) = g i * energy p t f := by
  have h := vanishes hp opt (g - (g i) • f) (W.sub_mem hg (W.smul_mem _ opt.1))
    (by simp [opt.2.1])
  rw [← sub_eq_zero,energy,mul_sum,← sum_sub_distrib,← h]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl (fun _ _ => by ring)

structure Frame (W : Submodule ℝ (ι → ℝ)) (p d : ι → ℝ) (a : ι → ι → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  mem : ∀ i, a i ∈ W
  diag : ∀ i, d i * a i i = 1
  eval : ∀ i, ∀ g ∈ W, (∑ j, p j * d j * a i j * g j) = d i * g i

theorem frame_exists (hp : ∀ i, 0 < p i) (one : (1 : ι → ℝ) ∈ W) :
    ∃ (d : ι → ℝ) (a : ι → ι → ℝ), Frame W p d a := by
  obtain ⟨t,f,h⟩ := normalize hp one
  refine ⟨fun i => exp (t i), fun i => (exp (t i))⁻¹ • f i,
    fun _ => exp_pos _,fun i => W.smul_mem _ (h i).1.1,?_,?_⟩
  · intro i
    simp [(h i).1.2.1,(exp_pos (t i)).ne']
  intro i g hg
  have e := optimum_eval hp (h i).1 g hg
  rw [(h i).2] at e
  calc
    _ = (exp (t i))⁻¹ * (∑ j, p j * exp (t j) * f i j * g j) := by
      rw [mul_sum]
      exact sum_congr rfl (fun j _ => by simp only [Pi.smul_apply,smul_eq_mul]; ring)
    _ = _ := by rw [e]; field_simp

variable {d : ι → ℝ} {a : ι → ι → ℝ}

def kernel (d : ι → ℝ) (a : ι → ι → ℝ) (i j : ι) := d j * a i j

lemma Frame.pair (h : Frame W p d a) (i j : ι) :
    (∑ k, p k * d k * a i k * a j k) = kernel d a j i :=
  h.eval i (a j) (h.mem j)

lemma Frame.symm (h : Frame W p d a) (i j : ι) :
    kernel d a i j = kernel d a j i := by
  rw [← h.pair,← h.pair]
  exact sum_congr rfl (fun _ _ => by ring)

lemma Frame.le_one (h : Frame W p d a) (hp : ∀ i, 0 < p i) (i j : ι) :
    kernel d a i j ≤ 1 := by
  have hle : 2 * (∑ k, p k * d k * a j k * a i k) ≤
      (∑ k, p k * d k * a i k * a i k) + (∑ k, p k * d k * a j k * a j k) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    linarith [mul_nonneg (mul_pos (hp k) (h.pos k)).le (sq_nonneg (a i k - a j k))]
  rw [h.pair,h.pair,h.pair] at hle
  have hi : kernel d a i i = 1 := h.diag i
  have hj : kernel d a j j = 1 := h.diag j
  linarith

lemma Frame.reconstruct (h : Frame W p d a) (g : W) :
    (∑ j, (p j * (g.val j)) • (⟨a j,h.mem j⟩ : W)) = g := by
  apply Subtype.ext
  funext i
  have e := h.eval i g g.2
  apply mul_left_cancel₀ (h.pos i).ne'
  rw [← e]
  change d i * (W.subtype (∑ j, (p j * g.val j) • (⟨a j,h.mem j⟩ : W))) i = _
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Submodule.subtype_apply]
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have hji : d i * a j i = d j * a i j := h.symm j i
  linarith [congrArg (fun u => p j * g.val j * u) hji]

lemma Frame.trace (h : Frame W p d a) :
    (∑ j, p j * a j j) = (Module.finrank ℝ W : ℝ) := by
  let b := Module.finBasis ℝ W
  let u := fun j => (⟨a j,h.mem j⟩ : W)
  let M := fun j i => p j * (b.repr (u j)) i * (b i).val j
  have row (j : ι) : (∑ i, M j i) = p j * a j j := by
    have s := congrArg (fun x : W => W.subtype x j) (b.sum_repr (u j))
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Submodule.subtype_apply] at s
    unfold M
    simp only [mul_assoc,← mul_sum]
    exact congrArg (p j * ·) s
  have column (i : Fin (Module.finrank ℝ W)) : (∑ j, M j i) = 1 := by
    have s := congrArg (fun x : W => (b.repr x) i) (h.reconstruct (b i))
    simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,smul_eq_mul,
      b.repr_self,Finsupp.single_eq_same] at s
    exact (sum_congr rfl (fun j _ => show M j i =
      p j * (b i).val j * (b.repr (u j)) i from by unfold M; ring)).trans s
  simp_rw [← row]
  rw [sum_comm]
  simp only [column,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

end FranklKernel
#print axioms FranklKernel.frame_exists
#print axioms FranklKernel.Frame.trace

end


/-
# A bounded kernel for finite families of features

The trace identity and symmetry provide the mean and second moment
bounds. Reproducing constants and the input features will preserve
the projection estimates after reweighting.
-/

noncomputable section
namespace FranklKernel
open Finset Real FranklSeven

variable {ι κ : Type*} [Fintype κ] {S : Finset ι} {p d : ι → ℝ}
  {K : ι → ι → ℝ} {b : ι → κ → ℝ}

structure Law (S : Finset ι) (p : ι → ℝ) (b : ι → κ → ℝ) (d : ι → ℝ)
    (K : ι → ι → ℝ) : Prop where
  pos : ∀ i ∈ S, 0 < d i
  symm : ∀ i ∈ S, ∀ j ∈ S, K i j = K j i
  le : ∀ i ∈ S, ∀ j ∈ S, K i j ≤ 1
  mean : ∀ i ∈ S, avg S p (K i) = d i
  eval : ∀ i ∈ S, ∀ k, avg S p (fun j => K i j * b j k) = d i * b i k
  lower : 1 ≤ ((Fintype.card κ : ℝ) + 1) * avg S p d
  upper : pairs S p (fun i j => (K i j)^2) ≤ avg S p d

section
variable [Fintype ι] {a : ι → ι → ℝ} {W : Submodule ℝ (ι → ℝ)}

lemma Frame.mass (h : Frame W p d a) (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1)
    {D : ℝ} (hd : 0 < D) (hi : (Module.finrank ℝ W : ℝ) ≤ D) :
    1 ≤ D * (∑ i, p i * d i) := by
  have step (i : ι) : 2 * D * p i ≤ D^2 * (p i * d i) + p i * a i i := by
    have e : 2 * D ≤ D^2 * d i + a i i := by
      apply le_of_mul_le_mul_left _ (h.pos i)
      linarith [h.diag i,sq_nonneg (D * d i - 1)]
    linarith [mul_le_mul_of_nonneg_left e (hp i).le]
  have r := sum_le_sum (fun i (_ : i ∈ univ) => step i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,sp,h.trace] at r
  apply le_of_mul_le_mul_left _ hd
  linarith

lemma Frame.second_moment (h : Frame W p d a) (hp : ∀ i, 0 < p i) :
    pairs univ p (fun i j => (kernel d a i j)^2) ≤ avg univ p d := by
  let B := fun i j => d i * (d j * a i j * a i j)
  have avgB : pairs univ p B = avg univ p d := by
    apply avg_congr
    intro i _
    unfold B avg
    calc
      _ = d i * (∑ j, p j * d j * a i j * a i j) := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ = d i := by rw [h.pair]; unfold kernel; rw [h.diag,mul_one]
  have bound (i j : ι) : 2 * (kernel d a i j)^2 ≤ B i j + B j i := by
    rw [pow_two,show kernel d a i j * kernel d a i j =
      kernel d a i j * kernel d a j i from congrArg (kernel d a i j * ·) (h.symm i j)]
    unfold B kernel
    linarith [mul_nonneg (mul_pos (h.pos i) (h.pos j)).le (sq_nonneg (a i j - a j i))]
  have m := pairs_le (S := univ) (fun i _ => (hp i).le) (fun i _ j _ => bound i j)
  rw [pairs_mul,pairs_add,pairs_flip _ _ B,avgB] at m
  linarith

lemma law_full (hp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (b : ι → κ → ℝ) :
    ∃ d K, Law univ p b d K := by
  let v : Option κ → (ι → ℝ) := fun k => k.elim 1 (fun t i => b i t)
  let W := Submodule.span ℝ (Set.range v)
  have one : (1 : ι → ℝ) ∈ W := Submodule.subset_span ⟨none,rfl⟩
  have feat (k : κ) : (fun i => b i k) ∈ W := Submodule.subset_span ⟨some k,rfl⟩
  have width : (Module.finrank ℝ W : ℝ) ≤ (Fintype.card κ : ℝ) + 1 := by
    have le : Module.finrank ℝ W ≤ Fintype.card (Option κ) := finrank_range_le_card v
    rw [Fintype.card_option] at le
    exact_mod_cast le
  obtain ⟨d,a,h⟩ := frame_exists hp one
  refine ⟨d,kernel d a,fun i _ => h.pos i,fun i _ j _ => h.symm i j,
    fun i _ j _ => h.le_one hp i j,?_,?_,h.mass hp sp (by positivity) width,h.second_moment hp⟩
  · intro i _
    simpa only [avg,kernel,Pi.one_apply,mul_one,mul_assoc] using h.eval i 1 one
  intro i _ k
  simpa only [avg,kernel,mul_assoc] using h.eval i _ (feat k)

end

theorem law_exists (hp : ∀ i ∈ S, 0 < p i) (sp : ∑ i ∈ S, p i = 1) (b : ι → κ → ℝ) :
    ∃ d K, Law S p b d K := by
  classical
  have sumS (f : ι → ℝ) : (∑ i ∈ S, f i) = ∑ i : S, f i := by
    rw [univ_eq_attach]
    exact (sum_attach S f).symm
  let q := fun i : S => p i
  have sq : ∑ i, q i = 1 := (sumS p).symm.trans sp
  obtain ⟨d,K,h⟩ := law_full (fun i : S => hp _ i.2) sq (fun i => b i)
  let d' := fun i => if hi : i ∈ S then d ⟨i,hi⟩ else 0
  let K' := fun i j => if hi : i ∈ S then if hj : j ∈ S then K ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0
  have de (i : S) : d' i = d i := by simp [d',i.2]
  have ke (i j : S) : K' i j = K i j := by simp [K',i.2,j.2]
  have ad : avg S p d' = avg univ q d := by
    simp only [avg,sumS,de,q]
  refine ⟨d',K',?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (h.pos ⟨i,hi⟩ (mem_univ _)).trans_eq (de ⟨i,hi⟩).symm
  · intro i hi j hj
    exact (ke ⟨i,hi⟩ ⟨j,hj⟩).trans
      ((h.symm _ (mem_univ _) _ (mem_univ _)).trans (ke ⟨j,hj⟩ ⟨i,hi⟩).symm)
  · intro i hi j hj
    exact (ke ⟨i,hi⟩ ⟨j,hj⟩).trans_le (h.le _ (mem_univ _) _ (mem_univ _))
  · intro i hi
    change avg S p (K' (⟨i,hi⟩ : S)) = d' (⟨i,hi⟩ : S)
    have e (j : S) : K' i j = K ⟨i,hi⟩ j := ke ⟨i,hi⟩ j
    have ed : d' i = d ⟨i,hi⟩ := de ⟨i,hi⟩
    simp only [avg,sumS,ed,e]
    exact h.mean ⟨i,hi⟩ (mem_univ _)
  · intro i hi k
    change avg S p (fun j => K' (⟨i,hi⟩ : S) j * b j k) = d' (⟨i,hi⟩ : S) * b i k
    have e (j : S) : K' i j = K ⟨i,hi⟩ j := ke ⟨i,hi⟩ j
    have ed : d' i = d ⟨i,hi⟩ := de ⟨i,hi⟩
    simp only [avg,sumS,ed,e]
    exact h.eval ⟨i,hi⟩ (mem_univ _) k
  · rw [ad]
    exact h.lower
  rw [ad]
  simp only [pairs,avg,sumS,ke]
  exact h.upper

end FranklKernel
#print axioms FranklKernel.law_exists

end


/-
# Removing diagonal mass without changing the feature means

Conditioning on a fixed first trace i, give each trace j its input
weight multiplied by 1−K(i,j), and add d(i) on the diagonal. This
keeps all feature means exactly unchanged. Projection onto points
not in the support of the second fiber costs zero on the diagonal.
-/

noncomputable section
namespace FranklKernel
open Finset Real FranklSeven FranklDimension UnionClosed

variable {ι κ : Type*} [Fintype κ] {S : Finset ι} {p d : ι → ℝ}
  {K : ι → ι → ℝ} {b : ι → κ → ℝ} {i : ι}

section
variable [DecidableEq ι]

def chooseRow (p d : ι → ℝ) (K : ι → ι → ℝ) (i j : ι) :=
  p j * (1 - K i j) + (if i = j then d i else 0)

lemma choose_mean (hi : i ∈ S) (p d : ι → ℝ) (K : ι → ι → ℝ) (g : ι → ℝ) :
    avg S (chooseRow p d K i) g =
      avg S p g - avg S p (fun j => K i j * g j) + d i * g i := by
  simp only [avg,chooseRow,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,
    if_pos hi,← sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

lemma Law.switch_pos (h : Law S p b d K) (hp : ∀ i ∈ S, 0 ≤ p i) (hi : i ∈ S) :
    ∀ j ∈ S, 0 ≤ chooseRow p d K i j := by
  intro j hj
  exact add_nonneg (mul_nonneg (hp _ hj) (sub_nonneg.mpr (h.le _ hi _ hj)))
    (ite_nonneg (h.pos _ hi).le le_rfl)

lemma Law.switch_sum (h : Law S p b d K) (hs : ∑ i ∈ S, p i = 1) (hi : i ∈ S) :
    ∑ j ∈ S, chooseRow p d K i j = 1 := by
  have a := choose_mean hi p d K (fun _ => 1)
  simp only [mul_one] at a
  rw [h.mean _ hi,avg_const hs] at a
  simpa [avg] using a

lemma Law.switch_eval (h : Law S p b d K) (hi : i ∈ S) (k : κ) :
    avg S (chooseRow p d K i) (fun j => b j k) = avg S p (fun j => b j k) := by
  rw [choose_mean hi,h.eval _ hi,sub_add_cancel]

lemma switch_zero (hi : i ∈ S) (p d : ι → ℝ) (K : ι → ι → ℝ) (g : ι → ℝ) (hg : g i = 0) :
    avg S (chooseRow p d K i) g = avg S p (fun j => (1-K i j)*g j) := by
  rw [choose_mean hi,hg,mul_zero,add_zero]
  simp only [sub_mul,one_mul,avg_sub]

end

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J s t : Finset α}
  {D : Finset α → ℝ} {L : Finset α → Finset α → ℝ}

lemma row_projection (h : Law (traceSet F J) (prob F J) (bit J) D L)
    (hne : F.Nonempty) (dom : Dominates F J) (half : Half F J) (hs : s ∈ traceSet F J) :
    logSize F J s ≤ 2 * avg (traceSet F J) (prob F J) (fun t => (1-L s t) * cost F J s t) := by
  let V := traceSet F J
  let p := prob F J
  let q := chooseRow p D L s
  have hq : ∀ t ∈ V, 0 ≤ q t := h.switch_pos (fun _ _ => prob_nn _ _ _) hs
  have hsum : ∑ t ∈ V, q t = 1 := h.switch_sum (prob_sum hne J) hs
  have hbit (j : J) : (∑ t ∈ V, q t * bit J t j) ≤ 1/2 :=
    (h.switch_eval hs j).trans_le (prob_feature hne half j)
  have H : logSize F J s ≤ 2 * avg V q (cost F J s) :=
    half_projection (fiber F J s) (fiber_nonempty hs) V q
      (fun t => (fiber F J t).biUnion id) hq hsum
      (mask_bound V (fiber F J) (bit J) (trace_cover dom) Subset.rfl hq hbit)
  exact H.trans_eq (congrArg (2 * ·) (switch_zero hs p D L (cost F J s)
    (retained_self (fiber_nonempty hs))))

theorem union_projection (h : Law (traceSet F J) (prob F J) (bit J) D L)
    (hne : F.Nonempty) (uc : IsUnionClosed F) (dom : Dominates F J) (half : Half F J) :
    avg (traceSet F J) (prob F J) (logSize F J) ≤
      pairs (traceSet F J) (prob F J) (fun s t => (1-L s t) * logSize F J (s ∪ t)) := by
  let V := traceSet F J
  let p := prob F J
  let E := fun s t => (1-L s t) * cost F J s t
  have hp : ∀ x ∈ V, 0 ≤ p x := fun _ _ => prob_nn _ _ _
  have row (s) (hs : s ∈ V) : logSize F J s ≤ 2 * avg V p (E s) :=
    row_projection h hne dom half hs
  have pq (s) (hs : s ∈ V) (t) (ht : t ∈ V) :
      E s t + E t s ≤ (1-L s t) * logSize F J (s ∪ t) := by
    unfold E
    rw [h.symm t ht s hs,← mul_add]
    exact mul_le_mul_of_nonneg_left (cost_pair uc hs ht) (sub_nonneg.mpr (h.le s hs t ht))
  have le := pairs_le hp pq
  rw [pairs_add,pairs_flip _ _ E,← two_mul] at le
  have bound := avg_le hp row
  rw [avg_mul] at bound
  exact bound.trans le

end FranklKernel
#print axioms FranklKernel.union_projection

end


/-
# Comparing pair averages

The change in the expected value of a bounded cost is controlled by
the second moment of the kernel and the dimension of the feature space.
-/

noncomputable section
namespace FranklKernel
open Finset Real goldenRatio FranklSeven

variable {ι κ : Type*} [Fintype κ] {S : Finset ι} {p d : ι → ℝ}
  {K : ι → ι → ℝ} {b : ι → κ → ℝ}

lemma local_error {x a L z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (hi : z ≤ L) :
    (4*a) * (x*z) ≤ (2*a*L) * x + (L*(a^2)) * x^2 + L := by
  have hl := hz.trans hi
  by_cases hx : 0 ≤ x
  · linarith [mul_nonneg hl (sq_nonneg (a*x-1)),mul_nonneg (mul_nonneg ha hx) (sub_nonneg.mpr hi)]
  have hn : 0 ≤ -x := neg_nonneg.mpr (le_of_not_ge hx)
  linarith [mul_nonneg hl (sq_nonneg (a*x+1)),mul_nonneg (mul_nonneg ha hn) hz]

lemma Law.error (h : Law S p b d K) (hp : ∀ i ∈ S, 0 ≤ p i) (hs : (∑ i ∈ S, p i) = 1)
    (g : ι → ι → ℝ) (L : ℝ) (hl : 0 ≤ L) (hg : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ g i j ∧ g i j ≤ L) :
    pairs S p (fun i j => K i j * g i j) ≤
      avg S p d * ((1 + √((Fintype.card κ : ℝ)+1))/2 * L) := by
  let a := √((Fintype.card κ : ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have sq : a ^ 2 = (Fintype.card κ : ℝ) + 1 := sq_sqrt (by positivity)
  have lo : 1 ≤ a ^ 2 * avg S p d := by rw [sq]; exact h.lower
  have mean : pairs S p K = avg S p d := avg_congr h.mean
  have e := pairs_le hp (fun i hi j hj =>
    local_error (x := K i j) ha.le (hg i hi j hj).1 (hg i hi j hj).2)
  rw [pairs_mul,pairs_add,pairs_add,pairs_mul,pairs_mul,pairs_const hs,mean] at e
  have v := mul_le_mul_of_nonneg_left h.upper (mul_nonneg hl (sq_nonneg a))
  change _ ≤ avg S p d * ((1+a)/2 * L)
  apply le_of_mul_le_mul_left _ ha
  linarith [mul_le_mul_of_nonneg_left lo hl]

lemma Law.expand (h : Law S p b d K) (hs : (∑ i ∈ S, p i) = 1)
    (g : ι → ι → ℝ) (M : ℝ) :
    pairs S p (fun i j => (1-K i j) * (M-g i j)) =
      M - M * avg S p d - pairs S p g + pairs S p (fun i j => K i j * g i j) := by
  have mean : pairs S p K = avg S p d := avg_congr h.mean
  have e : (fun i j => (1-K i j) * (M-g i j)) =
      fun i j => M-M*K i j-g i j+K i j*g i j := funext fun i => funext fun j => by ring
  rw [e,pairs_add,pairs_sub,pairs_sub,pairs_mul,pairs_const hs,mean]

lemma compare {m H L D a r : ℝ} (hr : 1 ≤ D*r) (hd : 0 < D) (hp : 0 ≤ L)
    (hH : H ≤ L) (h : m-H ≤ m-m*r - (φ/2*H-log 2) + r*a) :
    m ≤ D*((1-φ/2)*L+log 2) + a := by
  have hl : 0 ≤ (1-φ/2)*L+log 2 := by
    exact add_nonneg (mul_nonneg (by linarith [goldenRatio_lt_two]) hp) (log_nonneg (by norm_num))
  have rp : 0 < r := by
    by_contra! hr'
    linarith [mul_nonpos_of_nonneg_of_nonpos hd.le hr']
  apply le_of_mul_le_mul_left _ rp
  linarith [mul_le_mul_of_nonneg_right hr hl,mul_le_mul_of_nonneg_left hH (show 0 ≤ 1-φ/2 by linarith [goldenRatio_lt_two])]

end FranklKernel
#print axioms FranklKernel.Law.error

end


/-
# A bounded output cost

Truncate the negative log probability of a union at log k, where
k is the number of observed traces. The resulting prices have total
mass at most two, so the entropy loss is at most log two.
-/

noncomputable section
namespace FranklKernel
open Finset Real goldenRatio FranklSeven FranklDimension FranklPrice.Labelled UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J s t : Finset α}

lemma entropy_le (hne : F.Nonempty) (J : Finset α) : entropy F J ≤ log #(traceSet F J) := by
  let S := traceSet F J
  let p := prob F J
  have kc : (0 : ℝ) < #S := by exact_mod_cast card_pos.mpr (trace_nonempty hne J)
  have ps : ∑ t ∈ S, p t = 1 := prob_sum hne J
  have h : avg S p (fun t => -log (p t) - log #S) ≤ ∑ t ∈ S, (1 / (#S : ℝ) - p t) := by
    apply sum_le_sum
    intro t ht
    have hp : 0 < p t := prob_pos hne ht
    have le := log_le_sub_one_of_pos (div_pos (div_pos (show (0:ℝ) < 1 by norm_num) kc) hp)
    rw [log_div (by positivity) hp.ne',log_div one_ne_zero kc.ne',log_one] at le
    have hh := mul_le_mul_of_nonneg_left le hp.le
    simp only [mul_sub,mul_div_cancel₀ _ hp.ne'] at hh
    linarith
  rw [avg_sub,avg_const ps,sum_sub_distrib,ps,sum_const,nsmul_eq_mul,
    mul_div_cancel₀ _ kc.ne'] at h
  exact sub_nonpos.mp (h.trans_eq (sub_self _))

def clip (F : Finset (Finset α)) (J u : Finset α) :=
  max (prob F J u) (1 / (#(traceSet F J) : ℝ))

def bill (F : Finset (Finset α)) (J u : Finset α) := -log (clip F J u)

lemma clip_pos (hne : F.Nonempty) (J u : Finset α) : 0 < clip F J u := by
  have h : (0 : ℝ) < #(traceSet F J) := by exact_mod_cast card_pos.mpr (trace_nonempty hne J)
  exact lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / #(traceSet F J)) (le_max_right _ _)

lemma clip_mass (hne : F.Nonempty) (J : Finset α) : weight (clip F J) (traceSet F J) ≤ 2 := by
  have h : (0 : ℝ) < #(traceSet F J) := by exact_mod_cast card_pos.mpr (trace_nonempty hne J)
  calc
    _ ≤ ∑ t ∈ traceSet F J, (prob F J t + 1 / (#(traceSet F J) : ℝ)) := by
      apply sum_le_sum
      intro t _
      exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (prob_nn _ _ _))
    _ = 2 := by
      rw [sum_add_distrib,prob_sum hne,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ h.ne']
      norm_num

lemma bill_bounds (hne : F.Nonempty) (ht : t ∈ traceSet F J) :
    0 ≤ bill F J t ∧ bill F J t ≤ log #(traceSet F J) ∧
      logSize F J t ≤ log #F - bill F J t := by
  have h : (1 : ℝ) ≤ #(traceSet F J) := by exact_mod_cast card_pos.mpr (trace_nonempty hne J)
  have hk : (0 : ℝ) < #(traceSet F J) := by linarith
  have hp : prob F J t ≤ 1 := by
    rw [← prob_sum hne J]
    exact single_le_sum (fun x _ => prob_nn F J x) ht
  have hc : clip F J t ≤ 1 := max_le hp (one_div_le_one_div_of_le zero_lt_one h |>.trans_eq
    (by norm_num))
  have hm := log_le_log (prob_pos hne ht) (show prob F J t ≤ clip F J t from le_max_left _ _)
  rw [log_prob hne ht] at hm
  have hu := log_le_log (by positivity : (0:ℝ) < 1 / #(traceSet F J))
    (show 1 / (#(traceSet F J) : ℝ) ≤ clip F J t from le_max_right _ _)
  rw [one_div,log_inv] at hu
  unfold bill
  exact ⟨neg_nonneg.mpr (log_nonpos (clip_pos hne _ _).le hc),by linarith,by linarith⟩

theorem bill_mean (hne : F.Nonempty) (uc : IsUnionClosed F) (half : Half F J) :
    φ / 2 * entropy F J - log 2 ≤
      pairs (traceSet F J) (prob F J) (fun s t => bill F J (s ∪ t)) := by
  have h := priced_trace hne uc half (clip F J) (clip_pos hne J)
  have wpos : 0 < weight (clip F J) (traceSet F J) :=
    sum_pos (fun _ _ => clip_pos hne _ _) (trace_nonempty hne J)
  have w := h.trans (log_le_log wpos (clip_mass hne J))
  have he : (fun s t => bill F J (s ∪ t)) = (fun s t => (-1) * log (clip F J (s ∪ t))) := by
    funext s t
    simp [bill]
  rw [he,pairs_mul]
  linarith

end FranklKernel
#print axioms FranklKernel.entropy_le
#print axioms FranklKernel.bill_mean

end


/-
# The maximal-column bound

If J dominates a nonempty union-closed family and each point of J
occurs in at most half the rows, then the logarithm of the number
of rows is at most budget |J| (log k), for k observed traces on J.
-/

noncomputable section
namespace FranklKernel
open Finset Real goldenRatio FranklSeven FranklDimension UnionClosed

variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {J : Finset α}

def budget (r : ℕ) (L : ℝ) : ℝ :=
  ((r : ℝ)+1) * ((1-φ/2)*L + log 2) + (1+√((r : ℝ)+1))/2 * L

def exponent (r : ℕ) : ℝ :=
  ((r : ℝ)+1) * ((1-φ/2)*r+1) + (1+√((r : ℝ)+1))/2 * r

lemma budget_mono (r : ℕ) {L L' : ℝ} (h : L ≤ L') : budget r L ≤ budget r L' := by
  have hh : 0 ≤ 1-φ/2 := by linarith [goldenRatio_lt_two]
  unfold budget
  gcongr

lemma budget_eval (r : ℕ) : budget r (log (2^r)) = exponent r * log 2 := by
  rw [log_pow]
  unfold budget exponent
  ring

theorem trace_bound (hne : F.Nonempty) (uc : IsUnionClosed F) (dom : Dominates F J)
    (half : Half F J) :
    log #F ≤ budget #J (log #(traceSet F J)) := by
  let S := traceSet F J
  let p := prob F J
  let L := log #S
  have hl : 0 ≤ L := Real.log_natCast_nonneg _
  have hs : ∑ i ∈ S, p i = 1 := prob_sum hne J
  have hp : ∀ i ∈ S, 0 ≤ p i := fun _ _ => prob_nn _ _ _
  obtain ⟨d,K,h⟩ := law_exists (fun i hi => prob_pos hne hi) hs (bit J)
  have g (s) (hs : s ∈ S) (t) (ht : t ∈ S) :
      0 ≤ bill F J (s ∪ t) ∧ bill F J (s ∪ t) ≤ L := by
    have a := bill_bounds hne (trace_union uc hs ht)
    exact ⟨a.1,a.2.1⟩
  have hcost := h.error hp hs (fun s t => bill F J (s ∪ t)) L hl g
  have hlow := h.lower
  rw [Fintype.card_coe] at hlow hcost
  have a := union_projection h hne uc dom half
  have le (s) (hs : s ∈ S) (t) (ht : t ∈ S) :
      (1-K s t) * logSize F J (s ∪ t) ≤ (1-K s t) * (log #F - bill F J (s ∪ t)) :=
    mul_le_mul_of_nonneg_left (bill_bounds hne (trace_union uc hs ht)).2.2
      (sub_nonneg.mpr (h.le _ hs _ ht))
  have large := a.trans (pairs_le hp le)
  rw [h.expand hs (fun s t => bill F J (s ∪ t))] at large
  apply compare hlow (by positivity) hl (entropy_le hne J)
  rw [show log #F - entropy F J = avg S p (logSize F J) by
    rw [entropy_eq hne]; exact sub_sub_cancel _ _]
  exact large.trans (add_le_add (sub_le_sub_left (bill_mean hne uc half) _) hcost)

theorem dominating_bound (hne : F.Nonempty) (uc : IsUnionClosed F) (dom : Dominates F J)
    (half : Half F J) : log #F ≤ exponent #J * log 2 := by
  have hp : (0 : ℝ) < #(traceSet F J) := by exact_mod_cast card_pos.mpr (trace_nonempty hne J)
  have h := log_le_log hp (show (#(traceSet F J) : ℝ) ≤ (2:ℝ) ^ #J by exact_mod_cast trace_le F J)
  exact (trace_bound hne uc dom half).trans ((budget_mono _ h).trans_eq (budget_eval _))

theorem maximal_bound (hne : F.Nonempty) (uc : IsUnionClosed F)
    (cap : ∀ j, 2 * #(incidence F j) ≤ #F) :
    log #F ≤ exponent #(maximalColumns F) * log 2 := by
  obtain ⟨J,hj,dom,_⟩ := FranklDimension.representatives F
  rw [← hj]
  exact dominating_bound hne uc dom (fun j _ => cap j)

theorem maximal_half (hne : F.Nonempty) (uc : IsUnionClosed F)
    (large : exponent #(maximalColumns F) * log 2 < log #F) :
    ∃ i, incidence F i ∈ maximalColumns F ∧
      (1 / 2 : ℚ) * #F ≤ #{X ∈ F | i ∈ X} := by
  obtain ⟨J,hj,dom,max⟩ := FranklDimension.representatives F
  by_contra! h
  have cap : Half F J := by
    intro j hJ
    have hq : 2 * (#(F.filter (j ∈ ·)) : ℚ) ≤ #F := by linarith [h j (max j hJ)]
    exact_mod_cast hq
  rw [← hj] at large
  exact large.not_ge (dominating_bound hne uc dom cap)

end FranklKernel
#print axioms FranklKernel.trace_bound
#print axioms FranklKernel.dominating_bound
#print axioms FranklKernel.maximal_bound
#print axioms FranklKernel.maximal_half
