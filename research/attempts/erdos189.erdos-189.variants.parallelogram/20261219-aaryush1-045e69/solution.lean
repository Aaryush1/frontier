import FormalConjectures.ErdosProblems.«189»

/-!
# Parallelograms of all areas in one color

The pinned statement negates the all-areas conclusion. We prove that
conclusion by finding pairs of same-color diameters with a common center.
For a fixed color, shears of its indicator give a Gram kernel. Distinct
slopes have equal averaged pair correlations, which force a collision
at any desired positive area as soon as the pair indicator has positive
average. An elementary pigeonhole argument supplies such a color.

This formalization was written from scratch. The positive result is due
to avivorly using Codex (gpt-6.2-astra), reported in open-math-agents
PR 37124 and Palomar entry PALOMAR-2026-11-29-000140. We used the
mathematical outline in open-math-agents issue 123353 and the public PR
descriptions, including PR 123215, to guide this development.
-/

open Erdos189 Affine EuclideanGeometry Finset
namespace OpenProblemsAttempt
noncomputable section

def U189 {I : Type} (f : I → ℝ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

/-- An average on bounded functions. Its linear extension to all functions is
used for algebraic convenience. Order properties are required only on bounded
functions. -/
structure Avg189 (I : Type) where
  m : (I → ℝ) →ₗ[ℝ] ℝ
  one : m (fun _ ↦ 1) = 1
  pos : ∀ (f : I → ℝ) (B : ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ B) → 0 ≤ m f

structure Aff189 extends Avg189 ℝ where
  affine : ∀ (f : ℝ → ℝ), U189 f → ∀ a b : ℝ, a ≠ 0 →
    m (fun x ↦ f (a*x+b)) = m f

abbrev pt189 (x y : ℝ) : ℝ² := !₂[x,y]

def mark189 {n : ℕ} (C : ℝ² → Fin n) (i : Fin n) (t x u v : ℝ) : ℝ :=
  if t ≠ 0 ∧ C (pt189 (u+x/t) (v+1/t)) = i ∧ C (pt189 (u-x/t) (v-1/t)) = i
  then 1 else 0

theorem Avg189.const189 {I : Type} (A : Avg189 I) (k : ℝ) :
    A.m (fun _ ↦ k) = k := by
  have h := map_smul A.m k (fun _ ↦ (1:ℝ))
  simpa [A.one, Pi.smul_def] using h

theorem Avg189.add189 {I : Type} (A : Avg189 I) (f g : I → ℝ) :
    A.m (fun x ↦ f x + g x) = A.m f + A.m g := map_add A.m _ _

theorem Avg189.sub189 {I : Type} (A : Avg189 I) (f g : I → ℝ) :
    A.m (fun x ↦ f x - g x) = A.m f - A.m g := map_sub A.m _ _

theorem Avg189.mul189 {I : Type} (A : Avg189 I) (k : ℝ) (f : I → ℝ) :
    A.m (fun x ↦ k * f x) = k * A.m f := map_smul A.m k f

theorem Avg189.sum189 {I J : Type} (A : Avg189 I) (S : Finset J) (f : J → I → ℝ) :
    A.m (fun x ↦ ∑ i ∈ S, f i x) = ∑ i ∈ S, A.m (f i) := by
  rw [← map_sum]
  congr 1
  ext x
  simp only [Finset.sum_apply]

theorem Avg189.unit189 {I : Type} (A : Avg189 I) (f : I → ℝ) (hf : U189 f) :
    0 ≤ A.m f ∧ A.m f ≤ 1 := by
  refine ⟨A.pos f 1 hf, ?_⟩
  have h := A.pos (fun x ↦ 1 - f x) 1 (fun x ↦ by
    have h₁ := hf x
    constructor <;> linarith)
  rw [A.sub189, A.const189] at h
  linarith

theorem Aff189.except189 (A : Aff189) (f g : ℝ → ℝ) (a : ℝ)
    (h : ∀ x, x ≠ a → f x = g x) : A.m f = A.m g := by
  classical
  let e : ℝ → ℝ → ℝ := fun b x ↦ if x = b then 1 else 0
  have he (b : ℝ) : U189 (e b) := by intro x; unfold e; split <;> norm_num
  have hs (b : ℝ) : A.m (e b) = A.m (e a) := by
    rw [← A.affine (e a) (he a) 1 (a-b) (by norm_num)]
    congr 1; ext x
    simp only [e, one_mul]
    simp only [show x + (a-b) = a ↔ x = b by constructor <;> intro h' <;> linarith]
  have hzero : A.m (e a) = 0 := by
    refine le_antisymm ?_ (A.toAvg189.unit189 _ (he a)).1
    by_contra! hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / A.m (e a))
    let u : ℝ → ℝ := fun x ↦ ∑ i ∈ range n, e (i:ℝ) x
    have hu : U189 u := by
      intro x
      refine ⟨sum_nonneg fun i _ ↦ (he i x).1, ?_⟩
      by_cases hz : ∃ i ∈ range n, x = (i:ℝ)
      · obtain ⟨i,hi,rfl⟩ := hz
        unfold u
        rw [Finset.sum_eq_single_of_mem i hi]
        · exact (he _ _).2
        intro j _ hji
        simp [e, Ne.symm hji]
      push Not at hz
      unfold u
      rw [Finset.sum_eq_zero (s := range n) (f := fun i : ℕ ↦ e i x) (fun i hi ↦ if_neg (hz i hi))]
      norm_num
    have hn' := (A.toAvg189.unit189 u hu).2
    unfold u at hn'
    rw [A.toAvg189.sum189 _ (fun i : ℕ ↦ e i)] at hn'
    simp only [hs, sum_const, card_range, nsmul_eq_mul] at hn'
    exact not_lt.mpr hn' ((div_lt_iff₀ hpos).mp hn)
  have heq : (fun x ↦ f x - g x) = fun x ↦ (f a - g a) * e a x := by
    ext x
    by_cases hx : x = a
    · simp [hx, e]
    · simp [hx, e, h x hx]
  have haux := congrArg A.m heq
  rw [A.toAvg189.sub189, A.toAvg189.mul189, hzero] at haux
  linarith

def Avg189.prod189 {I J : Type} (A : Avg189 I) (B : Avg189 J) : Avg189 (I × J) where
  m := {
    toFun := fun f ↦ A.m (fun i ↦ B.m (fun j ↦ f (i,j)))
    map_add' := by
      intro f g
      simp only [Pi.add_apply, B.add189, A.add189]
    map_smul' := by
      intro k f
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, B.mul189, A.mul189]
  }
  one := by
    change A.m (fun _ ↦ B.m (fun _ ↦ 1)) = 1
    simp only [B.one, A.one]
  pos := by
    intro f k hf
    apply A.pos _ k
    intro i
    refine ⟨B.pos _ k (fun j ↦ hf (i,j)), ?_⟩
    have hu := B.pos (fun j ↦ k - f (i,j)) k (fun j ↦ by
      have h := hf (i,j)
      constructor <;> linarith)
    rw [B.sub189, B.const189] at hu
    linarith

namespace MA189

open Filter Topology

/- A linear limit along an ultrafilter. Its values away from the subspace
of convergent functions will never be used for estimates. -/
private theorem linearLimit {J : Type} (F : Filter J) [F.NeBot] :
    ∃ L : (J → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f F (𝓝 x) → L f = x := by
  let V : Submodule ℝ (J → ℝ) := {
    carrier := {f | ∃ x : ℝ, Tendsto f F (𝓝 x)}
    zero_mem' := ⟨0, tendsto_const_nhds⟩
    add_mem' := by
      rintro f g ⟨s, hs⟩ ⟨t, ht⟩
      exact ⟨s+t, hs.add ht⟩
    smul_mem' := by
      rintro a f ⟨s, hs⟩
      exact ⟨a • s, hs.const_smul a⟩
  }
  have hc (v : V) : Tendsto (v : J → ℝ) F (𝓝 (limUnder F (v : J → ℝ))) :=
    tendsto_nhds_limUnder v.property
  let l : V →ₗ[ℝ] ℝ := {
    toFun v := limUnder F (v : J → ℝ)
    map_add' := fun v w ↦ tendsto_nhds_unique (hc (v + w)) ((hc v).add (hc w))
    map_smul' := fun a v ↦ tendsto_nhds_unique (hc (a • v)) ((hc v).const_smul a)
  }
  obtain ⟨L,hL⟩ := l.exists_extend
  refine ⟨L, fun f x h ↦ ?_⟩
  let v : V := ⟨f, x, h⟩
  exact (LinearMap.congr_fun hL v).trans (tendsto_nhds_unique (hc v) h)

variable {I : Type}

private theorem scalar (A : Avg189 I) (k : ℝ) : A.m (fun _ ↦ k) = k := by
  have he : (fun _ : I ↦ k) = k • (fun _ ↦ (1 : ℝ)) := by ext; simp
  rw [he, map_smul, A.one, smul_eq_mul, mul_one]

private theorem inRange (A : Avg189 I) (f : I → ℝ) (B : ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ B) : 0 ≤ A.m f ∧ A.m f ≤ B := by
  refine ⟨A.pos f B hf, ?_⟩
  have h := A.pos ((fun _ ↦ B) - f) B (fun x ↦ by
    simp only [Pi.sub_apply]
    constructor <;> linarith [hf x])
  rw [map_sub, scalar] at h
  exact sub_nonneg.mp h

private theorem avgLimit {J : Type} (F : Ultrafilter J) (A : J → Avg189 I) :
    ∃ a : Avg189 I, ∀ f : I → ℝ, ∀ x : ℝ,
      Tendsto (fun j ↦ (A j).m f) (F : Filter J) (𝓝 x) → a.m f = x := by
  obtain ⟨L,hL⟩ := linearLimit (F : Filter J)
  let m := L.comp (LinearMap.pi fun j ↦ (A j).m)
  have hm (f : I → ℝ) (x : ℝ)
      (h : Tendsto (fun j ↦ (A j).m f) (F : Filter J) (𝓝 x)) : m f = x := hL _ _ h
  refine ⟨⟨m, hm _ _ ?_, ?_⟩, hm⟩
  · simpa only [Avg189.one] using
      (tendsto_const_nhds (x := (1:ℝ)) (f := (F : Filter J)))
  · intro f B hf
    let g (j : J) := (A j).m f
    obtain ⟨x,hx,hg⟩ := isCompact_Icc.ultrafilter_le_nhds
      (Ultrafilter.map g F) (le_principal_iff.mpr
        (Ultrafilter.mem_map.mpr (Filter.Eventually.of_forall
          (fun j ↦ show g j ∈ Set.Icc 0 B from inRange (A j) f B hf))))
    rw [Ultrafilter.coe_map] at hg
    rw [hm f x hg]
    exact hx.1

private def pull (A : Avg189 I) (φ : I → I) : (I → ℝ) →ₗ[ℝ] ℝ where
  toFun f := A.m (fun x ↦ f (φ x))
  map_add' f g := map_add A.m (fun x ↦ f (φ x)) (fun x ↦ g (φ x))
  map_smul' k f := map_smul A.m k (fun x ↦ f (φ x))

variable [AddCommGroup I]

private def shiftAvg (A : Avg189 I) (a : I) (n : ℕ) : Avg189 I where
  m := ((n:ℝ)+1)⁻¹ • ∑ j ∈ range (n+1), pull A (fun x ↦ j • a + x)
  one := by
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
    simp [pull, A.one, inv_mul_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)]
  pos := by
    intro f B hf
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
    refine mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ ?_)
    exact A.pos (fun x ↦ f (j • a + x)) B (fun x ↦ hf _)

private theorem shiftAvg_apply (A : Avg189 I) (a : I) (n : ℕ) (f : I → ℝ) :
    (shiftAvg A a n).m f =
    ((n:ℝ)+1)⁻¹ * ∑ j ∈ range (n+1), A.m (fun x ↦ f (j • a + x)) := by
  simp [shiftAvg, pull]

/-- Average along a finite segment of one new generator. -/
private theorem finiteApprox (S : Finset I) (n : ℕ) : ∃ A : Avg189 I,
    ∀ b ∈ S, ∀ f : I → ℝ, U189 f →
      |A.m (fun x ↦ f (b+x)) - A.m f| ≤ 1 / ((n:ℝ)+1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⟨LinearMap.proj 0, rfl, fun f B hf ↦ (hf 0).1⟩, ?_⟩
    simp
  | @insert a S ha ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨shiftAvg A a n, ?_⟩
    intro b hb f hf
    rw [shiftAvg_apply, shiftAvg_apply, ← mul_sub, abs_mul, abs_of_pos (by positivity),
      ← Finset.sum_sub_distrib]
    have hbound : 0 < (n:ℝ)+1 := by positivity
    apply le_trans (b := ((n:ℝ)+1)⁻¹ * 1) _ (by simp)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases mem_insert.mp hb with h|h
    · subst b
      let g (j : ℕ) := A.m (fun x ↦ f (j • a + x))
      have hg (j : ℕ) : 0 ≤ g j ∧ g j ≤ 1 := inRange A _ 1 (fun x ↦ hf (j • a + x))
      have he (j : ℕ) : A.m (fun x ↦ f (a + (j • a + x))) = g (j+1) := by
        simp only [g, add_smul, one_smul]
        congr 1
        ext x
        rw [add_comm (j • a) a, add_assoc]
      simp_rw [he]
      change |∑ j ∈ range (n+1), (g (j+1) - g j)| ≤ 1
      rw [sum_range_sub, abs_le]
      constructor <;> linarith [hg 0, hg (n+1)]
    · refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ range (n+1), (1 / ((n:ℝ)+1)) := by
          refine sum_le_sum (fun j _ ↦ ?_)
          simp_rw [add_left_comm b (j • a)]
          exact hA b h (fun x ↦ f (j • a + x)) (fun x ↦ hf _)
        _ = 1 := by simp [mul_inv_cancel₀ hbound.ne']

private theorem translation : ∃ A : Avg189 I, ∀ (f : I → ℝ), U189 f →
    ∀ b : I, A.m (fun x ↦ f (b+x)) = A.m f := by
  classical
  let J := Finset I × ℕ
  let F : Ultrafilter J := Ultrafilter.of atTop
  choose A hA using (fun j : Finset I × ℕ ↦ finiteApprox j.1 j.2)
  obtain ⟨B,hB⟩ := avgLimit F A
  refine ⟨B, fun f hf b ↦ ?_⟩
  have he : Tendsto (fun j : J ↦ j.2) (F : Filter J) atTop := by
    refine Tendsto.mono_left ?_ (Ultrafilter.of_le atTop)
    refine tendsto_atTop.2 (fun n ↦ ?_)
    exact (eventually_ge_atTop (α := J) (∅,n)).mono fun _ hj ↦ hj.2
  have hd : Tendsto (fun j : J ↦ (A j).m ((fun x ↦ f (b+x)) - f)) (F : Filter J) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp he)
    have hF : (F : Filter J) ≤ atTop := Ultrafilter.of_le _
    filter_upwards [(eventually_ge_atTop (α := J) ({b},0)).filter_mono hF] with j hj
    dsimp only [Function.comp_apply]
    rw [map_sub]
    exact hA j b (Finset.singleton_subset_iff.mp hj.1) f hf
  have h := hB _ 0 hd
  rw [map_sub] at h
  exact sub_eq_zero.mp h

end MA189

/-- Take a translation-invariant mean and then average its dilations using
a second invariant mean on the group of nonzero real numbers. -/
theorem existence189 : Nonempty Aff189 := by
  obtain ⟨A,hA⟩ := MA189.translation (I := ℝ)
  obtain ⟨B,hB⟩ := MA189.translation (I := Additive ℝˣ)
  let action (u : Additive ℝˣ) (x : ℝ) : ℝ := (u.toMul : ℝ) * x
  let m := B.m.comp (LinearMap.pi (fun u ↦ MA189.pull A (action u)))
  have hm (f : ℝ → ℝ) : m f = B.m (fun u ↦ A.m (fun x ↦ f (action u x))) := rfl
  refine ⟨⟨⟨m, ?_, ?_⟩, ?_⟩⟩
  · rw [hm]
    simp only [A.one,B.one]
  · intro f C hf
    rw [hm]
    exact B.pos _ C (fun u ↦ MA189.inRange A _ C (fun x ↦ hf (action u x)))
  · intro f hf a b ha
    rw [hm,hm]
    let u : Additive ℝˣ := Additive.ofMul (Units.mk0 a ha)
    let F (v : Additive ℝˣ) := A.m (fun x ↦ f (action v x))
    have hF : U189 F := fun v ↦ MA189.inRange A _ 1 (fun x ↦ hf (action v x))
    refine Eq.trans ?_ (hB F hF u)
    congr 1
    ext v
    let c := a * (v.toMul : ℝ)
    have hc : c ≠ 0 := mul_ne_zero ha v.toMul.ne_zero
    have hv (x : ℝ) : action (u + v) x = c * x := rfl
    have hg : U189 (fun x ↦ f (c*x)) := fun x ↦ hf _
    refine Eq.trans ?_ ((hA _ hg (b/c)).trans ?_)
    · congr 1
      ext x
      simp only [action, c]
      have hx : a * ((v.toMul : ℝ)*x) + b = c * (b/c+x) := by
        rw [mul_add, mul_div_cancel₀ _ hc]
        unfold c
        ring
      exact congrArg f hx
    · simp only [F,hv]

/- ## A double average of a Gram kernel is nonnegative. -/

theorem Avg189.bounded189 {I : Type} (A : Avg189 I) (f : I → ℝ) (K : ℝ)
    (hf : ∀ i, |f i| ≤ K) : |A.m f| ≤ K := by
  have h₁ := A.pos (fun i ↦ K - f i) (2*K) (fun i ↦ by
    have h := abs_le.mp (hf i)
    constructor <;> linarith)
  have h₂ := A.pos (fun i ↦ K + f i) (2*K) (fun i ↦ by
    have h := abs_le.mp (hf i)
    constructor <;> linarith)
  rw [A.sub189, A.const189] at h₁
  rw [A.add189, A.const189] at h₂
  rw [abs_le]
  constructor <;> linarith

def dot189 {I : Type} (P : Avg189 I) (f g : I → ℝ) : ℝ := P.m (fun i ↦ f i * g i)

theorem dot189_comm {I : Type} (P : Avg189 I) (f g : I → ℝ) :
    dot189 P f g = dot189 P g f := by simp only [dot189, mul_comm]

theorem dot189_bound {I : Type} (P : Avg189 I) (f g : I → ℝ) (B C : ℝ)
    (hf : ∀ i, |f i| ≤ B) (hg : ∀ i, |g i| ≤ C) :
    |dot189 P f g| ≤ B*C := by
  apply P.bounded189
  intro i
  rw [abs_mul]
  exact mul_le_mul (hf i) (hg i) (abs_nonneg _) ((abs_nonneg _).trans (hf i))

theorem dot189_add {I : Type} (P : Avg189 I) (f g h : I → ℝ) :
    dot189 P (fun i ↦ f i + g i) h = dot189 P f h + dot189 P g h := by
  simp only [dot189, add_mul, P.add189]

theorem dot189_both {I : Type} (P : Avg189 I) (f g : I → ℝ) :
    dot189 P (fun i ↦ f i + g i) (fun i ↦ f i + g i) =
      dot189 P f f + 2 * dot189 P f g + dot189 P g g := by
  simp only [dot189, mul_add, P.add189, mul_comm]
  ring

private theorem sample189 {I : Type} (A : Avg189 ℝ) (P : Avg189 I)
    (F : ℝ → I → ℝ) (K : ℝ) (_hK : 0 ≤ K) (hF : ∀ t i, |F t i| ≤ K)
    (n : ℕ) (S : I → ℝ) (B : ℝ) (hS : ∀ i, |S i| ≤ B) :
    let T := A.m (fun t ↦ A.m (fun u ↦ dot189 P (F t) (F u)))
    0 ≤ dot189 P S S + (2*n:ℝ) * A.m (fun t ↦ dot189 P S (F t)) +
      n*K^2 + n*(n-1:ℝ)*T := by
  intro T
  induction n generalizing S B with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine P.pos _ (B^2) fun i ↦ ⟨mul_self_nonneg _, ?_⟩
    have h := abs_le.mp (hS i)
    nlinarith
  | succ n ih =>
    let Z := fun (t : ℝ) (i : I) ↦ S i + F t i
    have hZ (t : ℝ) (i : I) : |Z t i| ≤ B+K :=
      (abs_add_le _ _).trans (add_le_add (hS i) (hF t i))

    have hmean := A.pos
      (fun t ↦ dot189 P (Z t) (Z t) + 2*n*A.m (fun u ↦ dot189 P (Z t) (F u)) +
                 n*K^2 + n*(n-1:ℝ)*T)
      ((B+K)*(B+K) + 2*n*((B+K)*K) + n*K^2 + n*(n-1:ℝ)*T) (fun t ↦ by
        refine ⟨ih (Z t) (B+K) (hZ t), ?_⟩
        have h₁ := (abs_le.mp (dot189_bound P _ _ _ _ (hZ t) (hZ t))).2
        have h₂ := (abs_le.mp (A.bounded189 (fun u ↦ dot189 P (Z t) (F u)) ((B+K)*K)
          (fun u ↦ dot189_bound P _ _ _ _ (hZ t) (hF u)))).2
        gcongr)
    have hdiag : A.m (fun t ↦ dot189 P (F t) (F t)) ≤ K*K :=
      (abs_le.mp (A.bounded189 _ _ fun t ↦ dot189_bound P _ _ _ _ (hF t) (hF t))).2
    unfold Z at hmean
    simp only [dot189_both] at hmean
    simp only [dot189_add, A.add189, A.mul189, A.const189] at hmean
    rw [Nat.cast_succ]
    unfold T at *
    linarith

theorem gram189 {I : Type} (A : Avg189 ℝ) (P : Avg189 I)
    (F : ℝ → I → ℝ) (K : ℝ) (hK : 0 ≤ K) (hF : ∀ t i, |F t i| ≤ K) :
    0 ≤ A.m (fun t ↦ A.m (fun u ↦ dot189 P (F t) (F u))) := by
  let T := A.m (fun t ↦ A.m (fun u ↦ dot189 P (F t) (F u)))
  change 0 ≤ T
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt (K^2 / (-T))
  have hn' := (div_lt_iff₀ (by linarith : 0 < -T)).mp hn
  have hneg : K^2 + n*T < 0 := by linarith
  have htest := sample189 A P F K hK hF (n+1) (fun _ ↦ 0) 0 (by simp)
  have hzero (g : I → ℝ) : dot189 P (fun _ ↦ 0) g = 0 := by simp [dot189, P.const189]
  simp only [hzero, A.const189, Nat.cast_succ] at htest
  have haux := mul_neg_of_pos_of_neg (by positivity : 0 < (n:ℝ)+1) hneg
  unfold T at *
  linarith

/- ## Averaged inner products. No interchange of the two averages is used. -/

def form189 {I : Type} (A : Avg189 ℝ) (P : Avg189 I)
    (F G : ℝ → I → ℝ) : ℝ := A.m (fun t ↦ A.m (fun u ↦ dot189 P (F t) (G u)))

theorem form189_expand_left {I : Type} (A : Avg189 ℝ) (P : Avg189 I)
    (F G H W : ℝ → I → ℝ) (k : ℝ) :
    form189 A P (fun t i ↦ F t i - G t i + k * (F t i - H t i)) W =
      form189 A P F W - form189 A P G W + k * (form189 A P F W - form189 A P H W) := by
  simp only [form189, dot189, add_mul, sub_mul, mul_assoc, P.add189, P.sub189,
    P.mul189, A.add189, A.sub189, A.mul189]

theorem form189_expand_right {I : Type} (A : Avg189 ℝ) (P : Avg189 I)
    (F G H W : ℝ → I → ℝ) (k : ℝ) :
    form189 A P W (fun t i ↦ F t i - G t i + k * (F t i - H t i)) =
      form189 A P W F - form189 A P W G + k * (form189 A P W F - form189 A P W H) := by
  have mul (x y : ℝ) : x * (k * y) = k * (x * y) := by ring
  simp only [form189, dot189, mul_add, mul_sub, mul, P.add189, P.sub189,
    P.mul189, A.add189, A.sub189, A.mul189]

theorem form189_const {I : Type} (A : Avg189 ℝ) (P : Avg189 I)
    (F : ℝ → I → ℝ) (g : I → ℝ) :
    form189 A P (fun _ ↦ g) F = form189 A P F (fun _ ↦ g) := by
  simp only [form189, A.const189]
  congr 1; ext t
  exact dot189_comm P _ _

theorem form189_lower {I : Type} (A : Avg189 ℝ) (P : Avg189 I)
    (F : ℝ → I → ℝ) (hF : ∀ t, U189 (F t)) :
    (A.m (fun t ↦ P.m (F t)))^2 ≤ form189 A P F F := by
  let m := A.m (fun t ↦ P.m (F t))
  have hm : 0 ≤ m ∧ m ≤ 1 := A.unit189 _ fun t ↦ P.unit189 _ (hF t)
  have h := gram189 A P (fun t i ↦ F t i - m) 1 (by norm_num) (by
    intro t i; have hi := hF t i
    rw [abs_le]; constructor <;> linarith)
  have e (t u : ℝ) : dot189 P (fun i ↦ F t i - m) (fun i ↦ F u i - m) =
      dot189 P (F t) (F u) - m * P.m (F t) - m * P.m (F u) + m^2 := by
    have hr (i : I) : (F t i - m) * (F u i - m) =
        F t i * F u i - m * F t i - m * F u i + m^2 := by ring
    simp only [dot189, hr, P.add189, P.sub189, P.mul189, P.const189]
  simp only [e, A.add189, A.sub189, A.mul189, A.const189] at h
  unfold form189
  unfold m at h
  linarith

theorem impossible189 {I : Type} (A : Avg189 ℝ) (P : Avg189 I)
    (F H : ℝ → I → ℝ) (g : I → ℝ)
    (hF : ∀ t, U189 (F t)) (hH : ∀ t, U189 (H t)) (hg : U189 g)
    (hp : 0 < A.m (fun t ↦ P.m (F t)))
    (hfh : form189 A P F H = form189 A P F F)
    (hhf : form189 A P H F = form189 A P F F)
    (hhh : form189 A P H H = form189 A P F F)
    (hfg : form189 A P F (fun _ ↦ g) = form189 A P F F)
    (hhg : form189 A P H (fun _ ↦ g) = 0) : False := by
  have hx : 0 < form189 A P F F :=
    lt_of_lt_of_le (sq_pos_of_pos hp) (form189_lower A P F hF)
  let k := form189 A P (fun _ ↦ g) (fun _ ↦ g) / form189 A P F F
  have he : k * form189 A P F F = form189 A P (fun _ ↦ g) (fun _ ↦ g) :=
    div_mul_cancel₀ _ hx.ne'
  let V := fun t i ↦ F t i - g i + k * (F t i - H t i)
  have hv : 0 ≤ form189 A P V V := by
    refine gram189 A P V (1+|k|) (by positivity) ?_
    intro t i
    have hi := hF t i
    have hj := hH t i
    have hl := hg i
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith))
  unfold V at hv
  simp only [form189_expand_left, form189_expand_right, form189_const A P F g,
    form189_const A P H g, hfh, hhf, hhh, hfg, hhg] at hv
  have hz : 0 ≤ form189 A P (fun _ ↦ g) (fun _ ↦ g) :=
    le_trans (sq_nonneg _) (form189_lower A P (fun _ ↦ g) fun _ ↦ hg)
  linarith

/- ## The shear calculation. The parameters are always averaged in the
written order. Distinct slopes give exactly the same averaged product. -/

section Shear
variable {I : Type}

def kernel189 (A : Aff189) (P : Avg189 I) (f g : ℝ → I → ℝ) : ℝ :=
  A.m (fun d ↦ A.m (fun x ↦ P.m (fun i ↦ f x i * g (x+d) i)))

theorem shear189 (A : Aff189) (P : Avg189 I) (f g : ℝ → I → ℝ)
    (hf : ∀ x, U189 (f x)) (hg : ∀ x, U189 (g x))
    (b c r l : ℝ) (hbc : b ≠ c) :
    A.m (fun v ↦ A.m (fun x ↦ P.m (fun i ↦
        f (x+(b*v+r)) i * g (x+(c*v+l)) i))) = kernel189 A P f g := by
  have hp (x y : ℝ) :
      0 ≤ P.m (fun i ↦ f x i * g y i) ∧ P.m (fun i ↦ f x i * g y i) ≤ 1 := by
    refine P.unit189 _ fun i ↦ ⟨mul_nonneg (hf x i).1 (hg y i).1, ?_⟩
    exact mul_le_one₀ (hf x i).2 (hg y i).1 (hg y i).2
  let L := fun d x ↦ P.m (fun i ↦ f x i * g (x+d) i)
  have hL (d : ℝ) : U189 (L d) := fun x ↦ hp x (x+d)
  have hL' : U189 (fun d ↦ A.m (L d)) :=
    fun d ↦ A.toAvg189.unit189 _ (hL d)
  change _ = A.m (fun d ↦ A.m (L d))
  rw [← A.affine _ hL' (c-b) (l-r) (sub_ne_zero.mpr hbc.symm)]
  congr 1; ext v
  rw [← A.affine _ (hL _) 1 (b*v+r) one_ne_zero]
  simp only [L, one_mul, show ∀ x, x + (b*v+r) + ((c-b)*v + (l-r)) = x + (c*v+l)
    from fun x ↦ by ring]

abbrev space189 (I : Type) := ℝ × ℝ × ℝ × I

def joint189 (A : Aff189) (P : Avg189 I) : Avg189 (space189 I) :=
  A.toAvg189.prod189 (A.toAvg189.prod189 (A.toAvg189.prod189 P))

def free189 (B : ℝ → ℝ → I → ℝ) (t : ℝ) (w : space189 I) : ℝ :=
  B t (w.2.2.1+t*w.2.1) w.2.2.2

def fixed189 (B : ℝ → ℝ → I → ℝ) (a t : ℝ) (w : space189 I) : ℝ :=
  B t (w.2.2.1+a*t*w.1) w.2.2.2

def anchor189 (B : ℝ → ℝ → I → ℝ) (w : space189 I) : ℝ :=
  B w.1 w.2.2.1 w.2.2.2

variable (A : Aff189) (P : Avg189 I) (B : ℝ → ℝ → I → ℝ)
    (hB : ∀ t x, U189 (B t x))

include hB

theorem free_mean189 (t : ℝ) :
    (joint189 A P).m (free189 B t) = A.m (fun x ↦ P.m (B t x)) := by
  change A.m (fun _ ↦ A.m (fun v ↦ A.m (fun x ↦ P.m (B t (x+t*v))))) = _
  rw [A.toAvg189.const189]
  have h (v : ℝ) : A.m (fun x ↦ P.m (B t (x+t*v))) = A.m (fun x ↦ P.m (B t x)) := by
    simpa only [one_mul] using A.affine (fun x ↦ P.m (B t x))
      (fun x ↦ P.unit189 _ (hB t x)) 1 (t*v) one_ne_zero
  simp only [h, A.toAvg189.const189]

theorem free_free189 (t u : ℝ) (h : t ≠ u) :
    dot189 (joint189 A P) (free189 B t) (free189 B u) =
      kernel189 A P (B t) (B u) := by
  change A.m (fun _ ↦ A.m (fun v ↦ A.m (fun x ↦
    P.m (fun i ↦ B t (x+t*v) i * B u (x+u*v) i)))) = _
  rw [A.toAvg189.const189]
  simpa only [add_zero] using shear189 A P _ _ (hB t) (hB u) t u 0 0 h

theorem fixed_fixed189 (a : ℝ) (ha : a ≠ 0) (t u : ℝ) (h : t ≠ u) :
    dot189 (joint189 A P) (fixed189 B a t) (fixed189 B a u) =
      kernel189 A P (B t) (B u) := by
  change A.m (fun s ↦ A.m (fun _ ↦ A.m (fun x ↦
    P.m (fun i ↦ B t (x+a*t*s) i * B u (x+a*u*s) i)))) = _
  simp only [A.toAvg189.const189]
  simpa only [add_zero] using shear189 A P _ _ (hB t) (hB u) (a*t) (a*u) 0 0
    (fun h' ↦ h (mul_left_cancel₀ ha h'))

theorem free_fixed189 (a t u : ℝ) (h : t ≠ 0) :
    dot189 (joint189 A P) (free189 B t) (fixed189 B a u) =
      kernel189 A P (B t) (B u) := by
  change A.m (fun s ↦ A.m (fun v ↦ A.m (fun x ↦
    P.m (fun i ↦ B t (x+t*v) i * B u (x+a*u*s) i)))) = _
  rw [← A.toAvg189.const189 (kernel189 A P (B t) (B u))]
  congr 1; ext s
  simpa only [add_zero, zero_mul, zero_add] using
    shear189 A P _ _ (hB t) (hB u) t 0 0 (a*u*s) h

theorem fixed_free189 (a t u : ℝ) (h : u ≠ 0) :
    dot189 (joint189 A P) (fixed189 B a t) (free189 B u) =
      kernel189 A P (B t) (B u) := by
  change A.m (fun s ↦ A.m (fun v ↦ A.m (fun x ↦
    P.m (fun i ↦ B t (x+a*t*s) i * B u (x+u*v) i)))) = _
  rw [← A.toAvg189.const189 (kernel189 A P (B t) (B u))]
  congr 1; ext s
  simpa only [add_zero, zero_mul, zero_add] using
    shear189 A P _ _ (hB t) (hB u) 0 u (a*t*s) 0 h.symm

theorem free_anchor189 (t : ℝ) (h : t ≠ 0) :
    dot189 (joint189 A P) (free189 B t) (anchor189 B) =
      A.m (fun s ↦ kernel189 A P (B t) (B s)) := by
  change A.m (fun s ↦ A.m (fun v ↦ A.m (fun x ↦
    P.m (fun i ↦ B t (x+t*v) i * B s x i)))) = _
  congr 1; ext s
  simpa only [add_zero, zero_mul] using
    shear189 A P _ _ (hB t) (hB s) t 0 0 0 h

end Shear

/-- Positive average gives a pair of the required determinant. -/
theorem collision189 {I : Type} (A : Aff189) (P : Avg189 I)
    (B : ℝ → ℝ → I → ℝ) (hB : ∀ t x, U189 (B t x))
    (hp : 0 < A.m (fun t ↦ A.m (fun x ↦ P.m (B t x))))
    (a : ℝ) (ha : a ≠ 0) :
    ∃ s t x i, 0 < B s x i ∧ 0 < B t (x+a*t*s) i := by
  by_contra! hneg
  let J := joint189 A P
  let X := A.m (fun t ↦ A.m (fun u ↦ kernel189 A P (B t) (B u)))
  have hfree : form189 A.toAvg189 J (free189 B) (free189 B) = X := by
    unfold form189 X
    congr 1; ext t
    apply A.except189 _ _ t
    intro u hu
    exact free_free189 A P B hB t u hu.symm
  refine impossible189 A.toAvg189 J (free189 B) (fixed189 B a) (anchor189 B)
    (fun t w ↦ hB t _ _) (fun t w ↦ hB t _ _) (fun w ↦ hB _ _ _) ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [J, free_mean189 A P B hB] using hp
  · rw [hfree]
    apply A.except189 _ _ 0
    intro t ht
    congr 1; ext u
    exact free_fixed189 A P B hB a t u ht
  · rw [hfree]
    unfold form189 X
    congr 1; ext t
    apply A.except189 _ _ 0
    intro u hu
    exact fixed_free189 A P B hB a t u hu
  · rw [hfree]
    unfold form189 X
    congr 1; ext t
    apply A.except189 _ _ t
    intro u hu
    exact fixed_fixed189 A P B hB a ha t u hu.symm
  · rw [hfree]
    unfold form189 X
    simp only [A.toAvg189.const189]
    apply A.except189 _ _ 0
    intro t ht
    exact free_anchor189 A P B hB t ht
  · have hz (t : ℝ) (w : space189 I) : fixed189 B a t w * anchor189 B w = 0 := by
      rcases w with ⟨s,v,x,i⟩
      change B t (x+a*t*s) i * B s x i = 0
      by_cases h : 0 < B s x i
      · rw [le_antisymm (hneg s t x i h) (hB t _ i).1, zero_mul]
      · rw [le_antisymm (not_lt.mp h) (hB s _ i).1, mul_zero]
    simp only [form189, dot189, hz, J.const189, A.toAvg189.const189]

/- ## A positive average of symmetric pairs of a single color. -/

private theorem cover189 {I J : Type} [Fintype J] (M : Avg189 I)
    (z : I → ℝ) (hz : U189 z) (hm : M.m z = 1)
    (f : J → I → ℝ) (hf : ∀ j, U189 (f j)) (hc : ∀ p, z p ≤ ∑ j, f j p) :
    ∃ j, 0 < M.m (f j) := by
  have h := M.pos (fun p ↦ (∑ j, f j p) - z p) (Fintype.card J) (fun p ↦ by
    refine ⟨sub_nonneg.mpr (hc p), ?_⟩
    calc
      _ ≤ ∑ j, f j p := sub_le_self _ (hz p).1
      _ ≤ ∑ _j : J, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hf j p).2
      _ = _ := by simp)
  rw [M.sub189, M.sum189 _ f, hm] at h
  by_contra! h'
  have he : ∑ j, M.m (f j) ≤ 0 := Finset.sum_nonpos (fun j _ ↦ h' j)
  linarith

private theorem markUnit189 {n : ℕ} (C : ℝ² → Fin n) (i : Fin n) (t x u : ℝ) :
    U189 (mark189 C i t x u) := by
  intro v
  unfold mark189
  split <;> norm_num

/-- Shifts of the common center and a nonzero dilation of the outer
parameter leave the iterated average unchanged. -/
private theorem change189 (A : Aff189) {n : ℕ} (C : ℝ² → Fin n) (i : Fin n)
    (d k : ℝ) (hd : d ≠ 0) :
    A.m (fun t ↦ A.m (fun x ↦ A.m (fun u ↦ A.m (fun v ↦
      mark189 C i (t/d) x (u+k*x/t) (v+k/t))))) =
    A.m (fun t ↦ A.m (fun x ↦ A.m (fun u ↦ A.m (fun v ↦ mark189 C i t x u v)))) := by
  let g := fun t x u ↦ A.m (mark189 C i t x u)
  have hg (t x : ℝ) : U189 (g t x) :=
    fun u ↦ A.toAvg189.unit189 _ (markUnit189 C i t x u)
  have h₁ (t x u : ℝ) :
      A.m (fun v ↦ mark189 C i (t/d) x (u+k*x/t) (v+k/t)) = g (t/d) x (u+k*x/t) := by
    simpa only [one_mul] using
      A.affine _ (markUnit189 C i (t/d) x (u+k*x/t)) 1 (k/t) one_ne_zero
  have h₂ (t x : ℝ) :
      A.m (fun u ↦ g (t/d) x (u+k*x/t)) = A.m (g (t/d) x) := by
    simpa only [one_mul] using A.affine _ (hg (t/d) x) 1 (k*x/t) one_ne_zero
  simp_rw [h₁, h₂]
  let b := fun t ↦ A.m (fun x ↦ A.m (g t x))
  have hb : U189 b := fun t ↦ A.toAvg189.unit189 _
    (fun x ↦ A.toAvg189.unit189 _ (hg t x))
  change A.m (fun t ↦ b (t/d)) = A.m b
  simpa only [add_zero, div_eq_mul_inv, mul_comm _ d⁻¹] using
    A.affine b hb d⁻¹ 0 (inv_ne_zero hd)

private abbrev Pair189 (n : ℕ) :=
  {ij : Fin (n+1) × Fin (n+1) // ij.1 ≠ ij.2} × Fin n

private def shifted189 {n : ℕ} (C : ℝ² → Fin n) (q : Pair189 n)
    (w : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let i : ℝ := q.1.val.1.val
  let j : ℝ := q.1.val.2.val
  let (t,x,u,v) := w
  mark189 C q.2 (t/(j-i)) x (u+(i+j)*x/t) (v+(i+j)/t)

private theorem delta189 {n : ℕ} (i j : Fin (n+1)) (h : i ≠ j) :
    (j.val:ℝ) - i.val ≠ 0 := by
  apply sub_ne_zero.mpr
  exact_mod_cast (show j.val ≠ i.val from fun e ↦ h (Fin.ext e.symm))

/-- Among n+1 equally spaced points there are two with the same color. -/
private theorem hit189 {n : ℕ} (C : ℝ² → Fin n) (t x u v : ℝ) (ht : t ≠ 0) :
    ∃ q, shifted189 C q (t,x,u,v) = 1 := by
  let c (i : Fin (n+1)) := C (pt189 (u+2*(i.val:ℝ)*x/t) (v+2*(i.val:ℝ)/t))
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  refine ⟨(⟨(i,j),hij⟩, c i), ?_⟩
  have hd := delta189 i j hij
  change mark189 C (c i) (t/((j.val:ℝ)-i.val)) x
    (u+((i.val:ℝ)+j.val)*x/t) (v+((i.val:ℝ)+j.val)/t) = 1
  unfold mark189
  apply if_pos
  refine ⟨div_ne_zero ht hd, ?_, ?_⟩
  · refine Eq.trans ?_ he.symm
    unfold c
    congr 2 <;> field_simp <;> ring
  · unfold c
    congr 2 <;> field_simp <;> ring

theorem count189 (A : Aff189) {n : ℕ} (C : ℝ² → Fin n) :
    ∃ i, 0 < A.m (fun t ↦ A.m (fun x ↦ A.m (fun u ↦ A.m (fun v ↦ mark189 C i t x u v)))) := by
  let R := A.toAvg189
  let M := R.prod189 (R.prod189 (R.prod189 R))
  let z := fun w : ℝ × ℝ × ℝ × ℝ ↦ if w.1 = 0 then (0:ℝ) else 1
  have hz : U189 z := by intro w; unfold z; split <;> norm_num
  have hm : M.m z = 1 := by
    change A.m (fun t ↦ A.m (fun _ ↦ A.m (fun _ ↦ A.m (fun _ ↦ if t = 0 then 0 else 1)))) = 1
    simp only [A.toAvg189.const189]
    exact (A.except189 _ (fun _ ↦ 1) 0 (fun t ht ↦ if_neg ht)).trans A.one
  have hf (q : Pair189 n) : U189 (shifted189 C q) := by
    rintro ⟨t,x,u,v⟩
    exact markUnit189 C _ _ _ _ _
  have hc (w : ℝ × ℝ × ℝ × ℝ) : z w ≤ ∑ q, shifted189 C q w := by
    obtain ⟨t,x,u,v⟩ := w
    by_cases ht : t = 0
    · simpa only [z, ht, if_true] using
        (Finset.sum_nonneg (s := Finset.univ) (fun q _ ↦ (hf q (t,x,u,v)).1))
    obtain ⟨q,hq⟩ := hit189 C t x u v ht
    have hle := Finset.single_le_sum
      (f := fun p ↦ shifted189 C p (t,x,u,v)) (fun p _ ↦ (hf p _).1) (mem_univ q)
    simpa only [z, if_neg ht, hq] using hle
  obtain ⟨q,hq⟩ := cover189 M z hz hm (shifted189 C) hf hc
  refine ⟨q.2, ?_⟩
  rw [← change189 A C q.2 _ ((q.1.val.1.val:ℝ)+q.1.val.2.val)
    (delta189 _ _ q.1.property)]
  exact hq

/-- In the orientation used by the catalogue, the signed area of a turn is
the determinant of its two vectors based at the middle vertex. -/
private theorem signedArea189 (b c d : ℝ²) :
    dist b c * dist c d * (∡ b c d).sin =
      (b 0-c 0)*(d 1-c 1) - (b 1-c 1)*(d 0-c 0) := by
  let w := Module.Oriented.positiveOrientation (R := ℝ) (M := ℝ²) (ι := Fin 2)
  rw [dist_comm c d, dist_eq_norm, dist_eq_norm]
  change ‖b-c‖ * ‖d-c‖ * (w.oangle (b-c) (d-c)).sin = _
  rw [Orientation.oangle, Real.Angle.sin_coe, ← w.norm_kahler, Complex.norm_mul_sin_arg]
  simp only [w.kahler_apply_apply, Complex.real_smul, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
    mul_one, mul_zero, add_zero, zero_add]
  rw [w.areaForm_to_volumeForm, w.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis]
  ring

private theorem positiveTurn189 (b c d : ℝ²) (h : 0 < dist b c * dist c d * (∡ b c d).sin) :
    (∡ b c d).sign = 1 := by
  rw [Real.Angle.sign, sign_eq_one_iff]
  exact pos_of_mul_pos_right h (by positivity)

private theorem center189 (p q u v w z : ℝ) (h : 0 < v*w-u*z) :
    let b := pt189 (p+u) (q+v)
    let c := pt189 (p+w) (q+z)
    let d := pt189 (p-u) (q-v)
    let e := pt189 (p-w) (q-z)
    IsCcwConvexPolygon ![b,c,d,e] ∧
    dist b c * dist c d * (∡ b c d).sin = 2*(v*w-u*z) ∧
    (line[ℝ, b, c] ∥ line[ℝ, d, e] ∧ line[ℝ, b, e] ∥ line[ℝ, c, d]) := by
  intro b c d e
  have hb : dist b c * dist c d * (∡ b c d).sin = 2*(v*w-u*z) := by
    rw [signedArea189]
    simp [b,c,d]
    ring
  have hc : dist e b * dist b c * (∡ e b c).sin = 2*(v*w-u*z) := by
    rw [signedArea189]
    simp [b,c,e]
    ring
  have hd : dist d e * dist e b * (∡ d e b).sin = 2*(v*w-u*z) := by
    rw [signedArea189]
    simp [b,d,e]
    ring
  have he : dist c d * dist d e * (∡ c d e).sin = 2*(v*w-u*z) := by
    rw [signedArea189]
    simp [c,d,e]
    ring
  have hpos : 0 < 2*(v*w-u*z) := by positivity
  refine ⟨?_, hb, ?_, ?_⟩
  · rw [isCcwConvexPolygon_four]
    exact ⟨positiveTurn189 b c d (by rw [hb]; exact hpos),
           positiveTurn189 c d e (by rw [he]; exact hpos),
           positiveTurn189 d e b (by rw [hd]; exact hpos),
           positiveTurn189 e b c (by rw [hc]; exact hpos)⟩
  · apply AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul.mpr
    refine ⟨-1, ?_⟩
    ext i
    fin_cases i <;> simp [b,c,d,e,pt189,Units.smul_def]
  · apply AffineSubspace.affineSpan_pair_parallel_iff_exists_unit_smul.mpr
    refine ⟨1, ?_⟩
    ext i
    fin_cases i <;> simp [b,c,d,e,pt189] <;> ring

/-- The half-diagonals have determinant minus a. Their two opposite pairs
give a parallelogram with the required orientation and area twice a. -/
theorem geometry189 (p q s t x a : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) (ha : 0 < a) :
    let b := pt189 (p+x/s) (q+1/s)
    let c := pt189 (p+(x+a*t*s)/t) (q+1/t)
    let d := pt189 (p-x/s) (q-1/s)
    let e := pt189 (p-(x+a*t*s)/t) (q-1/t)
    IsCcwConvexPolygon ![b,c,d,e] ∧
    dist b c * dist c d * (∡ b c d).sin = 2*a ∧
    (line[ℝ, b, c] ∥ line[ℝ, d, e] ∧ line[ℝ, b, e] ∥ line[ℝ, c, d]) := by
  have hdet : (1/s)*((x+a*t*s)/t) - (x/s)*(1/t) = a := by
    field_simp
    ring
  have h := center189 p q (x/s) (1/s) ((x+a*t*s)/t) (1/t) (by rw [hdet]; exact ha)
  rw [hdet] at h
  exact h

private theorem markPos189 {n : ℕ} {C : ℝ² → Fin n} {i : Fin n} {t x u v : ℝ}
    (h : 0 < mark189 C i t x u v) :
    t ≠ 0 ∧ C (pt189 (u+x/t) (v+1/t)) = i ∧ C (pt189 (u-x/t) (v-1/t)) = i := by
  unfold mark189 at h
  split at h
  · assumption
  · exact (lt_irrefl _ h).elim

theorem solution : ¬ (¬ Erdos189For
      (fun a b c d ↦
        line[ℝ, a, b] ∥ line[ℝ, c, d] ∧
        line[ℝ, a, d] ∥ line[ℝ, b, c])
      (fun a b c d ↦ dist a b * dist b c * (∡ a b c).sin)) := by
  obtain ⟨A⟩ := existence189
  intro h
  apply h
  intro n _ C
  obtain ⟨i, hp⟩ := count189 A C
  refine ⟨i, ?_⟩
  intro area ha
  let B := fun t x (p : ℝ × ℝ) ↦ mark189 C i t x p.1 p.2
  have hB (t x : ℝ) : U189 (B t x) := by
    intro p
    unfold B mark189
    split <;> norm_num
  let a := area / 2
  have ha' : 0 < a := by unfold a; positivity
  obtain ⟨s,t,x,⟨u,v⟩,hs,ht⟩ :=
    collision189 A (A.toAvg189.prod189 A.toAvg189) B hB hp a ha'.ne'
  have hs := markPos189 (C := C) (i := i) (t := s) (x := x) (u := u) (v := v) hs
  have ht := markPos189 (C := C) (i := i) (t := t) (x := x+a*t*s) (u := u) (v := v) ht
  have hgeom := geometry189 u v s t x a hs.1 ht.1 ha'
  refine ⟨_,_,_,_, ?_, hgeom.1, hgeom.2.1.trans (by unfold a; ring), hgeom.2.2⟩
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, Set.mem_preimage,
    Set.mem_singleton_iff, hs.2.1, ht.2.1, hs.2.2, ht.2.2, and_self]

end
end OpenProblemsAttempt
