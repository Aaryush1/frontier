import FormalConjectures.ErdosProblems.«701»

/-!
# Chvátal's star bound by a sign reflection

This is a direct proof of the star statement using the reflection argument
of Fan Chang, Hong Liu and Miao Liu, *A proof of Chvátal's conjecture via
a sharp correlation inequality*, https://arxiv.org/abs/2609.19123.
Prior formalization by the contributors at https://github.com/boonsuan/chvatal,
PALOMAR-2026-09-17-000004, and Open Math Agents PR 5767 by @TheWaler.

Here we work directly on arbitrary families of sets. An antipodal sign
assigns +1 to supersets of a member of the intersecting family and −1 to sets
disjoint from such a member. On the unassigned sets an arbitrary coordinate
breaks ties. The matrix of its Walsh reflection on the given lower family has
two eigenvectors per member. Grouping the squared entries by the symmetric
difference of the row and column bounds the energy by twice a largest star.
-/

namespace OpenProblemsAttempt
noncomputable section
open Classical Finset
open scoped symmDiff Matrix

def EnergyBound : Prop :=
  ∀ {U V : Type} [Fintype U] [Fintype V] (T : Matrix U U ℝ), Tᵀ = T →
    ∀ (v : V → U → ℝ), LinearIndependent ℝ v →
      (∀ a : V, T *ᵥ (T *ᵥ v a) = v a) →
        (Fintype.card V : ℝ) ≤ ∑ x : U, ∑ y : U, T x y ^ 2

def starSize {X : Type} [Fintype X] (D : Set (Set X)) (i : X) : ℕ :=
  Fintype.card {x : Set X | x ∈ D ∧ i ∈ x}

def BoundaryBound : Prop :=
  ∀ {X : Type} [Fintype X] (D : Set (Set X)) (i : X),
    (∀ j, starSize D j ≤ starSize D i) →
    ∀ W : Set X → ℝ, W ∅ = 0 → ∑ x, W x ^ 2 = 1 →
      ∑ x : D, ∑ y : D, W (x.val ∆ y.val) ^ 2 ≤ 2 * starSize D i

/-- Indicator of a principal down-set. -/
def flag {X : Type} (D : Set (Set X)) (S : Set X) (x : D) : ℝ :=
  if x.val ⊆ S then 1 else 0

def paired {X : Type} (D A : Set (Set X)) (d : D → ℝ) (b : Bool × A) (x : D) : ℝ :=
  if b.1 then d x * flag D b.2 x else flag D b.2 x

def PairedIndependent : Prop :=
  ∀ {X : Type} [Fintype X] (D A : Set (Set X)), A ⊆ D →
    ∀ (T : Matrix D D ℝ) (d : D → ℝ), (∀ x, d x ≠ 0) →
      (∀ a : A, T *ᵥ flag D a = -(flag D a)) →
      (∀ a : A, T *ᵥ (fun x => d x * flag D a x) = (fun x => d x * flag D a x)) →
      LinearIndependent ℝ (paired D A d)

section
/-- Each independent fixed vector of the positive semidefinite matrix `T²`
contributes one unit to its trace, which is the sum of the squared entries of `T`. -/
theorem energyBound : EnergyBound := by
  intro U V _ _ T ht v hv hfix
  let A := T * T
  have hp : A.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, ht, A] using
      Matrix.posSemidef_conjTranspose_mul_self T
  have he : Submodule.span ℝ (Set.range v) ≤ Module.End.eigenspace A.toLin' 1 := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul]
    exact (Matrix.mulVec_mulVec (v a) T T).symm.trans (hfix a)
  let e : U → ℝ := hp.1.eigenvalues
  let s := univ.filter fun i => 1 = e i
  have hs : Fintype.card V ≤ s.card := by
    have h := (linearIndependent_iff_card_le_finrank_span.mp hv).trans
      ((Submodule.finrank_mono he).trans (LinearMap.finrank_eigenspace_le A.toLin' 1))
    rw [Matrix.charpoly_toLin', ← Polynomial.count_roots, hp.1.roots_charpoly_eq_eigenvalues,
      Multiset.count_map] at h
    exact h
  calc
    _ ≤ (s.card : ℝ) := by exact_mod_cast hs
    _ = ∑ i ∈ s, e i := by
      simpa using sum_congr (s₁ := s) rfl (show ∀ i ∈ s, (1 : ℝ) = e i from
        fun _ hi => (mem_filter.mp hi).2)
    _ ≤ ∑ i, e i := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ _ => hp.eigenvalues_nonneg i
    _ = A.trace := hp.1.trace_eq_sum_eigenvalues.symm
    _ = ∑ x, ∑ y, T x y ^ 2 := by
      rw [show A = T * Tᵀ by rw [ht]]
      simp [Matrix.trace, Matrix.mul_apply, sq]

end

section

/-- Evaluation at an inclusion-maximal set isolates its coefficient. -/
private theorem cancel_flags {X : Type} [Fintype X] {D A : Set (Set X)}
    (hAD : A ⊆ D) (c : A → ℝ)
    (h : ∀ x : D, ∑ a : A, c a * flag D a x = 0) : ∀ a, c a = 0 := by
  by_contra! hne
  obtain ⟨a,ha⟩ := hne
  let S := univ.filter fun b : A => c b ≠ 0
  have hS : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ a,ha⟩⟩
  obtain ⟨b,hb,hmax⟩ := Finset.exists_maximal hS
  specialize h ⟨b.val,hAD b.property⟩
  rw [sum_eq_single b] at h
  · apply (mem_filter.mp hb).2
    simpa [flag] using h
  · intro e _ hne
    by_cases he : c e = 0
    · simp [he]
    have hs : ¬ b.val ⊆ e.val :=
      fun hbe => hne (le_antisymm (hmax (mem_filter.mpr ⟨mem_univ _,he⟩) hbe) hbe)
    simp [flag,hs]
  · simp

/-- The two copies lie in opposite eigenspaces. Applying the matrix
separates any dependence into two triangular relations. -/
theorem pairedIndependent : PairedIndependent := by
  intro X _ D A hAD T d hd hneg hpos
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at hc
  let neg (a : A) := flag D a
  let pos (a : A) (x : D) := d x * flag D a x
  change (∑ a : A, c (true,a) • pos a) + (∑ a : A, c (false,a) • neg a) = 0 at hc
  have hp (a : A) : T.mulVecLin (pos a) = pos a := hpos a
  have hn (a : A) : T.mulVecLin (neg a) = -neg a := hneg a
  have ht := congrArg T.mulVecLin hc
  simp only [map_add,map_sum,map_smul,map_zero,hp,hn,smul_neg,sum_neg_distrib] at ht
  have hz (x : D) :
      (∑ a : A, c (true,a) * flag D a x) = 0 ∧
      (∑ a : A, c (false,a) * flag D a x) = 0 := by
    have h := congrFun hc x
    have h' := congrFun ht x
    simp only [Pi.add_apply,Pi.neg_apply,Pi.zero_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,pos,neg] at h h'
    constructor
    · refine (mul_eq_zero.mp (show d x * (∑ a : A, c (true,a) * flag D a x) = 0 from ?_)).resolve_left
        (hd x)
      rw [mul_sum]
      simp_rw [mul_left_comm (d x)]
      linarith
    · linarith
  rintro ⟨b,a⟩
  cases b
  · exact cancel_flags hAD (fun a => c (false,a)) (fun x => (hz x).2) a
  · exact cancel_flags hAD (fun a => c (true,a)) (fun x => (hz x).1) a

end

section
/-- A nonempty symmetric difference singles out an endpoint containing
any fixed coordinate in it. That endpoint and its side recover the pair. -/
private theorem shifted_card {X : Type} [Fintype X] (D : Set (Set X)) (s : Set X)
    (j : X) (hj : j ∈ s) :
    Fintype.card {p : D × D // p.1.val ∆ p.2.val = s} ≤ 2 * starSize D j := by
  let P := {p : D × D // p.1.val ∆ p.2.val = s}
  let A := {x : Set X | x ∈ D ∧ j ∈ x}
  have hr (p : P) (h : j ∉ p.val.1.val) : j ∈ p.val.2.val := by
    have hm : j ∈ p.val.1.val ∆ p.val.2.val := by rw [p.property]; exact hj
    exact ((Set.mem_symmDiff.mp hm).resolve_left fun t => h t.1).1
  let f (p : P) : Bool × A :=
    if h : j ∈ p.val.1.val then (true, ⟨_,p.val.1.property,h⟩)
    else (false, ⟨_,p.val.2.property,hr p h⟩)
  have hinj : Function.Injective f := by
    intro p q he
    have hp := p.property.trans q.property.symm
    apply Subtype.ext
    by_cases h : j ∈ p.val.1.val <;> by_cases h' : j ∈ q.val.1.val <;>
      simp [f,h,h'] at he
    · rw [he] at hp
      exact Prod.ext (Subtype.ext he) (Subtype.ext (symmDiff_right_injective _ hp))
    · rw [he] at hp
      exact Prod.ext (Subtype.ext (symmDiff_left_injective _ hp)) (Subtype.ext he)
  simpa only [Fintype.card_prod,Fintype.card_bool,starSize] using
    Fintype.card_le_of_injective f hinj

theorem boundaryBound : BoundaryBound := by
  intro X _ D i hi W h0 h1
  let g (p : D × D) := p.1.val ∆ p.2.val
  calc
    _ = ∑ s : Set X, ∑ p : {p : D × D // g p = s}, W (g p.val) ^ 2 := by
      rw [Fintype.sum_fiberwise g (fun p => W (g p) ^ 2), Fintype.sum_prod_type]
    _ ≤ ∑ s : Set X, 2 * (starSize D i : ℝ) * W s ^ 2 := by
      apply sum_le_sum
      intro s _
      have hh : ∀ p : {p : D × D // g p = s}, W (g p.val) ^ 2 = W s ^ 2 :=
        fun p => by rw [p.property]
      simp_rw [hh, sum_const,card_univ,nsmul_eq_mul]
      by_cases hs : s = ∅
      · simp [hs,h0]
      obtain ⟨j,hj⟩ := Set.nonempty_iff_ne_empty.mpr hs
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (shifted_card D s j hj).trans (Nat.mul_le_mul_left 2 (hi j))
    _ = _ := by rw [← mul_sum,h1,mul_one]

end

section
variable {X : Type} [Fintype X]

def wal (x z : Set X) : ℝ := ∏ i, if i ∈ x ∧ i ∈ z then -1 else 1

theorem wal_comm (x z : Set X) : wal x z = wal z x := by
  simp only [wal, and_comm]

theorem wal_add (x y z : Set X) : wal (x ∆ y) z = wal x z * wal y z := by
  unfold wal
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> by_cases hz : i ∈ z <;>
    simp [Set.mem_symmDiff,hx,hy,hz]

theorem wal_add' (x y z : Set X) : wal x (y ∆ z) = wal x y * wal x z := by
  rw [wal_comm, wal_add, wal_comm y x, wal_comm z x]

theorem wal_sq (x z : Set X) : wal x z * wal x z = 1 := by
  rw [←wal_add]
  simp [wal]

theorem wal_bit {z : Set X} {i : X} (hi : i ∈ z) : wal {i} z = -1 := by
  calc
    wal {i} z = ∏ j, if j = i then (-1 : ℝ) else 1 := by
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i <;> simp [hj,hi]
    _ = -1 := by simp

def flipBit (i : X) : Set X ≃ Set X where
  toFun x := x ∆ {i}
  invFun x := x ∆ {i}
  left_inv _ := symmDiff_symmDiff_cancel_right _ _
  right_inv _ := symmDiff_symmDiff_cancel_right _ _

theorem wal_vanish {z : Set X} (hz : z ≠ ∅) : ∑ x, wal x z = 0 := by
  obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr hz
  have he := (flipBit i).sum_comp (fun x => wal x z)
  change ∑ x, wal (x ∆ {i}) z = _ at he
  simp only [wal_add,wal_bit hi,mul_neg_one,sum_neg_distrib] at he
  linarith

abbrev sizeR (X : Type) [Fintype X] : ℝ := Fintype.card (Set X)

theorem orthog (u v : Set X) :
    ∑ x, wal x u * wal x v = if u = v then sizeR X else 0 := by
  by_cases h : u = v
  · simp [h,wal_sq,sizeR]
  simp only [←wal_add',if_neg h]
  exact wal_vanish (mt Set.symmDiff_eq_empty.mp h)

def kernel (q : Set X → ℝ) (x : Set X) : ℝ :=
  (∑ z, q z * wal x z) / sizeR X

theorem recover (q : Set X → ℝ) (v : Set X) :
    ∑ x, kernel q x * wal x v = q v := by
  unfold kernel
  simp_rw [div_mul_eq_mul_div, sum_mul, mul_assoc, ←sum_div]
  rw [sum_comm]
  simp_rw [←mul_sum,orthog,mul_ite,mul_zero]
  rw [Fintype.sum_ite_eq' v (fun z => q z * sizeR X)]
  exact mul_div_cancel_right₀ _ (by unfold sizeR; positivity)

theorem unitKernel (q : Set X → ℝ) (hq : ∀ z, q z * q z = 1) :
    ∑ x, kernel q x ^ 2 = 1 := by
  simp_rw [sq]
  calc
    _ = (∑ x, ∑ z, q z * (kernel q x * wal x z)) / sizeR X := by
      rw [sum_div]
      apply sum_congr rfl
      intro x _
      unfold kernel
      rw [←mul_div_assoc, mul_sum]
      congr 1
      apply sum_congr rfl
      intro z _
      ring
    _ = 1 := by
      rw [sum_comm]
      simp_rw [←mul_sum,recover,hq]
      simp [sizeR]

end

section
variable {X : Type} [Fintype X]

/-- Give +1 to any superset of a member and −1 to a set disjoint
from a member. Complete antipodally using one fixed coordinate. -/
theorem choose_sign (A : Set (Set X)) (hA : A.Intersecting) (i : X) :
    ∃ q : Set X → ℝ, (∀ z, q z * q z = 1) ∧ (∀ z, q zᶜ = -q z) ∧
      ∀ a ∈ A, ∀ z, Disjoint a z → q z = -1 := by
  let p (z : Set X) := ∃ a ∈ A, a ⊆ z
  have h (z : Set X) (hz : p z) (hc : p zᶜ) : False := by
    obtain ⟨a,ha,haz⟩ := hz
    obtain ⟨b,hb,hbz⟩ := hc
    exact hA ha hb (Disjoint.mono haz hbz disjoint_compl_right)
  let q (z : Set X) : ℝ := if p z then 1 else if p zᶜ then -1 else if i ∈ z then 1 else -1
  refine ⟨q,?_,?_,?_⟩
  · intro z
    unfold q
    split_ifs <;> norm_num
  · intro z
    by_cases hz : p z
    · simp [q,hz,show ¬ p zᶜ from h z hz]
    by_cases hc : p zᶜ
    · simp [q,hz,hc]
    by_cases hi : i ∈ z <;> simp [q,hz,hc,hi]
  · intro a ha z hz
    have hc : p zᶜ := ⟨a,ha,Set.disjoint_left.mp hz⟩
    simp [q,hc,show ¬ p z from fun hh => h z hh hc]

theorem wal_compl (x z : Set X) : wal x zᶜ = wal x z * wal x Set.univ := by
  have hh : zᶜ = z ∆ Set.univ := by ext i; simp [Set.mem_symmDiff]
  rw [hh,wal_add']

/-- The reflection interchanges even and odd parity. -/
theorem flip_kernel (q : Set X → ℝ) (hq : ∀ z, q zᶜ = -q z) (x : Set X) :
    kernel q x = -(kernel q x * wal x Set.univ) := by
  let e : Set X ≃ Set X := ⟨Compl.compl,Compl.compl,compl_compl,compl_compl⟩
  have eq := e.sum_comp (fun z => q z * wal x z)
  change ∑ z, q zᶜ * wal x zᶜ = _ at eq
  simp only [hq,wal_compl,neg_mul,←mul_assoc,sum_neg_distrib,←sum_mul] at eq
  unfold kernel
  rw [div_mul_eq_mul_div, ←neg_div,eq]

theorem zero_kernel (q : Set X → ℝ) (hq : ∀ z, q zᶜ = -q z) :
    kernel q ∅ = 0 := by
  have h := flip_kernel q hq ∅
  have : wal (∅ : Set X) Set.univ = 1 := by simp [wal]
  rw [this,mul_one] at h
  linarith

end

section
variable {X : Type} [Fintype X]

/-- The indicator of a principal down-set has vanishing Walsh sums
at frequencies meeting its generator. -/
theorem flag_vanish (D : Set (Set X)) (hl : IsLowerSet D) (a : Set X) (ha : a ∈ D)
    (z : Set X) (hz : ¬Disjoint a z) :
    ∑ y : D, wal y z * flag D a y = 0 := by
  obtain ⟨i,hi,hiz⟩ := Set.not_disjoint_iff.mp hz
  let f (x : Set X) : ℝ := wal x z * (if x ⊆ a then 1 else 0)
  have hflip (x : Set X) : f (flipBit i x) = - f x := by
    have he : x ∆ {i} ⊆ a ↔ x ⊆ a := by
      constructor
      · intro hx j hj
        by_cases h : j = i
        · exact h.symm ▸ hi
        exact hx (Set.mem_symmDiff.mpr (.inl ⟨hj,by simpa using h⟩))
      · intro hx j hj
        rcases Set.mem_symmDiff.mp hj with h|h
        · exact hx h.1
        · exact (Set.mem_singleton_iff.mp h.1).symm ▸ hi
    change f (x ∆ {i}) = _
    by_cases hh : x ⊆ a <;> simp [f,wal_add,wal_bit hiz,he,hh]
  have hv : ∑ x, f x = 0 := by
    have h := (flipBit i).sum_comp f
    simp only [hflip,sum_neg_distrib] at h
    linarith
  have hout : ∑ x : {x : Set X // x ∉ D}, f x = 0 := by
    apply sum_eq_zero
    intro x _
    have hx : ¬ x.val ⊆ a := fun hh => x.property (hl hh ha)
    simp [f,hx]
  have hh := Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ D) f
  rw [hout,add_zero,hv] at hh
  exact hh

def reflection (D : Set (Set X)) (q : Set X → ℝ) : Matrix D D ℝ :=
  Matrix.of fun x y => kernel q (x.val ∆ y.val)

theorem reflection_apply (D : Set (Set X)) (q : Set X → ℝ) (f : D → ℝ) (x : D) :
    (reflection D q *ᵥ f) x =
      (∑ z, (q z * wal x z) * ∑ y : D, wal y z * f y) / sizeR X := by
  change ∑ y : D, kernel q (x.val ∆ y.val) * f y = _
  unfold kernel
  simp_rw [div_mul_eq_mul_div,←sum_div,sum_mul,wal_add]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro z _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  ring

theorem reflection_constant (D : Set (Set X)) (f : D → ℝ) :
    reflection D (fun _ => -1) *ᵥ f = -f := by
  funext x
  change ∑ y : D, kernel (fun _ => -1) (x.val ∆ y.val) * f y = -f x
  rw [sum_eq_single x]
  · simp [kernel,wal,sizeR]
  · intro y _ h
    have hne : x.val ∆ y.val ≠ ∅ := mt Set.symmDiff_eq_empty.mp
      (fun he => h (Subtype.ext he.symm))
    have hv : ∑ z, wal (x.val ∆ y.val) z = 0 := by
      simp_rw [wal_comm (x.val ∆ y.val)]
      exact wal_vanish hne
    simp [kernel,hv]
  · simp

theorem negative_flag (D : Set (Set X)) (hl : IsLowerSet D) (a : Set X) (ha : a ∈ D)
    (q : Set X → ℝ) (hq : ∀ z, Disjoint a z → q z = -1) :
    reflection D q *ᵥ flag D a = -flag D a := by
  rw [← reflection_constant]
  funext x
  rw [reflection_apply,reflection_apply]
  congr 1
  apply sum_congr rfl
  intro z _
  by_cases h : Disjoint a z
  · rw [hq z h]
  · simp [flag_vanish D hl a ha z h]

end

section
variable {X : Type} [Fintype X]

theorem positive_twist (D : Set (Set X)) (q : Set X → ℝ) (hq : ∀ z, q zᶜ = -q z)
    (f : D → ℝ) (hf : reflection D q *ᵥ f = -f) :
    reflection D q *ᵥ (fun x : D => wal x.val Set.univ * f x) = (fun x : D => wal x.val Set.univ * f x) := by
  funext x
  calc
    _ = -(wal x.val Set.univ * (reflection D q *ᵥ f) x) := by
      change ∑ y : D, reflection D q x y * (wal y.val Set.univ * f y) =
        -(wal x.val Set.univ * ∑ y : D, reflection D q x y * f y)
      rw [mul_sum,←sum_neg_distrib]
      apply sum_congr rfl
      intro y _
      have he := flip_kernel q hq (x.val ∆ y.val)
      rw [wal_add] at he
      change kernel q (x.val ∆ y.val) * (wal y.val Set.univ * f y) =
        -(wal x.val Set.univ * (kernel q (x.val ∆ y.val) * f y))
      linear_combination wal y.val Set.univ * f y * he -
        kernel q (x.val ∆ y.val) * wal x.val Set.univ * f y * wal_sq y.val Set.univ
    _ = _ := by simp [hf]

theorem answer (en : EnergyBound) (bd : BoundaryBound) (li : PairedIndependent) :
    ∀ {X : Type} [Nonempty X] [Fintype X],
    ∀ (F : Set (Set X)), IsLowerSet F →
      ∃ x : X, ∀ᵉ (F' ⊆ F),
        F'.Intersecting →
          (Cardinal.mk F' ≤ Cardinal.mk { A : Set X | A ∈ F ∧ x ∈ A }) := by
  intro X _ _ D hl
  obtain ⟨i,_,hi⟩ := exists_max_image univ (starSize D) univ_nonempty
  refine ⟨i,?_⟩
  intro A hAD hA
  obtain ⟨q,hunit,hopp,hfree⟩ := choose_sign A hA i
  let T := reflection D q
  let d (x : D) := wal x.val Set.univ
  have hs : Tᵀ = T := by
    ext x y
    change kernel q (y.val ∆ x.val) = kernel q (x.val ∆ y.val)
    rw [symmDiff_comm]
  have hneg (a : A) : T *ᵥ flag D a = -(flag D a) :=
    negative_flag D hl _ (hAD a.property) q (hfree _ a.property)
  have hpos (a : A) : T *ᵥ (fun x => d x * flag D a x) = (fun x => d x * flag D a x) :=
    positive_twist D q hopp _ (hneg a)
  have hd (x : D) : d x ≠ 0 := by
    intro he
    have := wal_sq x.val Set.univ
    change d x * d x = 1 at this
    simp [he] at this
  have lin := li D A hAD T d hd hneg hpos
  have bound := en T hs _ lin (by
    rintro ⟨b,a⟩
    cases b
    · change T *ᵥ (T *ᵥ flag D a) = flag D a
      rw [hneg a,Matrix.mulVec_neg,hneg a,neg_neg]
    · change T *ᵥ (T *ᵥ (fun x => d x * flag D a x)) = _
      rw [hpos a,hpos a]; rfl)
  have bound' := bd D i (fun j => hi j (mem_univ _)) (kernel q)
    (zero_kernel q hopp) (unitKernel q hunit)
  have h := bound.trans bound'
  rw [Fintype.card_prod,Fintype.card_bool] at h
  rw [Cardinal.mk_fintype,Cardinal.mk_fintype]
  change (Fintype.card A : Cardinal) ≤ ↑(starSize D i)
  norm_cast at h ⊢
  omega

end

end
end OpenProblemsAttempt


open Erdos701
open Cardinal

namespace OpenProblemsAttempt

theorem solution : ∀ {X : Type} [Nonempty X] [Fintype X],
    ∀ (F : Set (Set X)), IsLowerSet F →
      ∃ x : X, ∀ᵉ (F' ⊆ F),
        F'.Intersecting →
          (#F' ≤ #{ A : Set X | A ∈ F ∧ x ∈ A }) := by
  exact answer energyBound boundaryBound pairedIndependent

end OpenProblemsAttempt
