import MonomialBox
import EvaluateWords

/-!
# A basis adapted to each local weight

For each allowed shift, drop the shifted leading term. Independence
uses the principal kernel and the product rule for a leading term.
Spanning uses the least missing term and a triangular elimination.
-/
noncomputable section
namespace Vocabulary
open MvPolynomial Finset
open scoped Classical

variable {σ ι K : Type} [Fintype σ] [Fintype ι] [LinearOrder σ]
  [Field K] [Algebra ℚ K] {φ : Poly σ →ₐ[ℚ] K} {u : ι → K} {P : ι → Poly σ}
  {d : Expn σ} {i : ι} {w : Weight σ}

lemma independent_keep (p : Principal φ u P) (h : TopTerm w (P i) d) (n : ℕ) :
    LinearIndependent ℚ (selected φ u (keep P n i d)) := by
  rw [Fintype.linearIndependent_iff]
  intro g he
  rw [← eval_combine] at he
  obtain ⟨F,hF⟩ := p.2.2 _ he
  have hs (j : ι) {e : Expn σ} (he : e ∈ (P j * F).support) : (j,e) ∈ keep P n i d := by
    rw [← hF] at he
    exact combine_support _ he
  have hf : F = 0 := by
    by_contra hf
    obtain ⟨e,ht⟩ := top_exists w hf
    have hfit : ∀ j, (P j * F).support ⊆ outer σ n :=
      fun j _ hex => (mem_product.mp (mem_keep.mp (hs j hex)).1).2
    have hm := factor_fits p.1 hfit ht.mem
    exact (mem_keep.mp (hs i (h.product ht))).2 (mem_map.mpr ⟨e,hm,rfl⟩)
  intro z
  rw [← combine_coeff _ g z,hF,hf,mul_zero,coeff_zero]

private lemma single_mem {δ : Type} [DecidableEq δ] (U : Submodule ℚ K)
    {s : Finset δ} {x : δ} (hx : x ∈ s) {f : δ → K}
    (he : ∑ i ∈ s, f i ∈ U) (hs : ∀ i ∈ s, i ≠ x → f i ∈ U) : f x ∈ U := by
  have ht : ∑ i ∈ s.erase x, f i ∈ U :=
    U.sum_mem fun i hi => hs i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  rw [← add_sum_erase _ _ hx] at he
  simpa using U.sub_mem he ht

lemma span_keep (p : Principal φ u P) (h : TopTerm w (P i) d) (n : ℕ) :
    Submodule.span ℚ (Set.range (selected φ u (keep P n i d))) =
      Submodule.span ℚ (Set.range (selected φ u (world ι σ n))) := by
  let U := Submodule.span ℚ (Set.range (selected φ u (keep P n i d)))
  have base {z : ι × Expn σ} (hz : z ∈ keep P n i d) : atom φ u z ∈ U :=
    Submodule.subset_span ⟨⟨z,hz⟩,rfl⟩
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨z.val,(mem_keep.mp z.property).1⟩,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  by_contra hn
  let B := (world ι σ n).filter fun x => atom φ u x ∉ U
  have he : B.Nonempty := ⟨z.val,mem_filter.mpr ⟨z.property,hn⟩⟩
  obtain ⟨⟨j,a⟩,ha,hm⟩ := exists_min_image B (fun x => key w x.2) he
  obtain ⟨hw,hx⟩ := mem_filter.mp ha
  have deleted_of {b : ι × Expn σ} (hb : b ∈ world ι σ n) (hv : atom φ u b ∉ U) :
      b ∈ deleted P n i d := by
    by_contra ht
    exact hv (base (mem_keep.mpr ⟨hb,ht⟩))
  obtain ⟨e,he,eq⟩ := mem_map.mp (deleted_of hw hx)
  change (i,d+e) = (j,a) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  apply hx
  have hsum : ∑ l, ∑ m ∈ (P l).support, (P l).coeff m • atom φ u (l,m+e) ∈ U := by
    rw [eval_shift,p.2.1,zero_mul]
    exact U.zero_mem
  have row : ∑ m ∈ (P i).support, (P i).coeff m • atom φ u (i,m+e) ∈ U := by
    apply single_mem U (mem_univ i) hsum
    intro l _ hl
    apply U.sum_mem
    intro m hm'
    apply U.smul_mem
    by_contra hv
    obtain ⟨_,_,ez⟩ := mem_map.mp
      (deleted_of (mem_product.mpr ⟨mem_univ l,shifted hm' he⟩) hv)
    exact hl (congrArg Prod.fst ez.symm)
  apply (U.smul_mem_iff (mem_support_iff.mp h.mem)).mp
  apply single_mem U h.mem row
  intro m hm' hne
  apply U.smul_mem
  by_contra hv
  have hb : (i,m+e) ∈ B :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,shifted hm' he⟩,hv⟩
  have hl : key w (d+e) ≤ key w (m+e) := hm _ hb
  rw [key_add,key_add] at hl
  exact hne (key_inj w (le_antisymm (h.bound _ hm') (le_of_add_le_add_right hl)))

end Vocabulary
