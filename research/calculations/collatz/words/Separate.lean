import Scale

/-!
# Coefficients whose translations are separated at the prime two

All monomials obey one triple of upper bounds. By balance, this
also controls the spread of their weights at any one place.
-/
noncomputable section
namespace Vocabulary
open Finset MvPolynomial
open scoped Classical

variable {ι σ K : Type} [Field K] [Algebra ℚ K] {g : Scale K}
  {φ : Poly σ →ₐ[ℚ] K} {w : Place → Weight σ} {P : ι → Poly σ}
  {W : Place → ℝ} {i j : ι} {d : ι → Expn σ} {c : ι → ℚ} {e : Expn σ}

def translate (P : ι → Poly σ) (d : ι → Expn σ) (c : ι → ℚ) (i : ι) :=
  P i * monomial (d i) (c i)⁻¹

lemma translate_support (he : e ∈ (translate P d c i).support) :
    ∃ f ∈ (P i).support, e = f + d i := by
  obtain ⟨f,hf,b,hb,he⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ he)
  have hb' : b = d i := by
    by_contra h
    simp [coeff_monomial] at hb
    exact h hb.1.symm
  exact ⟨f,hf,he.symm.trans (by rw [hb'])⟩

lemma support_spread (a : UnitMap g φ w)
    (hw : ∀ v i d, d ∈ (P i).support → w v d ≤ W v)
    (hi : e ∈ (translate P d c i).support) (hj : e ∈ (translate P d c j).support) :
    |w 1 (d i) - w 1 (d j)| ≤ ∑ v, W v := by
  obtain ⟨f,hf,hfe⟩ := translate_support hi
  obtain ⟨l,hl,hle⟩ := translate_support hj
  have h := congrArg (w 1) (hfe.symm.trans hle)
  rw [map_add,map_add] at h
  have h1 := a.balance f
  have h2 := a.balance l
  rw [Fin.sum_univ_three] at h1 h2 ⊢
  rw [abs_le]
  constructor
  · linarith only [h,h2,hw 1 i f hf,hw 0 j l hl,hw 2 j l hl]
  · linarith only [h,h1,hw 1 j l hl,hw 0 i f hf,hw 2 i f hf]

variable [Fintype ι]

lemma survive_sum (a : UnitMap g φ w)
    (hw : ∀ v i d, d ∈ (P i).support → w v d ≤ W v)
    (hgap : ∀ i j, i ≠ j → ∑ v, W v < |w 1 (d i) - w 1 (d j)|)
    (hi : e ∈ (translate P d c i).support) :
    e ∈ (∑ j, translate P d c j).support := by
  rw [mem_support_iff,coeff_sum,sum_eq_single_of_mem i (mem_univ _)]
  · exact mem_support_iff.mp hi
  intro j _ hj
  by_contra h
  exact (hgap i j hj.symm).not_ge (support_spread a hw hi (mem_support_iff.mpr h))

lemma translate_eval (φ : Poly σ →ₐ[ℚ] K)
    (P : ι → Poly σ) (x z : ι → K) (E : Expn σ)
    (hc : ∀ i, c i ≠ 0)
    (h : ∀ i, mv φ (d i) * z i = algebraMap ℚ K (c i) * mv φ E * x i)
    (he : evaluate φ x P = 0) : evaluate φ z (translate P d c) = 0 := by
  have hl (i : ι) : φ (translate P d c i) * z i = φ (P i) * x i * mv φ E := by
    rw [translate,map_mul,mon_eval,Algebra.smul_def,map_inv₀,mul_assoc,mul_assoc,h]
    have hn : algebraMap ℚ K (c i) ≠ 0 := by simpa using (algebraMap ℚ K).injective.ne (hc i)
    field_simp
  rw [evaluate]
  simp only [hl,← sum_mul]
  change evaluate φ x P * mv φ E = 0
  rw [he,zero_mul]

end Vocabulary
