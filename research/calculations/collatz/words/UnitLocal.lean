import PureRate

/-!
# A lower bound from one strictly contracting place

For a Laurent polynomial x in independent moving units, strict contraction
at place 1 separates all positive powers of x from a nonzero rational
constant. The constant monomial survives at every place. Thus P(x)
cannot have a negative rate at any place when P(0) is nonzero.
-/
namespace Vocabulary.DigitOverlap
open MvPolynomial
noncomputable section

variable {σ K : Type} [Field K] [Algebra ℚ K]
  {g : Scale K} {φ : Poly σ →ₐ[ℚ] K} {w : Place → Weight σ}

/-- A ratio of a polynomial to a single monomial. -/
def Laurent (φ : Poly σ →ₐ[ℚ] K) (x : K) : Prop :=
  ∃ (e : Expn σ) (F : Poly σ), φ F = mv φ e * x

private lemma base (g : Scale K) (φ : Poly σ →ₐ[ℚ] K) (c : ℚ) :
    AtMost g 1 0 (algebraMap ℚ K c) ∧ Laurent φ (algebraMap ℚ K c) :=
  ⟨⟨g.ring.algebraMap_mem _,.inr (g.const _ _).le⟩,
    0,algebraMap ℚ _ c,by rw [mv_zero,one_mul,AlgHom.commutes]⟩

def localUnits (g : Scale K) (φ : Poly σ →ₐ[ℚ] K) : Subalgebra ℚ K where
  carrier := {x | AtMost g 1 0 x ∧ Laurent φ x}
  mul_mem' := by
    rintro x y ⟨hx,e,F,hF⟩ ⟨hy,d,G,hG⟩
    refine ⟨⟨g.ring.mul_mem hx.1 hy.1,or_iff_not_imp_left.mpr ?_⟩, e+d,F*G,?_⟩
    · intro h
      have ha := left_ne_zero_of_mul h
      have hb := right_ne_zero_of_mul h
      rw [g.mul _ _ hx.1 _ hy.1 ha hb]
      exact add_nonpos (hx.2.resolve_left ha) (hy.2.resolve_left hb)
    · rw [map_mul,mv_add,hF,hG]
      ring
  add_mem' := by
    rintro x y ⟨hx,e,F,hF⟩ ⟨hy,d,G,hG⟩
    refine ⟨hx.sum_two hy,e+d,monomial d 1 * F + monomial e 1 * G,?_⟩
    rw [map_add,map_mul,map_mul,hF,hG,mv_add]
    unfold mv
    ring
  algebraMap_mem' := base g φ
  zero_mem' := by simpa using base g φ 0
  one_mem' := by simpa using base g φ 1

lemma poly_mem {A : Subalgebra ℚ K} {x : K} (h : x ∈ A) (P : Polynomial ℚ) :
    Polynomial.aeval x P ∈ A :=
  Algebra.adjoin_le (Set.singleton_subset_iff.mpr h) (Polynomial.aeval_mem_adjoin_singleton _ x)

variable [Fintype σ] [LinearOrder σ]

lemma survive (U : UnitMap g φ w) {B : K}
    (h : B ∈ localUnits g φ) (hb : B = 0 ∨ g.rate 1 B < 0)
    {c : ℚ} (hc : c ≠ 0) (v : Place) :
    B + algebraMap ℚ K c ≠ 0 ∧ 0 ≤ g.rate v (B + algebraMap ℚ K c) := by
  rcases hb with hb|hb
  · rw [hb,zero_add,g.const]
    exact ⟨by simpa using (algebraMap ℚ K).injective.ne hc,le_rfl⟩
  have hn : B ≠ 0 := by
    intro hz
    have h0 : g.rate 1 (0:K) = 0 := by simpa using g.const 1 0
    exact hb.ne (hz ▸ h0)
  obtain ⟨hB,e,F,hF⟩ := h
  have he : coeff e F = 0 := by
    by_contra he
    have hl := U.rate_ge 1 (mem_support_iff.mpr he)
    rw [hF,g.mul _ _ (U.mem _) _ hB.1 (U.nz _) hn,U.rates] at hl
    linarith only [hb,hl]
  have hs : e ∈ (F + monomial e c).support := by
    rw [mem_support_iff,coeff_add,he,zero_add,coeff_monomial]
    simpa using hc
  have hp : φ (F + monomial e c) = mv φ e * (B + algebraMap ℚ K c) := by
    rw [map_add,hF,mon_eval,Algebra.smul_def]
    ring
  have hy : B + algebraMap ℚ K c ≠ 0 := by
    intro hzero
    rw [hzero,mul_zero] at hp
    have hh := U.inj (hp.trans (map_zero _).symm)
    simp [hh] at hs
  have hl := U.rate_ge v hs
  rw [hp,g.mul _ _ (U.mem _) _ (g.ring.add_mem hB.1 (g.ring.algebraMap_mem _))
    (U.nz _) hy,U.rates] at hl
  exact ⟨hy,by linarith only [hl]⟩

theorem poly_nonneg (U : UnitMap g φ w) {x : K} (h : Laurent φ x)
    (hm : x ∈ g.ring) (hs : g.rate 1 x < 0)
    {P : Polynomial ℚ} (hp : P.coeff 0 ≠ 0) (v : Place) :
    Polynomial.aeval x P ≠ 0 ∧ 0 ≤ g.rate v (Polynomial.aeval x P) := by
  have hx : x ∈ localUnits g φ := ⟨⟨hm,.inr hs.le⟩,h⟩
  have hq := poly_mem hx P.divX
  have hr : x * Polynomial.aeval x P.divX = 0 ∨ g.rate 1 (x * Polynomial.aeval x P.divX) < 0 := by
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have hQ : AtMost g 1 0 (Polynomial.aeval x P.divX) := hq.1
    have hne := right_ne_zero_of_mul hn
    rw [g.mul _ _ hm _ hQ.1 (left_ne_zero_of_mul hn) hne]
    exact add_neg_of_neg_of_nonpos hs (hQ.2.resolve_left hne)
  have hu := survive U ((localUnits g φ).mul_mem hx hq) hr hp v
  have he := congrArg (Polynomial.aeval x) P.X_mul_divX_add
  rw [map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C] at he
  rwa [he] at hu

end
end Vocabulary.DigitOverlap
