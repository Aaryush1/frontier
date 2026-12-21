import Scale

/-!
# Balanced monomial weights from units

Whenever the variable values and their inverses belong to the scale's
ring, so do all monomials and their inverses. Applying the total rate
inequality to both gives exact balance.
-/
noncomputable section
namespace Vocabulary
open Finset MvPolynomial

variable {σ K : Type} [Field K] [Algebra ℚ K]

lemma Scale.unit_balance (g : Scale K) {x : K} (hx : x ∈ g.ring)
    (hi : x⁻¹ ∈ g.ring) (hn : x ≠ 0) :
    ∑ v, g.rate v x = 0 := by
  have h : (∑ v, g.rate v x) + (∑ v, g.rate v x⁻¹) = 0 := by
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro v _
    rw [← g.mul v x hx x⁻¹ hi hn (inv_ne_zero hn),mul_inv_cancel₀ hn]
    simpa using g.const v 1
  linarith [g.total _ hx hn,g.total _ hi (inv_ne_zero hn)]

lemma unit_map_aeval (g : Scale K) (x : σ → K)
    (hinj : Function.Injective (aeval x : Poly σ →ₐ[ℚ] K))
    (hx : ∀ j, x j ∈ g.ring) (hi : ∀ j, (x j)⁻¹ ∈ g.ring) :
    ∃ w : Place → Weight σ, UnitMap g (aeval x) w := by
  let φ : Poly σ →ₐ[ℚ] K := aeval x
  have he (d : Expn σ) : mv φ d = ∏ j ∈ d.support, x j ^ (d j) := by
    rw [mv,show φ = aeval x from rfl,aeval_monomial,map_one,one_mul]
    rfl
  have hm (d : Expn σ) : mv φ d ∈ g.ring := by
    rw [he]
    exact g.ring.prod_mem fun j _ => g.ring.pow_mem (hx j) _
  have hmi (d : Expn σ) : (mv φ d)⁻¹ ∈ g.ring := by
    rw [he,← prod_inv_distrib]
    apply g.ring.prod_mem
    intro j _
    rw [← inv_pow]
    exact g.ring.pow_mem (hi j) _
  have hn (d : Expn σ) : mv φ d ≠ 0 := by
    intro h
    have hh : monomial d (1:ℚ) = 0 := hinj (h.trans (map_zero φ).symm)
    simp at hh
  let w : Place → Weight σ := fun v => {
    toFun := fun d => g.rate v (mv φ d)
    map_zero' := by rw [mv_zero]; simpa using g.const v 1
    map_add' := fun d e => by
      rw [mv_add,g.mul v _ (hm d) _ (hm e) (hn d) (hn e)]
  }
  exact ⟨w,hinj,hm,fun _ _ => rfl,fun d => g.unit_balance (hm d) (hmi d) (hn d)⟩

lemma UnitMap.shift_rates {g : Scale K} {φ : Poly σ →ₐ[ℚ] K} {w : Place → Weight σ}
    (h : UnitMap g φ w) {e d : Expn σ} {x : K} {c : ℚ} (hx : x ∈ g.ring) (hc : c ≠ 0)
    (he : mv φ e * x = algebraMap ℚ K c * mv φ d) (v : Place) :
    w v d = w v e + g.rate v x := by
  have hc' : algebraMap ℚ K c ≠ 0 := by simpa using (algebraMap ℚ K).injective.ne hc
  have hn : x ≠ 0 := right_ne_zero_of_mul
    (show mv φ e * x ≠ 0 by rw [he]; exact mul_ne_zero hc' (h.nz d))
  have hv := congrArg (g.rate v) he
  rw [g.mul v _ (h.mem e) _ hx (h.nz e) hn,
    g.mul v _ (g.ring.algebraMap_mem c) _ (h.mem d) hc' (h.nz d),
    g.const,zero_add,h.rates,h.rates] at hv
  exact hv.symm

end Vocabulary
