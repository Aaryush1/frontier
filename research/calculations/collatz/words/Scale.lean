import EvaluateWords

/-!
# Growth rates at three places

The three rates are logarithmic, normalized by the same parameter.
The last condition is the subspace theorem for three bases of one
rational subspace. The bases may be selected from any common family.
-/
noncomputable section
namespace Vocabulary
open MvPolynomial Finset
open scoped Classical

abbrev Place := Fin 3

structure Scale (K : Type) [Field K] [Algebra ℚ K] where
  ring : Subalgebra ℚ K
  rate : Place → K → ℝ
  const : ∀ v c, rate v (algebraMap ℚ K c) = 0
  mul : ∀ v, ∀ x ∈ ring, ∀ y ∈ ring, x ≠ 0 → y ≠ 0 →
    rate v (x*y) = rate v x + rate v y
  add : ∀ v, ∀ x ∈ ring, ∀ y ∈ ring, x ≠ 0 → y ≠ 0 → x+y ≠ 0 →
    rate v (x+y) ≤ max (rate v x) (rate v y)
  total : ∀ x ∈ ring, x ≠ 0 → 0 ≤ ∑ v, rate v x
  bases : ∀ (δ : Type) (x : δ → K) (D : Place → Finset δ),
    (∀ v, ∀ i ∈ D v, x i ∈ ring) →
    (∀ v, LinearIndependent ℚ (fun i : D v => x i.val)) →
    (∀ v, Submodule.span ℚ (Set.range fun i : D v => x i.val) =
      Submodule.span ℚ (Set.range fun i : D 0 => x i.val)) →
      0 ≤ ∑ v, ∑ i ∈ D v, rate v (x i)

variable {σ K : Type} [Field K] [Algebra ℚ K] {g : Scale K}
  {φ : Poly σ →ₐ[ℚ] K} {w : Place → Weight σ}

structure UnitMap (g : Scale K) (φ : Poly σ →ₐ[ℚ] K) (w : Place → Weight σ) : Prop where
  inj : Function.Injective φ
  mem : ∀ d, mv φ d ∈ g.ring
  rates : ∀ v d, g.rate v (mv φ d) = w v d
  balance : ∀ d, ∑ v, w v d = 0

lemma UnitMap.nz (a : UnitMap g φ w) (d : Expn σ) : mv φ d ≠ 0 := by
  intro h
  have e : monomial d (1:ℚ) = 0 := a.inj (h.trans (map_zero φ).symm)
  simp at e

def AtMost (g : Scale K) (v : Place) (M : ℝ) (x : K) :=
  x ∈ g.ring ∧ (x = 0 ∨ g.rate v x ≤ M)

variable {v : Place} {M : ℝ} {x y : K}

lemma AtMost.sum_two (hx : AtMost g v M x) (hy : AtMost g v M y) :
    AtMost g v M (x+y) := by
  by_cases h : x = 0
  · simpa only [h,zero_add] using hy
  by_cases h' : y = 0
  · simpa only [h',add_zero] using hx
  refine ⟨g.ring.add_mem hx.1 hy.1,?_⟩
  exact or_iff_not_imp_left.mpr fun hh => (g.add v x hx.1 y hy.1 h h' hh).trans
    (max_le (hx.2.resolve_left h) (hy.2.resolve_left h'))

lemma AtMost.sum {δ : Type} {s : Finset δ} {f : δ → K}
    (h : ∀ i ∈ s, AtMost g v M (f i)) : AtMost g v M (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact ⟨g.ring.zero_mem,.inl rfl⟩
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).sum_two (ih fun j hj => h _ (mem_insert_of_mem hj))

lemma UnitMap.rate_le (a : UnitMap g φ w) (v : Place) {P : Poly σ}
    (h : ∀ d ∈ P.support, w v d ≤ M) : AtMost g v M (φ P) := by
  have he : φ P = ∑ d ∈ P.support, φ (monomial d (P.coeff d)) :=
    by rw [← map_sum,← as_sum]
  rw [he]
  apply AtMost.sum
  intro d hd
  rw [mon_eval,Algebra.smul_def]
  have hc := g.ring.algebraMap_mem (P.coeff d)
  refine ⟨g.ring.mul_mem hc (a.mem d),.inr ?_⟩
  rw [g.mul _ _ hc _ (a.mem d) (by simpa using (algebraMap ℚ K).injective.ne (mem_support_iff.mp hd)) (a.nz d),
    g.const,zero_add,a.rates]
  exact h d hd

lemma UnitMap.eval_mem (a : UnitMap g φ w) (P : Poly σ) : φ P ∈ g.ring := by
  rw [show φ P = ∑ d ∈ P.support, φ (monomial d (P.coeff d))
    by rw [← map_sum,← as_sum]]
  exact g.ring.sum_mem fun d _ => by
    rw [mon_eval,Algebra.smul_def]
    exact g.ring.mul_mem (g.ring.algebraMap_mem _) (a.mem _)

end Vocabulary
