import TopTerm

/-!
# Relative linear dependence over a polynomial ring

All polynomial coefficients are rational. We evaluate polynomials
in a larger field and view the products as vectors over the rationals.
-/
noncomputable section
namespace Vocabulary
open MvPolynomial Finset
open scoped Classical

variable {σ ι K : Type} [Field K] [Algebra ℚ K]

def mv (φ : Poly σ →ₐ[ℚ] K) (d : Expn σ) := φ (monomial d 1)

lemma mon_eval (φ : Poly σ →ₐ[ℚ] K) (d : Expn σ) (a : ℚ) :
    φ (monomial d a) = a • mv φ d := by
  rw [mv,← map_smul]
  have he : a • (monomial d (1:ℚ)) = monomial d a := by
    rw [← map_smul]
    simp
  rw [he]

@[simp] lemma mv_add (φ : Poly σ →ₐ[ℚ] K) (d e : Expn σ) :
    mv φ (d+e) = mv φ d * mv φ e := by
  rw [mv,mv,mv,← map_mul,monomial_mul,one_mul]

@[simp] lemma mv_zero (φ : Poly σ →ₐ[ℚ] K) : mv φ 0 = 1 := by
  simp [mv]

def atom (φ : Poly σ →ₐ[ℚ] K) (u : ι → K) (z : ι × Expn σ) : K := mv φ z.2 * u z.1

def selected (φ : Poly σ →ₐ[ℚ] K) (u : ι → K) (D : Finset (ι × Expn σ)) (z : D) :=
  atom φ u z.val

def combine (D : Finset (ι × Expn σ)) (g : D → ℚ) (i : ι) : Poly σ :=
  ∑ z : D, if z.val.1 = i then monomial z.val.2 (g z) else 0

variable {D : Finset (ι × Expn σ)} {g : D → ℚ}

lemma combine_support (i : ι) {d : Expn σ} (h : d ∈ (combine D g i).support) :
    (i,d) ∈ D := by
  by_contra he
  apply mem_support_iff.mp h
  rw [combine,coeff_sum]
  apply sum_eq_zero
  intro z _
  by_cases hi : z.val.1 = i
  · have hd : z.val.2 ≠ d := by
      intro hd
      exact he ((show z.val = (i,d) from Prod.ext hi hd) ▸ z.property)
    simp [hi,coeff_monomial,hd]
  simp [hi]

lemma combine_coeff (D : Finset (ι × Expn σ)) (g : D → ℚ) (z : D) :
    (combine D g z.val.1).coeff z.val.2 = g z := by
  rw [combine,coeff_sum,sum_eq_single_of_mem z (mem_univ _)]
  · simp
  intro y _ hy
  by_cases hi : y.val.1 = z.val.1
  · have hd : y.val.2 ≠ z.val.2 := fun e => hy (Subtype.ext (Prod.ext hi e))
    simp [hi,coeff_monomial,hd]
  simp [hi]

variable [Fintype ι]

def evaluate (φ : Poly σ →ₐ[ℚ] K) (u : ι → K) (P : ι → Poly σ) :=
  ∑ i, φ (P i) * u i

def Principal (φ : Poly σ →ₐ[ℚ] K) (u : ι → K) (P : ι → Poly σ) : Prop :=
  (∃ i, P i ≠ 0) ∧ evaluate φ u P = 0 ∧
    ∀ Q, evaluate φ u Q = 0 → ∃ F, ∀ i, Q i = P i * F

lemma eval_combine (φ : Poly σ →ₐ[ℚ] K) (u : ι → K)
    (D : Finset (ι × Expn σ)) (g : D → ℚ) :
    evaluate φ u (combine D g) = ∑ z : D, g z • selected φ u D z := by
  simp only [evaluate,combine,map_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp [apply_ite (fun p => φ p),ite_mul,selected,atom,mon_eval]

lemma eval_shift (φ : Poly σ →ₐ[ℚ] K) (u : ι → K) (P : ι → Poly σ) (e : Expn σ) :
    (∑ i, ∑ d ∈ (P i).support, (P i).coeff d • atom φ u (i,d+e)) =
      evaluate φ u P * mv φ e := by
  rw [evaluate,sum_mul]
  apply sum_congr rfl
  intro i _
  have he : φ (P i) = ∑ d ∈ (P i).support, φ (monomial d ((P i).coeff d)) := by
    rw [← map_sum,← as_sum]
  rw [he,sum_mul,sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [mon_eval,atom]
  simp only [mv_add,smul_mul_assoc,mul_right_comm]

end Vocabulary
