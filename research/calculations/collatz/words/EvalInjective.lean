import UnitIndependent
import PowerWords

/-!
# Injective evaluation at multiplicatively independent moving units

The support of a nonzero polynomial is finite. Its distinct exponent
vectors give a finite family of moving units with no constant ratios.
Their linear independence rules out a vanishing evaluation.
-/

namespace Vocabulary
open Finset Filter MvPolynomial
open scoped Classical
noncomputable section

variable {σ : Type}

/-- A product of powers of moving units is again a moving unit. -/
lemma unit_product (y : σ → ℕ → ℚ)
    (hu : ∀ j n, ∃ a b : ℤ, y j n = (2:ℚ)^a * 3^b)
    (e : σ →₀ ℕ) (n : ℕ) :
    ∃ a b : ℤ, (e.prod fun j t ↦ y j n ^ t) = (2:ℚ)^a * 3^b := by
  suffices H : ∀ s : Finset σ, ∃ a b : ℤ, (∏ j ∈ s, y j n ^ e j) = (2:ℚ)^a * 3^b from
    H e.support
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨a,b,h⟩ := ih
    obtain ⟨u,v,hy⟩ := hu j n
    refine ⟨u*(e j:ℤ)+a,v*(e j:ℤ)+b,?_⟩
    rw [prod_insert hj,h,hy,mul_pow,zpow_add₀ (by norm_num : (2:ℚ)≠0),
      zpow_add₀ (by norm_num : (3:ℚ)≠0),zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
    ring

lemma aeval_germ_monomial (y : σ → ℕ → ℚ) (e : σ →₀ ℕ) (c : ℚ) :
    aeval (fun j ↦ (↑(y j) : Germ (hyperfilter ℕ : Filter ℕ) ℚ)) (monomial e c) =
      c • (↑(fun n ↦ e.prod fun j t ↦ y j n ^ t) : Germ (hyperfilter ℕ : Filter ℕ) ℚ) := by
  have he : (fun n ↦ e.prod fun j t ↦ y j n ^ t) = ∏ j ∈ e.support, (y j) ^ e j := by
    funext n
    simp only [Finsupp.prod,Finset.prod_apply,Pi.pow_apply]
  let U := (hyperfilter ℕ : Filter ℕ)
  let ρ : ℚ →+* Germ U ℚ := (Germ.coeRingHom U).comp (Pi.constRingHom ℕ ℚ)
  have hρ : algebraMap ℚ (Germ U ℚ) = ρ := Subsingleton.elim _ _
  rw [aeval_monomial,he,hρ]
  change _ = ρ c * Germ.coeMulHom U (∏ j ∈ e.support, (y j) ^ e j)
  rw [map_prod]
  rfl

/-- The proof requires only that each value is a rational unit generated
by 2 and 3 and no two distinct monomials have a constant ratio. -/
theorem eval_injective_of_units (y : σ → ℕ → ℚ)
    (hu : ∀ j n, ∃ a b : ℤ, y j n = (2:ℚ)^a * 3^b)
    (hr : ∀ e f : σ →₀ ℕ, e ≠ f → ∀ c : ℚ, ¬(∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      (e.prod fun j t ↦ y j n ^ t) = c * (f.prod fun j t ↦ y j n ^ t))) :
    Function.Injective (aeval (fun j => (↑(y j) : Germ (hyperfilter ℕ : Filter ℕ) ℚ)) :
      MvPolynomial σ ℚ →ₐ[ℚ] _) := by
  let U := (hyperfilter ℕ : Filter ℕ)
  let Y := fun j ↦ (↑(y j) : Germ U ℚ)
  suffices hz : ∀ p : MvPolynomial σ ℚ, aeval Y p = 0 → p=0 by
    intro p q hpq
    exact sub_eq_zero.mp (hz (p-q) (by rw [map_sub];exact sub_eq_zero.mpr hpq))
  intro p hp
  let X := fun (e : σ →₀ ℕ) (n : ℕ) ↦ e.prod fun j t ↦ y j n ^ t
  have hlin := unit_independent (fun i : p.support ↦ X i.val)
    (fun i n ↦ unit_product y hu i.val n)
    (fun i j hij ↦ hr i.val j.val (fun h ↦ hij (Subtype.ext h)))
  have hsum : (∑ i : p.support, p.coeff i.val • (↑(X i.val) : Germ U ℚ)) = 0 := by
    rw [sum_coe_sort p.support (fun i ↦ p.coeff i • (↑(X i) : Germ U ℚ))]
    rw [p.as_sum,map_sum] at hp
    exact (sum_congr rfl fun e _ ↦ (aeval_germ_monomial y e (p.coeff e)).symm).trans hp
  have hc := Fintype.linearIndependent_iff.mp hlin (fun i : p.support ↦ p.coeff i.val) hsum
  apply MvPolynomial.ext
  intro e
  rw [coeff_zero]
  by_contra he
  exact he (hc ⟨e,mem_support_iff.mpr he⟩)

theorem eval_injective (A B : σ → ℕ → ℤ)
    (hr : ∀ e f : σ →₀ ℕ, e ≠ f → ∀ c : ℚ,
      ¬(∀ᶠ n in (hyperfilter ℕ : Filter ℕ), powerMonomial A B e n = c * powerMonomial A B f n)) :
    Function.Injective (MvPolynomial.aeval
      (fun j => (↑(powerVariable A B j) : Filter.Germ (hyperfilter ℕ : Filter ℕ) ℚ)) :
      MvPolynomial σ ℚ →ₐ[ℚ] _) :=
  eval_injective_of_units (powerVariable A B) (fun j n ↦ ⟨A j n,B j n,rfl⟩) hr

end
end Vocabulary
