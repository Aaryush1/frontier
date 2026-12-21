import PowerLattice
import UnitFromVariables
import EvalInjective

/-!
# From bounded moving prime powers to a balanced unit map

Apply the common integral lattice shift, use the unit equation theorem
for polynomial independence, and transport the shifted equalities to
the germ field. This construction is conditional only on the specified
scale and its membership property for bounded signed exponents.
-/
noncomputable section
namespace Vocabulary
open Filter MvPolynomial

abbrev PowerField := Filter.Germ (hyperfilter ℕ : Filter ℕ) ℚ

namespace SequenceLattice

variable {σ : Type}

def powerEval (A B : σ → ℕ → ℤ) : Poly σ →ₐ[ℚ] PowerField :=
  aeval (fun j => (↑(powerVariable A B j) : PowerField))

lemma powerEval_mv (A B : σ → ℕ → ℤ) (d : Expn σ) :
    mv (powerEval A B) d = (↑(powerMonomial A B d) : PowerField) := by
  rw [mv,powerEval,aeval_germ_monomial (powerVariable A B) d,one_smul]
  rfl

lemma inverse_variable (A B : σ → ℕ → ℤ) (j : σ) :
    (↑(powerVariable A B j) : PowerField)⁻¹ =
      (↑(fun n => (2:ℚ)^(-A j n) * 3^(-B j n)) : PowerField) := by
  rw [← Germ.coe_inv]
  apply Germ.coe_eq.mpr
  filter_upwards with n
  simp [powerVariable,zpow_neg]
  exact mul_comm _ _

lemma germ_shift (A B : σ → ℕ → ℤ) (a b : ℕ → ℕ) (d₀ d : Expn σ) (c : ℚ)
    (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      powerMonomial A B d₀ n * 2^(a n) * 3^(b n) = c * powerMonomial A B d n) :
    mv (powerEval A B) d₀ * (↑(fun n => (2:ℚ)^(a n) * 3^(b n)) : PowerField) =
      algebraMap ℚ PowerField c * mv (powerEval A B) d := by
  let ρ : ℚ →+* PowerField :=
    (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)).comp (Pi.constRingHom ℕ ℚ)
  have hρ : algebraMap ℚ PowerField = ρ := Subsingleton.elim _ _
  rw [powerEval_mv,powerEval_mv,hρ]
  change (↑(fun n => powerMonomial A B d₀ n * (2^(a n) * 3^(b n))) : PowerField) =
    ↑(fun n => c * powerMonomial A B d n)
  apply Germ.coe_eq.mpr
  filter_upwards [h] with n hn
  rwa [← mul_assoc]

end SequenceLattice

open SequenceLattice

theorem power_unit_map {ι : Type} [Fintype ι] (a b : ι → ℕ → ℕ) (N : ℕ → ℕ) {R : ℕ}
    (hN : ∀ n, 1 ≤ N n) (hab : ∀ i n, a i n + b i n ≤ R*N n) (g : Scale PowerField)
    (hpow : ∀ (u v : ℕ → ℤ) (D : ℕ), (∀ n, (u n).natAbs + (v n).natAbs ≤ D*N n) →
      (↑(fun n => (2:ℚ)^(u n) * 3^(v n)) : PowerField) ∈ g.ring) :
    ∃ (s : ℕ) (φ : Poly (Fin s) →ₐ[ℚ] PowerField) (w : Place → Weight (Fin s))
      (d₀ : Expn (Fin s)) (d : ι → Expn (Fin s)) (c : ι → ℚ),
      UnitMap g φ w ∧ (∀ i, c i ≠ 0) ∧
      ∀ i, mv φ d₀ * (↑(fun n => (2:ℚ)^(a i n) * 3^(b i n)) : PowerField) =
        algebraMap ℚ PowerField (c i) * mv φ (d i) := by
  obtain ⟨s,A,B,D,d₀,d,c,hD,hc,hh,hs⟩ := power_lattice a b N hN hab
  have hm (j : Fin s) : (↑(powerVariable A B j) : PowerField) ∈ g.ring :=
    hpow (A j) (B j) D (hD j)
  have hi (j : Fin s) : (↑(powerVariable A B j) : PowerField)⁻¹ ∈ g.ring := by
    rw [inverse_variable]
    apply hpow (fun n => -A j n) (fun n => -B j n) D
    intro n
    simpa using hD j n
  obtain ⟨w,hw⟩ := unit_map_aeval g _ (eval_injective A B hs) hm hi
  exact ⟨s,powerEval A B,w,d₀,d,c,hw,hc,
    fun i => germ_shift A B (a i) (b i) d₀ (d i) (c i) (hh i)⟩

end Vocabulary
