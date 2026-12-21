import PairBasis

/-!
# Finite moving exponents as shifted monomials in free S-units

The same offset clears all negative coordinates. In the resulting
variables distinct monomials cannot coincide up to a rational scalar
on any set belonging to the hyperfilter.
-/

namespace Vocabulary
open Filter

namespace SequenceLattice

variable {σ : Type} [Fintype σ]

lemma shifted_exponent (A : σ → ℕ → ℤ) (n : ℕ) {e d : σ →₀ ℕ} {v : σ → ℤ}
    (hs : ∀ j, (d j : ℤ) = (e j : ℤ) + v j) :
    exponent A d n = exponent A e n + ∑ j, v j * A j n := by
  simp only [exponent,hs,add_mul,Finset.sum_add_distrib]

lemma shifted_identity (A B : σ → ℕ → ℤ) (n : ℕ)
    {a b : ℕ} {p q : ℤ} {e d : σ →₀ ℕ} {v : σ → ℤ}
    (hs : ∀ j, (d j : ℤ) = (e j : ℤ) + v j)
    (ha : (a : ℤ) = p + ∑ j, v j * A j n)
    (hb : (b : ℤ) = q + ∑ j, v j * B j n) :
    powerMonomial A B e n * 2^a * 3^b =
      rationalPower p q * powerMonomial A B d n := by
  have h₁ : exponent A e n + a = p + exponent A d n := by
    rw [ha,shifted_exponent A n hs]
    ring
  have h₂ : exponent B e n + b = q + exponent B d n := by
    rw [hb,shifted_exponent B n hs]
    ring
  have hp : (2:ℚ)^a * 3^b = rationalPower a b := by simp [rationalPower]
  rw [monomial_formula,monomial_formula,mul_assoc,hp,← rationalPower_add,
    ← rationalPower_add,h₁,h₂]

end SequenceLattice

open SequenceLattice

theorem power_lattice {ι : Type} [Fintype ι] (a b : ι → ℕ → ℕ) (N : ℕ → ℕ) {R : ℕ}
    (hN : ∀ n, 1 ≤ N n) (hab : ∀ i n, a i n + b i n ≤ R*N n) :
    ∃ (s : ℕ) (A B : Fin s → ℕ → ℤ) (D : ℕ) (d₀ : Fin s →₀ ℕ)
      (d : ι → Fin s →₀ ℕ) (c : ι → ℚ),
      (∀ j n, (A j n).natAbs + (B j n).natAbs ≤ D*N n) ∧
      (∀ i, c i ≠ 0) ∧
      (∀ i, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        powerMonomial A B d₀ n * 2^(a i n) * 3^(b i n) = c i * powerMonomial A B (d i) n) ∧
      (∀ e f : Fin s →₀ ℕ, e ≠ f → ∀ c : ℚ, ¬ (∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        powerMonomial A B e n = c * powerMonomial A B f n)) := by
  obtain ⟨s,A,B,D,v,p,q,hbound,hfree,hrep⟩ := pair_basis a b N hN hab
  obtain ⟨d₀,d,hd⟩ := positive_shift v
  refine ⟨s,A,B,D,d₀,d,fun i => rationalPower (p i) (q i),hbound,
    fun _ => rationalPower_ne _ _,?_,no_ratio hfree⟩
  intro i
  exact (hrep i).mono fun n hn => shifted_identity A B n (hd i) hn.1 hn.2

end Vocabulary
