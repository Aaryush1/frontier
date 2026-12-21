import BoundedBasis
import MonomialFormula

/-!
# Simultaneous exponent coordinates for two primes

Use the direct sum of the separate integer bases. The disjoint
coordinates preserve independence modulo constants in the pair.
A single offset then clears all negative coordinates.
-/

namespace Vocabulary.SequenceLattice
open Filter Finset

variable {ι σ : Type} [Fintype ι] [Fintype σ]

lemma positive_shift (v : ι → σ → ℤ) :
    ∃ (d₀ : σ →₀ ℕ) (d : ι → σ →₀ ℕ),
      ∀ i j, (d i j : ℤ) = (d₀ j : ℤ) + v i j := by
  classical
  let M := fun j => ∑ i, (v i j).natAbs
  refine ⟨Finsupp.equivFunOnFinite.symm M,
    fun i => Finsupp.equivFunOnFinite.symm (fun j => ((M j : ℤ)+v i j).toNat),?_⟩
  intro i j
  have h : (v i j).natAbs ≤ M j :=
    single_le_sum (f:=fun i => (v i j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  change (((M j : ℤ)+v i j).toNat : ℤ) = (M j : ℤ)+v i j
  exact Int.toNat_of_nonneg (by omega)

theorem pair_basis (a b : ι → ℕ → ℕ) (N : ℕ → ℕ) {R : ℕ}
    (hN : ∀ n, 1 ≤ N n) (hab : ∀ i n, a i n + b i n ≤ R*N n) :
    ∃ (s : ℕ) (A B : Fin s → ℕ → ℤ) (D : ℕ)
      (v : ι → Fin s → ℤ) (p q : ι → ℤ),
      (∀ j n, (A j n).natAbs + (B j n).natAbs ≤ D*N n) ∧ FreePair A B ∧
      (∀ i, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        (a i n : ℤ) = p i + ∑ j, v i j * A j n ∧
        (b i n : ℤ) = q i + ∑ j, v i j * B j n) := by
  have ha (i n) : a i n ≤ R*N n := (Nat.le_add_right _ _).trans (hab i n)
  have hb (i n) : b i n ≤ R*N n := (Nat.le_add_left _ _).trans (hab i n)
  obtain ⟨s,u,v,p,D,hD,hv,hu⟩ := bounded_basis a N hN ha
  obtain ⟨t,z,w,q,E,hE,hw,hz⟩ := bounded_basis b N hN hb
  let A : Fin (s+t) → ℕ → ℤ := Fin.append u (fun _ : Fin t => 0)
  let B : Fin (s+t) → ℕ → ℤ := Fin.append (fun _ : Fin s => 0) z
  let V := fun i => Fin.append (v i) (w i)
  have hA (r : Fin (s+t) → ℤ) (n : ℕ) :
      (∑ j, r j * A j n) = ∑ j : Fin s, r (Fin.castAdd t j) * u j n := by
    rw [Fin.sum_univ_add]
    simp [A]
  have hB (r : Fin (s+t) → ℤ) (n : ℕ) :
      (∑ j, r j * B j n) = ∑ j : Fin t, r (Fin.natAdd s j) * z j n := by
    rw [Fin.sum_univ_add]
    simp [B]
  refine ⟨s+t,A,B,D+E,V,p,q,?_,?_,?_⟩
  · refine Fin.addCases (fun j n => ?_) (fun j n => ?_)
    · simpa [A,B,add_mul] using (hD j n).trans (Nat.le_add_right _ (E*N n))
    · simpa [A,B,add_mul] using (hE j n).trans (Nat.le_add_left _ (D*N n))
  · intro r c d he
    refine Fin.addCases ?_ ?_
    · apply hu (fun j => r (Fin.castAdd t j)) c
      exact he.mono fun n hn => (hA r n).symm.trans hn.1
    · apply hz (fun j => r (Fin.natAdd s j)) d
      exact he.mono fun n hn => (hB r n).symm.trans hn.2
  intro i
  filter_upwards [hv i,hw i] with n hn hm
  rw [hA,hB]
  simpa [V] using And.intro hn hm

end Vocabulary.SequenceLattice
