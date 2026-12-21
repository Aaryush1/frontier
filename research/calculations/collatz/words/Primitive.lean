import EvaluateWords

/-!
# A minimal relation generates the full relation module

Remove the gcd of the coordinates of a nonzero polynomial relation.
All other relations are proportional to the resulting primitive vector,
because eliminating a coordinate would otherwise leave a shorter relation.
The content-one property then puts the proportionality factor in the
polynomial ring.
-/

noncomputable section
namespace Vocabulary
open Finset
open scoped Classical

variable {ι σ K : Type} [Fintype ι] [Field K] [Algebra ℚ K]
  {φ : Poly σ →ₐ[ℚ] K} {u : ι → K}

private lemma cross_relation
    (hm : ∀ Q : ι → Poly σ, (∃ i, Q i ≠ 0) → evaluate φ u Q = 0 → ∀ i, Q i ≠ 0)
    {P Q : ι → Poly σ} (hp : evaluate φ u P = 0) (hq : evaluate φ u Q = 0)
    (j i : ι) : P j * Q i = Q j * P i := by
  let W := fun i ↦ P j * Q i - Q j * P i
  have hw : evaluate φ u W = 0 := by
    unfold evaluate W
    simp only [map_sub,map_mul,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum]
    change φ (P j)*evaluate φ u Q - φ (Q j)*evaluate φ u P = 0
    rw [hp,hq,mul_zero,mul_zero,sub_zero]
  by_contra hne
  exact hm W ⟨i,sub_ne_zero.mpr hne⟩ hw j (by simp [W,mul_comm])

/-- Every nontrivial minimal relation over a faithfully embedded polynomial
ring has a primitive generator, even with infinitely many indeterminates. -/
theorem principal_of_minimal (hφ : Function.Injective φ)
    (hm : ∀ Q : ι → Poly σ, (∃ i, Q i ≠ 0) → evaluate φ u Q = 0 → ∀ i, Q i ≠ 0)
    (he : ∃ Q : ι → Poly σ, (∃ i, Q i ≠ 0) ∧ evaluate φ u Q = 0) :
    ∃ P, Principal φ u P := by
  let : NormalizedGCDMonoid (Poly σ) := Classical.arbitrary _
  obtain ⟨R,⟨j,hj⟩,hr⟩ := he
  obtain ⟨P,hP,hprim⟩ := Finset.extract_gcd R (s:=univ) ⟨j,mem_univ j⟩
  let g := univ.gcd R
  have hg (i : ι) : R i = g * P i := hP i (mem_univ i)
  rw [hg] at hj
  have hpj := right_ne_zero_of_mul hj
  have hg0 : φ g ≠ 0 := fun h ↦ left_ne_zero_of_mul hj (hφ (h.trans (map_zero φ).symm))
  have hp : evaluate φ u P = 0 := by
    have hh : evaluate φ u R = φ g * evaluate φ u P := by
      unfold evaluate
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [hg,map_mul,mul_assoc]
    exact (mul_eq_zero.mp (hh.symm.trans hr)).resolve_left hg0
  refine ⟨P,⟨j,hpj⟩,hp,?_⟩
  intro Q hq
  have hs := cross_relation hm hp hq j
  have hd : P j ∣ Q j := by
    have hh : P j ∣ univ.gcd (fun i ↦ Q j * P i) :=
      Finset.dvd_gcd fun i _ ↦ ⟨Q i,(hs i).symm⟩
    have hm' := hh.trans (Finset.gcd_mul_left' univ P (Q j)).dvd
    rwa [hprim,mul_one] at hm'
  obtain ⟨F,hF⟩ := hd
  refine ⟨F,fun i ↦ mul_left_cancel₀ hpj ?_⟩
  rw [hs,hF]
  ring

end Vocabulary
