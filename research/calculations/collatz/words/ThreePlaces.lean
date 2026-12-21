import LocalMag
import Places23
import DiophantineApproximation.SubspaceTheorem
import DiophantineApproximation.AffineProd
import DiophantineApproximation.PlaceProd

/-!
# A form of the Subspace Theorem for three absolute values

We use the pinned formalization of the Subspace Theorem over the rationals
and its affine-to-projective conversion at integral points. Rational places
and the finite pair of primes are those used by Places23.
-/

noncomputable section
namespace Vocabulary.Triangle

open Finset Height Module NumberField CollatzPieces
open scoped Classical

def place (v : Fin 3) : AbsoluteValue ℚ ℝ :=
  if v = 0 then Rat.infinitePlace.1 else if v = 1 then v2.1 else v3.1

def placeIndex (w : AbsoluteValue ℚ ℝ) : Fin 3 :=
  if w = v2.1 then 1 else if w = v3.1 then 2 else 0

lemma place_index (v : Fin 3) : placeIndex (place v) = v := by
  have h2 : Rat.infinitePlace.1 ≠ v2.1 := by
    rw [v2,Rat.finitePlace_val]
    exact Rat.infinitePlace_val_ne_padic _
  have h3 : Rat.infinitePlace.1 ≠ v3.1 := by
    rw [v3,Rat.finitePlace_val]
    exact Rat.infinitePlace_val_ne_padic _
  have h32 : v3.1 ≠ v2.1 := fun h ↦ two_ne_three (Subtype.ext h.symm)
  fin_cases v
  · change placeIndex Rat.infinitePlace.1 = 0
    rw [placeIndex,if_neg h2,if_neg h3]
  · change placeIndex v2.1 = 1
    rw [placeIndex,if_pos rfl]
  change placeIndex v3.1 = 2
  rw [placeIndex,if_neg h32,if_pos rfl]

lemma place_apply (v : Fin 3) (z : ℚ) : place v z = localMag v z := by
  fin_cases v
  · change Rat.infinitePlace.1 z = |(z:ℝ)|
    rw [← InfinitePlace.coe_apply,Rat.infinitePlace_apply,Rat.cast_abs]
  · exact Rat.finitePlace_apply p2 z
  exact Rat.finitePlace_apply p3 z

lemma local_nonneg (v : Fin 3) (z : ℚ) : 0 ≤ localMag v z :=
  (place_apply v z) ▸ (place v).nonneg z

lemma local_pos (v : Fin 3) {z : ℚ} (hz : z ≠ 0) : 0 < localMag v z :=
  (place_apply v z) ▸ (place v).pos hz

lemma local_mul (v : Fin 3) (a b : ℚ) : localMag v (a*b) = localMag v a * localMag v b := by
  rw [← place_apply,← place_apply,← place_apply,map_mul]

lemma three_places (f : AbsoluteValue ℚ ℝ → ℝ) :
    placeProd primePair Set.univ f = ∏ v : Fin 3, f (place v) := by
  have hm : (default : InfinitePlace ℚ).mult = 1 := by
    have h := InfinitePlace.sum_mult_eq (K:=ℚ)
    rwa [Fintype.sum_unique,Module.finrank_self] at h
  simp only [placeProd,Set.mulIndicator_univ]
  rw [Fintype.prod_unique,hm,pow_one,pair_eval,Fin.prod_univ_three,
    Subsingleton.elim (default : InfinitePlace ℚ) Rat.infinitePlace]
  exact (mul_assoc _ _ _).symm

lemma integral_lower {z : ℚ} (hz : IsIntegral ℤ z) (h : z ≠ 0) :
    1 ≤ ∏ v : Fin 3, localMag v z := by
  have := one_le_placeProd_univ primePair hz h
  rw [three_places] at this
  simpa only [place_apply] using this

variable {ι : Type} [Fintype ι]

lemma affine_three (L : Fin 3 → ι → Dual ℚ (ι → ℚ)) (z : ι → ℚ) :
    affineProd primePair (fun v ↦ v) (fun v ↦ L (placeIndex v)) z =
      ∏ v : Fin 3, ∏ i, localMag v (L v i z) := by
  let f (w : AbsoluteValue ℚ ℝ) := ∏ i, w (L (placeIndex w) i z)
  have h : affineProd primePair (fun v ↦ v) (fun v ↦ L (placeIndex v)) z =
      placeProd primePair Set.univ f := by
    simp only [affineProd,placeProd,Set.mulIndicator_univ,Algebra.algebraMap_self_apply,f]
  rw [h,three_places]
  simp only [f,place_index,place_apply]

theorem exceptional_subspaces [Nontrivial ι]
    (L : Fin 3 → ι → Dual ℚ (ι → ℚ)) (hL : ∀ v, LinearIndependent ℚ (L v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Submodule ℚ (ι → ℚ)), (∀ W ∈ S, W ≠ ⊤) ∧
      ∀ z : ι → ℚ, z ≠ 0 → (∀ i, IsIntegral ℤ (z i)) →
        (∏ v : Fin 3, ∏ i, localMag v (L v i z)) ≤ mulHeight z ^ (-ε) →
        ∃ W ∈ S, z ∈ W := by
  let F (v : AbsoluteValue ℚ ℝ) := L (placeIndex v)
  obtain ⟨S,hS,hcover⟩ := exists_finset_submodule_of_approxProd_le
    univ (primePair.image FinitePlace.mk) F (fun _ _ ↦ hL _) (fun _ _ ↦ hL _) hε
  refine ⟨S,hS,fun z hz hi h ↦ hcover z hz ?_⟩
  apply approxProd_le_of_affineProd_le primePair (fun v ↦ v) F hz
    (fun i ↦ mem_integer_of_isIntegral (hi i))
  exact (affine_three L z).le.trans h

end Vocabulary.Triangle
