import LocalMag

/-!
# Reindexing and clearing finite families of bases

Equal spans give equal dimensions, hence the three bases can be indexed
by the same finite type. Multiplication by a common nonzero element
preserves independence and the equality of the spans.
-/

namespace Vocabulary.Triangle
open Finset Module
open scoped Classical

variable {K : Type} [Field K] [Module ℚ K]

lemma multiply_bases [IsScalarTower ℚ K K] {ι : Type} (x : Fin 3 → ι → K) (d : K) (hd : d ≠ 0)
    (hli : ∀ v, LinearIndependent ℚ (x v))
    (hsp : ∀ v, Submodule.span ℚ (Set.range (x v)) =
      Submodule.span ℚ (Set.range (x 0))) :
    (∀ v, LinearIndependent ℚ (fun i ↦ x v i*d)) ∧
    (∀ v, Submodule.span ℚ (Set.range fun i ↦ x v i*d) =
      Submodule.span ℚ (Set.range fun i ↦ x 0 i*d)) := by
  let L : K →ₗ[ℚ] K := LinearMap.mulRight ℚ d
  have hinj : Function.Injective L := fun _ _ h ↦ mul_right_cancel₀ hd h
  constructor
  · exact fun v ↦ (hli v).map' L (LinearMap.ker_eq_bot.mpr hinj)
  intro v
  change Submodule.span ℚ (Set.range (L ∘ x v)) = Submodule.span ℚ (Set.range (L ∘ x 0))
  rw [Set.range_comp,Set.range_comp,← Submodule.map_span,← Submodule.map_span,hsp]

lemma add_balanced {ι : Type} [Fintype ι] (B : Fin 3 → ι → ℝ) (d : Fin 3 → ℝ)
    (hd : ∑ v, d v = 0) (h : 0 ≤ ∑ v, ∑ i, (B v i + d v)) :
    0 ≤ ∑ v, ∑ i, B v i := by
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,hd,
    mul_zero,add_zero] at h
  exact h

lemma reindex_bases (P : K → Prop) (f : Fin 3 → K → ℝ)
    (h : ∀ {ι : Type} [Fintype ι] (z : Fin 3 → ι → K),
      (∀ v i, P (z v i)) →
      (∀ v, LinearIndependent ℚ (z v)) →
      (∀ v, Submodule.span ℚ (Set.range (z v)) =
        Submodule.span ℚ (Set.range (z 0))) →
      0 ≤ ∑ v, ∑ i, f v (z v i))
    {δ : Type} (x : δ → K) (D : Fin 3 → Finset δ)
    (hx : ∀ v, ∀ i ∈ D v, P (x i))
    (hli : ∀ v, LinearIndependent ℚ (fun i : D v ↦ x i.val))
    (hsp : ∀ v, Submodule.span ℚ (Set.range fun i : D v ↦ x i.val) =
      Submodule.span ℚ (Set.range fun i : D 0 ↦ x i.val)) :
    0 ≤ ∑ v, ∑ i ∈ D v, f v (x i) := by
  have hcard (v : Fin 3) : Fintype.card (D 0) = Fintype.card (D v) := by
    rw [← finrank_span_eq_card (hli 0),← finrank_span_eq_card (hli v),hsp v]
  let e (v : Fin 3) := Fintype.equivOfCardEq (hcard v)
  let z (v : Fin 3) (i : D 0) := x (e v i).val
  have hz (v : Fin 3) (i : D 0) : P (z v i) := hx v _ (e v i).property
  have hli' (v : Fin 3) : LinearIndependent ℚ (z v) := (hli v).comp _ (e v).injective
  have hr (v : Fin 3) : Set.range (z v) = Set.range (fun i : D v ↦ x i.val) :=
    (e v).surjective.range_comp (fun i : D v ↦ x i.val)
  have hsp' (v : Fin 3) : Submodule.span ℚ (Set.range (z v)) =
      Submodule.span ℚ (Set.range (z 0)) := by rw [hr v,hr 0,hsp v]
  apply (h z hz hli' hsp').trans_eq
  refine sum_congr rfl fun v _ ↦ ?_
  calc
    _ = ∑ i : D v, f v (x i.val) := (e v).sum_comp (fun i ↦ f v (x i.val))
    _ = _ := by exact Finset.sum_attach (D v) (fun i ↦ f v (x i))

end Vocabulary.Triangle
