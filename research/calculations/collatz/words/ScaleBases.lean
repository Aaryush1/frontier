import ModerateBases
import ModerateRing
import Scale

/-!
# The basis bound in the abstract algebra convention

An abstract `Scale` uses the module induced by the algebra structure.
This and the direct pointwise module on germs agree by uniqueness
of the rational module structure on an additive commutative group.
-/

namespace Vocabulary
open Finset Filter

private def BasisProperty {K : Type} [Field K] [Module ℚ K]
    (P : K → Prop) (f : Fin 3 → K → ℝ) : Prop :=
  ∀ (δ : Type) (x : δ → K) (D : Fin 3 → Finset δ),
    (∀ v, ∀ i ∈ D v, P (x i)) →
    (∀ v, LinearIndependent ℚ (fun i : D v => x i.val)) →
    (∀ v, Submodule.span ℚ (Set.range fun i : D v => x i.val) =
      Submodule.span ℚ (Set.range fun i : D 0 => x i.val)) →
      0 ≤ ∑ v, ∑ i ∈ D v, f v (x i)

def AlgebraBases {K : Type} [Field K] [Algebra ℚ K]
    (P : K → Prop) (f : Fin 3 → K → ℝ) : Prop :=
  ∀ (δ : Type) (x : δ → K) (D : Fin 3 → Finset δ),
    (∀ v, ∀ i ∈ D v, P (x i)) →
    (∀ v, LinearIndependent ℚ (fun i : D v => x i.val)) →
    (∀ v, Submodule.span ℚ (Set.range fun i : D v => x i.val) =
      Submodule.span ℚ (Set.range fun i : D 0 => x i.val)) →
      0 ≤ ∑ v, ∑ i ∈ D v, f v (x i)

private theorem basis_transport {K : Type} [Field K] [Algebra ℚ K] (M : Module ℚ K)
    (P : K → Prop) (f : Fin 3 → K → ℝ) (h : @BasisProperty K _ M P f) :
    AlgebraBases P f := by
  have hM : M = (Algebra.toModule : Module ℚ K) := Subsingleton.elim _ _
  rw [hM] at h
  unfold AlgebraBases
  unfold BasisProperty at h
  exact h

theorem scale_bases {N : ℕ → ℕ}
    (hN : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop)
    (hmul : ∀ v x y, Moderate N x → Moderate N y → x ≠ 0 → y ≠ 0 →
      speed N v (x*y) = speed N v x + speed N v y)
    (hupper : ∀ v (f : ℕ → ℚ), Moderate N (↑f) → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        localMag v (f n) ≤ (2:ℝ)^((speed N v (↑f)+δ)*(N n:ℝ)))
    (hbalance : ∀ D C : ℕ, 0 < D → ∑ v, speed N v (common N D C) = 0) :
    AlgebraBases (Moderate N) (speed N) := by
  apply basis_transport (inferInstance : Module ℚ BoundaryField)
  intro δ x D hx hli hsp
  exact moderate_bases hN hmul hupper
    (fun d c hd ↦ ⟨common_moderate hN d c,common_ne_zero hd,hbalance d c hd⟩)
    (clear_moderate hN) x D hx hli hsp

end Vocabulary
