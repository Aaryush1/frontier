import GrowthDefs
import TransferBases
import SubspaceTriangle

/-!
# Three bases of moderate rational sequences

After reindexing the bases, one common denominator makes every sequence
integral. The speed contributions of this denominator cancel across the
three places because all three bases have the same cardinality.
-/

namespace Vocabulary
open Filter Finset

private lemma bounded_integral {N : ℕ → ℕ} {R : ℕ} {f : ℕ → ℤ}
    (hf : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (f n).natAbs ≤ 2^(R*N n)) :
    Moderate N (integral f) := by
  refine ⟨1,0,R,by decide,f,hf,?_⟩
  have h : common N 1 0 = 1 := by
    change ((fun n ↦ ((1:ℕ):ℚ)*6^(0*N n)) : BoundaryField) =
      ((fun _ : ℕ ↦ (1:ℚ)) : BoundaryField)
    apply Filter.Germ.coe_eq.mpr
    exact Eventually.of_forall fun n ↦ by simp
  rw [h,mul_one]

set_option maxHeartbeats 850000 in
theorem moderate_bases {N : ℕ → ℕ}
    (hN : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop)
    (hmul : ∀ v x y, Moderate N x → Moderate N y → x ≠ 0 → y ≠ 0 →
      speed N v (x*y) = speed N v x + speed N v y)
    (hupper : ∀ v (f : ℕ → ℚ), Moderate N (↑f) → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        localMag v (f n) ≤ (2:ℝ)^((speed N v (↑f)+δ)*(N n:ℝ)))
    (hclear : ∀ D C : ℕ, 0 < D → Moderate N (common N D C) ∧
      common N D C ≠ 0 ∧ ∑ v, speed N v (common N D C) = 0)
    (hden : ∀ {ι : Type} [Fintype ι] (z : ι → BoundaryField), (∀ i, Moderate N (z i)) →
      ∃ D C R : ℕ, 0 < D ∧ ∃ y : ι → ℕ → ℤ,
        (∀ i, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (y i n).natAbs ≤ 2^(R*N n)) ∧
          ∀ i, z i * common N D C = integral (y i))
    {δ : Type} (x : δ → BoundaryField) (D : Fin 3 → Finset δ)
    (hx : ∀ v, ∀ i ∈ D v, Moderate N (x i))
    (hli : ∀ v, LinearIndependent ℚ (fun i : D v ↦ x i.val))
    (hsp : ∀ v, Submodule.span ℚ (Set.range fun i : D v ↦ x i.val) =
      Submodule.span ℚ (Set.range fun i : D 0 ↦ x i.val)) :
    0 ≤ ∑ v, ∑ i ∈ D v, speed N v (x i) := by
  refine Triangle.reindex_bases (Moderate N) (speed N) ?_ x D hx hli hsp
  intro ι _ z hz hi hs
  obtain ⟨d,c,R,hd,y,hb,he⟩ := hden (fun p : Fin 3 × ι ↦ z p.1 p.2)
    (fun p ↦ hz p.1 p.2)
  obtain ⟨hm,hne,hbal⟩ := hclear d c hd
  obtain ⟨hli',hsp'⟩ := Triangle.multiply_bases z _ hne hi hs
  let f (v : Fin 3) (i : ι) := y (v,i)
  have heq (v : Fin 3) : (fun i ↦ integral (f v i)) =
      (fun i ↦ z v i * common N d c) := funext fun i ↦ (he (v,i)).symm
  apply Triangle.add_balanced (fun v i ↦ speed N v (z v i))
    (fun v ↦ speed N v (common N d c)) hbal
  refine subspace_triangle N hN f _ R (fun v i ↦ hb (v,i)) ?_ ?_ ?_
  · intro v
    change LinearIndependent ℚ (fun i ↦ integral (f v i))
    rw [heq v]
    exact hli' v
  · intro v
    change Submodule.span ℚ (Set.range fun i ↦ integral (f v i)) =
      Submodule.span ℚ (Set.range fun i ↦ integral (f 0 i))
    rw [heq v,heq 0]
    exact hsp' v
  intro v i ε hε
  have hrate : speed N v (integral (f v i)) =
      speed N v (z v i) + speed N v (common N d c) := by
    rw [congrFun (heq v) i]
    exact hmul v _ _ (hz v i) hm ((hi v).ne_zero i) hne
  rw [← hrate]
  exact hupper v (fun n ↦ (f v i n:ℚ)) (bounded_integral (hb (v,i))) ε hε

end Vocabulary
