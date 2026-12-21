import Mathlib

/-!
# Integer bases for sequences modulo eventual constants

The quotient by eventually constant sequences is torsion-free for
every proper filter. Hence any finitely generated subgroup is free
over the integers. A basis in the quotient can be lifted using integral
linear combinations of the original sequences.
-/

namespace Vocabulary
open Filter
noncomputable section

namespace SequenceLattice

def constants (l : Filter ℕ) : Submodule ℤ (ℕ → ℤ) where
  carrier := {f | ∃ c : ℤ, ∀ᶠ n in l, f n = c}
  zero_mem' := ⟨0, Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,(hc.and hd).mono fun _ h => congrArg₂ (· + ·) h.1 h.2⟩
  smul_mem' := by
    rintro r f ⟨c,hc⟩
    exact ⟨r • c,hc.mono fun _ h => congrArg (r • ·) h⟩

variable {l : Filter ℕ}

lemma zero_iff (a : ℕ → ℤ) :
    (constants l).mkQ a = 0 ↔ ∃ c : ℤ, ∀ᶠ n in l, a n = c := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

/-- Multiplication by a nonzero integer reflects eventual constancy. -/
lemma torsion_free (l : Filter ℕ) [l.NeBot] :
    Module.IsTorsionFree ℤ ((ℕ → ℤ) ⧸ constants l) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r x hx
  by_cases hr : r = 0
  · exact Or.inl hr
  right
  obtain ⟨a,rfl⟩ := (constants l).mkQ_surjective x
  rw [← map_smul] at hx
  obtain ⟨c,hc⟩ := (zero_iff _).mp hx
  obtain ⟨m,hm⟩ := hc.exists
  apply (zero_iff _).mpr
  refine ⟨a m,hc.mono fun n hn => ?_⟩
  exact smul_right_injective ℤ hr (show r • a n = r • a m from hn.trans hm.symm)

variable {ι : Type} [Fintype ι]

def combination (r : ι → ℤ) (a : ι → ℕ → ℤ) : ℕ → ℤ := ∑ i, r i • a i

lemma combination_apply (r : ι → ℤ) (a : ι → ℕ → ℤ) (n : ℕ) :
    combination r a n = ∑ i, r i * a i n := by
  simp [combination,Finset.sum_apply]

lemma quotient_combination (l : Filter ℕ) (r : ι → ℤ) (a : ι → ℕ → ℤ) :
    (constants l).mkQ (combination r a) = ∑ i, r i • (constants l).mkQ (a i) := by
  simp only [combination,map_sum,map_smul]

theorem basis_for_filter (l : Filter ℕ) [l.NeBot] (a : ι → ℕ → ℤ) :
    ∃ (s : ℕ) (u : Fin s → ℕ → ℤ) (v : ι → Fin s → ℤ) (b : ι → ℤ)
      (w : Fin s → ι → ℤ) (d : Fin s → ℤ),
      (∀ i, ∀ᶠ n in l, a i n = b i + ∑ j, v i j * u j n) ∧
      (∀ j, ∀ᶠ n in l, u j n = d j + ∑ i, w j i * a i n) ∧
      (∀ (r : Fin s → ℤ) (c : ℤ), (∀ᶠ n in l, ∑ j, r j * u j n = c) → ∀ j, r j = 0) := by
  classical
  let π := (constants l).mkQ
  let N := Submodule.span ℤ (Set.range (fun i => π (a i)))
  let g (i : ι) : N := ⟨π (a i),Submodule.subset_span ⟨i,rfl⟩⟩
  let _ := torsion_free l
  let _ : Module.Finite ℤ N := Module.Finite.span_of_finite _ (Set.finite_range _)
  obtain ⟨s,B⟩ : Σ s : ℕ, Module.Basis (Fin s) ℤ N :=
    Module.basisOfFiniteTypeTorsionFree'
  have hrep (i : ι) : ∃ r : Fin s → ℤ, ∑ j, r j • B j = g i := by
    apply (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    rw [B.span_eq]
    exact Submodule.mem_top
  choose v hv using hrep
  have hgen (j : Fin s) : ∃ r : ι → ℤ, ∑ i, r i • π (a i) = (B j).val :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (B j).property
  choose w hw using hgen
  let u (j : Fin s) := combination (w j) a
  have hu (j : Fin s) : π (u j) = N.subtype (B j) :=
    (quotient_combination l (w j) a).trans (hw j)
  have hlin (r : Fin s → ℤ) :
      π (combination r u) = N.subtype (∑ j, r j • B j) := by
    rw [map_sum]
    apply (quotient_combination l r u).trans
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul]
      exact congrArg (r j • ·) (hu j)
  have hconst (i : ι) : ∃ c : ℤ, ∀ᶠ n in l, a i n = c + ∑ j, v i j * u j n := by
    have hz : π (a i - combination (v i) u) = 0 := by
      rw [map_sub,hlin,hv]
      exact sub_self _
    obtain ⟨c,hc⟩ := (zero_iff _).mp hz
    refine ⟨c,hc.mono fun n hn => ?_⟩
    rw [← combination_apply]
    exact sub_eq_iff_eq_add.mp hn
  choose b hb using hconst
  refine ⟨s,u,v,b,w,fun _ => 0,hb,?_,?_⟩
  · intro j
    exact Eventually.of_forall fun n => by rw [zero_add]; exact combination_apply _ _ _
  intro r c hc
  have hz : π (combination r u) = 0 :=
    (zero_iff _).mpr ⟨c,hc.mono fun n hn => (combination_apply r u n).trans hn⟩
  apply Fintype.linearIndependent_iff.mp B.linearIndependent r
  apply N.subtype_injective
  rw [map_zero,← hlin,hz]

end SequenceLattice

theorem lattice_basis {ι : Type} [Fintype ι] (a : ι → ℕ → ℤ) :
    ∃ (s : ℕ) (u : Fin s → ℕ → ℤ) (v : ι → Fin s → ℤ) (b : ι → ℤ)
      (w : Fin s → ι → ℤ) (d : Fin s → ℤ),
      (∀ i, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a i n = b i + ∑ j, v i j * u j n) ∧
      (∀ j, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), u j n = d j + ∑ i, w j i * a i n) ∧
      (∀ (r : Fin s → ℤ) (c : ℤ),
        (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∑ j, r j * u j n = c) → ∀ j, r j = 0) :=
  SequenceLattice.basis_for_filter (hyperfilter ℕ) a

end
end Vocabulary
