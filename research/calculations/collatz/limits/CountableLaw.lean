import Experiments

/-!
# The limiting masses really sum to one, including on infinite outcome spaces
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {α : Type*} {g : ℕ → α}

lemma frequency_atoms (g : ℕ → α) (A : Finset α) (X : ℕ) :
    ∑ a ∈ A, frequency g {a} X = frequency g (A:Set α) X := by
  simp only [frequency_eq,average,block,←sum_div]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  simp [observes]

lemma Converges.atoms (s : Converges g) (A : Finset α) :
    ∑ a ∈ A, law g {a} = law g (A:Set α) := by
  have t := tendsto_finsetSum A (fun a _ ↦ s.limit {a})
  simp_rw [frequency_atoms] at t
  exact tendsto_nhds_unique t (s.limit _)

theorem Converges.event (s : Converges g) (E : Set α) :
    HasSum (fun a ↦ if a ∈ E then law g {a} else 0) (law g E) := by
  show Tendsto (fun A : Finset α ↦ ∑ a ∈ A, if a ∈ E then law g {a} else 0) atTop (𝓝 (law g E))
  rw [Metric.tendsto_atTop]
  intro ε he
  obtain ⟨X,hX⟩ := s (ε/3) (by positivity)
  refine ⟨(Icc 1 X).image g,fun A hA ↦ ?_⟩
  rw [Real.dist_eq,←sum_filter,s.atoms]
  let U := ((A.filter (fun a ↦ a ∈ E)) : Set α)
  have eq : frequency g U X = frequency g E X := by
    apply frequency_congr
    intro i hi
    have h : g i ∈ A := hA (mem_image_of_mem g hi)
    simp [U,h]
  have a := hX X le_rfl U
  rw [eq,abs_sub_comm] at a
  exact ((abs_sub_le _ _ _).trans (add_le_add a (hX X le_rfl E))).trans_lt (by linarith)

theorem Converges.total (s : Converges g) : HasSum (fun a ↦ law g {a}) 1 := by
  simpa only [Set.mem_univ,ite_true,s.univ] using s.event Set.univ

theorem Converges.probability (s : Converges g) :
    (∀ a, 0 ≤ law g {a}) ∧ (∑' a, law g {a}) = 1 ∧
    ∀ E, law g E = ∑' a, if a ∈ E then law g {a} else 0 :=
  ⟨fun a ↦ (s.mem {a}).1,s.total.tsum_eq,fun E ↦ (s.event E).tsum_eq.symm⟩

lemma Converges.postprocess {β : Type*} (s : Converges g) (h : α → β) :
    Converges (h ∘ g) := by
  intro ε he
  obtain ⟨N,hN⟩ := s ε he
  refine ⟨N,fun X hX E ↦ ?_⟩
  have hh : observes (h ∘ g) E = observes g (h ⁻¹' E) := by
    funext x
    simp [observes]
  rw [frequency_eq,law,hh,←frequency_eq]
  exact hN X hX _

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.Converges.probability
