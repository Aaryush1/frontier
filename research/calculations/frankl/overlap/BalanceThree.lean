import TwoSteps

/-!
# Summing the two-step estimates over the generating members
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}


theorem weighted_three [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (rank : RankThree G) (ok : ∀ u ∈ G, 3 ≤ u.card → ∃ W b, Plan G u W b) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_contra! bad
  have small : ∀ i, 2*(A.filter (i ∈ ·)).card < A.card := by
    intro i
    have h : 2*((A.filter (i ∈ ·)).card:ℚ) < A.card := by linarith [bad i]
    exact_mod_cast h
  have low : A.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty n›
    exact card_pos.mp (by have := small i;omega)
  have nontrivial : ∃ s ∈ A, s ≠ ∅ := by
    by_contra! h
    obtain ⟨s,hs⟩ := low
    exact ha (Subset.antisymm (fun _ g ↦ mem_singleton.mpr (h _ g))
      (singleton_subset_iff.mpr ((h _ hs) ▸ hs)))
  obtain ⟨s,hs,ne⟩ := nontrivial
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr ne
  obtain ⟨a,ha,ai,_⟩ := gen.2 s hs i hi
  have lower {u} (hu : u ∈ G) (hne : u ≠ ∅) :
      (∑ s ∈ A, credit G u s) < ∑ s ∈ A, debt G u s := by
    obtain ⟨W,b,h⟩ := ok u hu (min_three uc small (gen.1 hu) hne)
    exact h.loss gen rank uc small hu
  have weak (u) (hu : u ∈ G) : (∑ s ∈ A, credit G u s) ≤ ∑ s ∈ A, debt G u s := by
    by_cases z : u = ∅
    · subst u
      have h (s : Finset n) : G.filter (Parent s ∅) = ∅ := by ext; simp [Parent]
      simp [credit,h]
    exact (lower hu z).le
  have high := sum_lt_sum weak ⟨a,ha,
    lower ha (nonempty_iff_ne_empty.mp ⟨i,ai⟩)⟩
  have low' := sum_le_sum (s:=A) (fun s _ ↦ balance G s)
  rw [sum_comm, sum_comm (f:=fun x s ↦ debt G x s) (s:=G)] at high
  exact not_lt_of_ge low' high


lemma unit_plan (h : 3 ≤ u.card) (hu : u ∈ G) (thin : Thin G)
    (small : ∀ v ∈ G, v ≠ u → 2*(u ∩ v).card ≤ u.card) :
    Plan G u unitWeight 1 := by
  refine ⟨by decide,by rw [one_mass];omega,?_,?_,?_,?_⟩
  · intro v _ hv
    rw [one_mass]
    have := card_pos.mpr hv
    omega
  · intro v hv he
    rw [one_mass,one_mass]
    exact small v hv he
  · intro x hx y hy ux uy xy
    rw [one_mass]
    exact thin _ hu _ hx _ hy ux uy xy
  intro v hv he
  rw [one_mass,one_mass]
  have := small _ hv he
  omega

end
end FranklOverlap

#print axioms FranklOverlap.weighted_three
