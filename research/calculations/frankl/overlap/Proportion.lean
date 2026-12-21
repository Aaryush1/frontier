import Pricing

/-!
# Up to two-thirds overlap
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}

variable {X Y z : Finset n}

lemma Arms.single (a : Arms G u v X Y) (h : z.card ≤ 1) :
    mass (charge X Y) u z ≤ X.card := by
  rcases z.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp [mass]
  have he : z = {i} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
    (by simp only [card_singleton];exact h) |>.symm
  rw [he]
  simp only [charge,mass,sum_singleton]
  by_cases hx : i ∈ X
  · simp [hx,disjoint_left.mp a.no_common hx,a.size]
  simp [hx]
  split <;> omega

lemma Arms.plan (a : Arms G u v X Y) (hu : u ∈ G) (hv : v ∈ G)
    (thin : Thin G) (h : 2 ≤ Y.card) (h2 : X.card ≤ 2 * Y.card) :
    Plan G u (charge X Y) X.card := by
  have hp := a.size
  have hq := Nat.mul_le_mul_right X.card h
  refine ⟨by omega,?_,?_,?_,?_,?_⟩
  · rw [a.full]
    omega
  · intro z hz h'
    have := a.floor hz h'
    omega
  · intro z hz zu
    rw [a.full]
    exact Nat.mul_le_mul_left _ (a.peak hu hv thin hz zu)
  · intro x hx y hy ux uy xy
    exact a.single (thin _ hu _ hx _ hy ux uy xy)
  intro z hz zu
  rw [a.full]
  have := a.peak hu hv thin hz zu
  omega

def TwoThirds (G : Finset (Finset n)) : Prop :=
  ∀ u ∈ G, 3 ≤ u.card → ∀ v ∈ G, v ≠ u →
    2*(u ∩ v).card ≤ u.card ∨ (3*(u ∩ v).card ≤ 2*u.card ∧ 2 ≤ (u \ v).card)

lemma TwoThirds.feasible (h : TwoThirds G) (rank : RankThree G) (thin : Thin G)
    (hu : u ∈ G) (hc : 3 ≤ u.card) : ∃ W b, Plan G u W b := by
  by_cases small : ∀ v ∈ G, v ≠ u → 2*(u ∩ v).card ≤ u.card
  · exact ⟨_,_,unit_plan hc hu thin small⟩
  push Not at small
  obtain ⟨v,hv,ne,large⟩ := small
  obtain ⟨hk,hl⟩ := (h u hu hc v hv ne).resolve_left (not_le.mpr large)
  have split := card_sdiff_add_card_inter u v
  obtain ⟨X,arms⟩ := two_arms rank thin hu hv ne (by omega) hl
  have := card_le_card arms.large
  exact ⟨_,_,arms.plan hu hv thin hl (by omega)⟩

theorem two_thirds [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (rank : RankThree G) (thin : Thin G) (h : TwoThirds G) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} :=
  weighted_three ha uc gen rank (fun _ hu hc ↦ h.feasible rank thin hu hc)

end
end FranklOverlap

#print axioms FranklOverlap.two_thirds
