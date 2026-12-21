import Outside

/-!
# Arbitrarily large overlaps with light exceptions
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}

variable {X Y z : Finset n} {p : n}

lemma Arms.light_plan (a : Arms G u v X Y) (hu : u ∈ G) (hv : v ∈ G)
    (thin : Thin G) (h : 2 ≤ X.card) (lp : Light G p) (py : p ∈ Y) :
    Plan G u (pointWeight p X Y) 1 := by
  have hq := a.total py
  refine ⟨by decide,by omega,?_,?_,?_,?_⟩
  · intro z hz h'
    rw [point_eval]
    rcases a.active z hz h' with h|h
    · have hi := h.mono (subset_inter (subset_inter
        (Subset.trans inter_subset_left a.in_u.1) inter_subset_right) inter_subset_left :
        X ∩ z ⊆ u ∩ z ∩ X)
      have := card_pos.mpr hi
      omega
    have hi := h.mono (subset_inter (subset_inter
      (Subset.trans inter_subset_left a.in_u.2) inter_subset_right) inter_subset_left :
      Y ∩ z ⊆ u ∩ z ∩ Y)
    have := card_pos.mpr hi
    omega
  · intro z hz zu
    have := a.lightCap hu hv thin hz zu py
    omega
  · intro x hx y hy ux uy xy
    have hn : p ∉ u ∩ x ∩ y := by
      intro h'
      obtain ⟨px,py'⟩ := mem_inter.mp h'
      exact xy (lp.unique hu hy hx (a.in_u.2 py) py' (mem_inter.mp px).2
        (Ne.symm uy) (Ne.symm ux))
    rw [point_eval,if_neg hn,add_zero]
    let Q := u ∩ x ∩ y
    have hd : Disjoint (Q ∩ X) (Q ∩ Y) :=
      a.no_common.mono inter_subset_right inter_subset_right
    rw [←card_union_of_disjoint hd]
    exact le_trans (card_le_card (union_subset inter_subset_left inter_subset_left))
      (thin _ hu _ hx _ hy ux uy xy)
  intro z hz zu
  have := a.lightCap hu hv thin hz zu py
  omega

def Exceptions (G : Finset (Finset n)) : Prop :=
  ∀ u ∈ G, 3 ≤ u.card → ∀ v ∈ G, v ≠ u → u.card < 2 * (u ∩ v).card →
    (3*(u ∩ v).card ≤ 2*u.card ∧ 2 ≤ (u \ v).card) ∨ ∃ p ∈ u \ v, Light G p

lemma Exceptions.feasible (h : Exceptions G) (rank : RankThree G) (thin : Thin G)
    (gen : Generates A G) (uc : IsUnionClosed A) (rare : Rare A)
    (hu : u ∈ G) (hc : 3 ≤ u.card) : ∃ W b, Plan G u W b := by
  by_cases small : ∀ v ∈ G, v ≠ u → 2*(u ∩ v).card ≤ u.card
  · exact ⟨_,_,unit_plan hc hu thin small⟩
  push Not at small
  obtain ⟨v,hv,ne,large⟩ := small
  have split := card_sdiff_add_card_inter u v
  rcases h u hu hc v hv ne large with ⟨hk,hl⟩|⟨p,py,lp⟩
  · obtain ⟨X,arms⟩ := two_arms rank thin hu hv ne (by omega) hl
    have := card_le_card arms.large
    exact ⟨_,_,arms.plan hu hv thin hl (by omega)⟩
  obtain ⟨X,arms⟩ := light_arms rank thin hu hv ne (by omega) lp py
  exact ⟨_,_,arms.light_plan hu hv thin (arms.two gen uc rare hu py) lp py⟩

theorem light_exceptions [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (rank : RankThree G) (thin : Thin G) (h : Exceptions G) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases rare : Rare A
  · exact weighted_three ha uc gen rank (fun _ hu hc ↦ h.feasible rank thin gen uc rare hu hc)
  unfold Rare at rare
  push Not at rare
  obtain ⟨i,hi⟩ := rare
  have h : (A.card:ℚ) ≤ 2*(A.filter (i ∈ ·)).card := by exact_mod_cast hi
  exact ⟨i,by linarith⟩

end
end FranklOverlap

#print axioms FranklOverlap.light_exceptions
