import LightPoint

/-!
# Only points with an additional neighbor missing the smaller part are compulsory
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}

variable {X Y z : Finset n} {p : n}

def forced (G : Finset (Finset n)) (u v : Finset n) : Finset n :=
  (u ∩ v).filter fun i ↦ ∃ z ∈ G, z ≠ v ∧ i ∈ z ∧ (u \ v) ∩ z = ∅

lemma Arms.trim (a : Arms G u v X Y) (h : 0 < Y.card)
    (budget : (forced G u v).card ≤ 2 * Y.card) :
    ∃ P, Arms G u v P Y ∧ P.card ≤ 2 * Y.card := by
  let Q := X ∩ forced G u v
  let k := min X.card (2 * Y.card)
  have hq : Q.card ≤ k :=
    le_min (card_le_card inter_subset_left) ((card_le_card inter_subset_right).trans budget)
  obtain ⟨P,sub,px,hp⟩ := exists_subsuperset_card_eq (show Q ⊆ X from inter_subset_left)
    hq (min_le_left _ _)
  have le := a.size
  unfold k at hp
  have hy : Y.card ≤ P.card := by omega
  refine ⟨P,⟨a.huv,Subset.trans px a.large,a.other,hy,?_,?_⟩,by omega⟩
  · intro z hz hit
    by_cases zv : z = v
    · subst z
      have non := card_pos.mp (h.trans_le hy)
      exact .inl (non.mono (subset_inter (Subset.refl _)
        (Subset.trans (Subset.trans px a.large) inter_subset_right)))
    by_cases he : (Y ∩ z).Nonempty
    · exact .inr he
    obtain ⟨i,hi⟩ := (a.active z hz hit).resolve_right he
    obtain ⟨ix,iz⟩ := mem_inter.mp hi
    have dis : (u \ v) ∩ z = ∅ := by rw [←a.other];exact not_nonempty_iff_eq_empty.mp he
    have key : i ∈ forced G u v :=
      mem_filter.mpr ⟨a.large ix,z,hz,zv,iz,dis⟩
    exact .inl ⟨i,mem_inter.mpr ⟨sub (mem_inter.mpr ⟨ix,key⟩),iz⟩⟩
  intro z hz zu zv hs
  refine Subset.antisymm ?_ (empty_subset _)
  rw [←a.missing z hz zu zv hs]
  exact inter_subset_inter px (Subset.refl _)

def Flexible (G : Finset (Finset n)) : Prop :=
  ∀ u ∈ G, 3 ≤ u.card → ∀ v ∈ G, v ≠ u → u.card < 2 * (u ∩ v).card →
    ((forced G u v).card ≤ 2 * (u \ v).card ∧ 2 ≤ (u \ v).card) ∨ ∃ p ∈ u \ v, Light G p

lemma Exceptions.flexible (h : Exceptions G) : Flexible G := by
  intro u hu hc v hv ne hq
  rcases h u hu hc v hv ne hq with ⟨hk,hl⟩|ex
  · left
    have := card_sdiff_add_card_inter u v
    refine ⟨(card_le_card (show forced G u v ⊆ u ∩ v from filter_subset _ _)).trans ?_,hl⟩
    omega
  exact .inr ex

lemma Flexible.feasible (h : Flexible G) (rank : RankThree G) (thin : Thin G)
    (gen : Generates A G) (uc : IsUnionClosed A) (rare : Rare A)
    (hu : u ∈ G) (hc : 3 ≤ u.card) : ∃ W b, Plan G u W b := by
  by_cases small : ∀ v ∈ G, v ≠ u → 2*(u ∩ v).card ≤ u.card
  · exact ⟨_,_,unit_plan hc hu thin small⟩
  push Not at small
  obtain ⟨v,hv,ne,large⟩ := small
  have split := card_sdiff_add_card_inter u v
  rcases h u hu hc v hv ne large with ⟨hk,hl⟩|⟨p,py,lp⟩
  · obtain ⟨X,arms⟩ := two_arms rank thin hu hv ne (by omega) hl
    obtain ⟨P,B,hmax⟩ := arms.trim (by omega) hk
    exact ⟨_,_,B.plan hu hv thin hl hmax⟩
  obtain ⟨X,arms⟩ := light_arms rank thin hu hv ne (by omega) lp py
  exact ⟨_,_,arms.light_plan hu hv thin (arms.two gen uc rare hu py) lp py⟩

theorem flexible [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (rank : RankThree G) (thin : Thin G) (h : Flexible G) :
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

#print axioms FranklOverlap.flexible
