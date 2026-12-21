import Proportion
import GraphTriples

/-!
# A point of lower multiplicity in the smaller part
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}

variable {X Y z : Finset n} {p : n}

def Light (G : Finset (Finset n)) (p : n) := (G.filter (p ∈ ·)).card ≤ 2

lemma Light.unique (lp : Light G p) (hu : u ∈ G) (hv : v ∈ G) (hz : z ∈ G)
    (pu : p ∈ u) (pv : p ∈ v) (pz : p ∈ z) (vu : v ≠ u) (zu : z ≠ u) :
    z = v := by
  by_contra ne
  have sub : {z,v,u} ⊆ G.filter (p ∈ ·) :=
    insert_subset (mem_filter.mpr ⟨hz,pz⟩) (insert_subset (mem_filter.mpr ⟨hv,pv⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hu,pu⟩)))
  have le := (card_le_card sub).trans lp
  simp [ne,zu,vu] at le

lemma light_arms (rank : RankThree G) (thin : Thin G)
    (hu : u ∈ G) (hv : v ∈ G) (ne : v ≠ u)
    (hh : (u \ v).card < (u ∩ v).card) (lp : Light G p) (py : p ∈ u \ v) :
    ∃ X, Arms G u v X (u \ v) := by
  apply arms_of_heavy rank thin hu hv ne hh _ (card_pos.mpr ⟨_,py⟩)
  exact fun _ hz zu _ hs _ hw wu _ ht ↦
    lp.unique hu hz hw (mem_sdiff.mp py).1 (hs py) (ht py) zu wu

lemma Arms.two (a : Arms G u v X Y) (gen : Generates A G) (uc : IsUnionClosed A)
    (rare : Rare A) (hu : u ∈ G) (py : p ∈ Y) : 2 ≤ X.card := by
  have := a.size
  have pos := card_pos.mpr (show Y.Nonempty from ⟨p,py⟩)
  by_contra! lt
  have hx : X.card = 1 := by omega
  have hy : Y.card = 1 := by omega
  obtain ⟨q,hq⟩ := card_eq_one.mp hx
  obtain ⟨r,hr⟩ := card_eq_one.mp hy
  have xq : q ∈ X := by simp [hq]
  have yr : r ∈ Y := by simp [hr]
  apply FranklTransversal.no_two_hits uc rare (gen.1 hu) (a.in_u.1 xq) (a.in_u.2 yr)
  intro s hs i hi iu
  obtain ⟨z,hz,iz,sub⟩ := gen.2 _ hs _ hi
  rcases a.active z hz ⟨i,mem_inter.mpr ⟨iu,iz⟩⟩ with ⟨j,hj⟩|⟨j,hj⟩
  · obtain ⟨jx,jz⟩ := mem_inter.mp hj
    have : j = q := mem_singleton.mp (hq ▸ jx)
    exact .inl (this ▸ sub jz)
  obtain ⟨jy,jz⟩ := mem_inter.mp hj
  have : j = r := mem_singleton.mp (hr ▸ jy)
  exact .inr (this ▸ sub jz)

def pointWeight (p : n) (X Y : Finset n) : Weights n := fun _ i ↦
  ((if i ∈ X then 1 else 0) + (if i ∈ Y then 1 else 0)) +
  (if i = p then X.card - Y.card else 0)

lemma point_eval (u z X Y : Finset n) (p : n) :
    mass (pointWeight p X Y) u z = (z ∩ X).card + (z ∩ Y).card +
      (if p ∈ z then X.card - Y.card else 0) := by
  simp [pointWeight,mass,sum_add_distrib]

lemma Arms.total (a : Arms G u v X Y) (py : p ∈ Y) :
    mass (pointWeight p X Y) u u = 2 * X.card := by
  rw [point_eval,inter_eq_right.mpr a.in_u.1,inter_eq_right.mpr a.in_u.2,if_pos (a.in_u.2 py)]
  have := a.size
  omega

lemma Arms.lightCap (a : Arms G u v X Y) (hu : u ∈ G) (hv : v ∈ G)
    (thin : Thin G) (hz : z ∈ G) (zu : z ≠ u) (py : p ∈ Y) :
    mass (pointWeight p X Y) u (u ∩ z) ≤ X.card := by
  apply le_trans (below _ _ inter_subset_right)
  rw [point_eval]
  by_cases zv : z = v
  · subst z
    have h : p ∉ v := (mem_sdiff.mp (show p ∈ u \ v by rw [← a.other];exact py)).2
    have dis : v ∩ Y = ∅ := by ext; simp [a.other]
    rw [dis,card_empty,if_neg h,add_zero,add_zero]
    exact card_le_card inter_subset_right
  have := a.size
  by_cases sub : Y ⊆ z
  · rw [inter_comm z X,a.missing z hz zu zv sub,card_empty,inter_eq_right.mpr sub]
    split <;> omega
  have hzX : (z ∩ X).card ≤ 1 := by
    rw [inter_comm]
    exact le_trans (card_le_card (inter_subset_inter a.large (Subset.refl _)))
      (thin u hu v hv z hz (Ne.symm a.huv) (Ne.symm zu) (Ne.symm zv))
  have hzY : (z ∩ Y).card < Y.card :=
    card_lt_card ⟨inter_subset_right, fun hs ↦ sub (Subset.trans hs inter_subset_left)⟩
  split <;> omega

end
end FranklOverlap
