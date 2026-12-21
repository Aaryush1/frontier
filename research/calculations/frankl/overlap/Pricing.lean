import Opposite

/-!
# Charging by the sizes of the opposite parts
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}

variable {X Y z : Finset n}

def charge (X Y : Finset n) : Weights n :=
  fun _ i ↦ (if i ∈ X then Y.card else 0) + (if i ∈ Y then X.card else 0)

lemma evaluate (u z X Y : Finset n) :
    mass (charge X Y) u z = (z ∩ X).card * Y.card + (z ∩ Y).card * X.card := by
  simp [charge,mass,sum_add_distrib]

lemma Arms.in_u (a : Arms G u v X Y) : X ⊆ u ∧ Y ⊆ u :=
  ⟨Subset.trans a.large inter_subset_left, a.other ▸ sdiff_subset⟩

lemma Arms.no_common (a : Arms G u v X Y) : Disjoint X Y := by
  apply disjoint_left.mpr
  intro i ix iy
  have h := (mem_inter.mp (a.large ix)).2
  rw [a.other] at iy
  exact (mem_sdiff.mp iy).2 h

lemma Arms.full (a : Arms G u v X Y) :
    mass (charge X Y) u u = 2 * (Y.card * X.card) := by
  rw [evaluate,inter_eq_right.mpr a.in_u.1,inter_eq_right.mpr a.in_u.2,mul_comm X.card,two_mul]

lemma Arms.overlap (a : Arms G u v X Y) (z : Finset n) :
    mass (charge X Y) u (u ∩ z) =
      (z ∩ X).card * Y.card + (z ∩ Y).card * X.card := by
  have h (P : Finset n) (hp : P ⊆ u) : u ∩ z ∩ P = z ∩ P := by
    rw [inter_assoc,inter_eq_right.mpr (Subset.trans inter_subset_right hp)]
  rw [evaluate,h X a.in_u.1,h Y a.in_u.2]

lemma Arms.floor (a : Arms G u v X Y) (hz : z ∈ G) (h : (u ∩ z).Nonempty) :
    Y.card ≤ mass (charge X Y) u (u ∩ z) := by
  rw [a.overlap,inter_comm z X,inter_comm z Y]
  rcases a.active z hz h with e|e
  · exact le_add_right (Nat.le_mul_of_pos_left _ (card_pos.mpr e))
  exact le_add_left (a.size.trans (Nat.le_mul_of_pos_left _ (card_pos.mpr e)))

lemma Arms.peak (a : Arms G u v X Y) (hu : u ∈ G) (hv : v ∈ G)
    (thin : Thin G) (hz : z ∈ G) (zu : z ≠ u) :
    mass (charge X Y) u (u ∩ z) ≤ Y.card * X.card := by
  rw [a.overlap]
  by_cases zv : z = v
  · subst z
    have dis : v ∩ Y = ∅ := by ext; simp [a.other]
    rw [dis,card_empty,zero_mul,add_zero,mul_comm]
    exact Nat.mul_le_mul_left _ (card_le_card inter_subset_right)
  by_cases sub : Y ⊆ z
  · rw [inter_comm z X,a.missing z hz zu zv sub,card_empty,zero_mul,zero_add]
    exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
  have hzX : (z ∩ X).card ≤ 1 := by
    rw [inter_comm]
    exact le_trans (card_le_card (inter_subset_inter a.large (Subset.refl _)))
      (thin u hu v hv z hz (Ne.symm a.huv) (Ne.symm zu) (Ne.symm zv))
  have hzY : (z ∩ Y).card < Y.card :=
    card_lt_card ⟨inter_subset_right, fun hs ↦ sub (Subset.trans hs inter_subset_left)⟩
  have hi := Nat.mul_le_mul_right X.card (show (z ∩ Y).card + 1 ≤ Y.card from hzY)
  rw [Nat.add_mul,one_mul] at hi
  have hj := Nat.mul_le_mul_right Y.card hzX
  rw [one_mul] at hj
  have := a.size
  omega

end
end FranklOverlap
