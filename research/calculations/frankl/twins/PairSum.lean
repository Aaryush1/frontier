import PairCells

/-!
# Four cells at one outside set
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights FranklOverlap
open scoped Classical
namespace FranklTwin
noncomputable section

variable {n : Type*} [DecidableEq n] {A G H : Finset (Finset n)}
variable {K U Y s t u v w x y z : Finset n} {a b c d i j : n}

variable {p q : Prop}

omit [DecidableEq n] in
lemma single_cost (B : Finset (Finset n)) (f : Finset n → ℤ) (cost : ℤ)
    (w : Prop) (hw : w ↔ B.Nonempty) (unique : ∀ x ∈ B, ∀ y ∈ B, x = y)
    (bound : ∀ x ∈ B, cost ≤ f x) :
    bit w * cost ≤ ∑ x ∈ B, f x := by
  by_cases z : w
  · obtain ⟨x,hx⟩ := hw.mp z
    have t := bound x hx
    have e : B = {x} := Subset.antisymm
      (fun y hy ↦ mem_singleton.mpr (unique y hy x hx)) (singleton_subset_iff.mpr hx)
    rwa [yes z,one_mul,e,sum_singleton]
  have e : B = ∅ := not_nonempty_iff_eq_empty.mp (mt hw.mpr z)
  rw [no z,zero_mul,e,sum_empty]

lemma Pair.sum_cell (h : Pair G K a b) (gen : Generates A G) (Y : Finset n) (p q : Prop) :
    let I := bit (p ∧ access G K a b Y q)
    let J := bit (q ∧ access G K b a Y p)
    bit (full A K a b Y p q) * (2 + I - 2 * bit p + J - 2 * bit q) +
    bit (low A G K a b Y p q) * (-2 + I + J) ≤
      ∑ s ∈ cell A K a b Y p q, combined G K a b s := by
  intro I J
  let B := cell A K a b Y p q
  let f := combined G K a b
  let good := B.filter (K ⊆ ·)
  let restB := B.filter (fun s ↦ ¬ K ⊆ s)
  let bad := restB.filter (fun s ↦ f s < 0)
  have lb (s : Finset n) (hs : s ∈ B) : supply G K b a s = J :=
    supply_cell (by rw [←cell_swap];exact hs : s ∈ cell A K b a Y q p)
  have high : bit (full A K a b Y p q) * (2 + I - 2 * bit p + J - 2 * bit q) ≤
      ∑ s ∈ good, f s := by
    apply single_cost
    · simp [full,good,B,Finset.Nonempty]
    · intro x hx y hy
      obtain ⟨bx,kx⟩ := mem_filter.mp hx
      obtain ⟨by',ky⟩ := mem_filter.mp hy
      exact Subset.antisymm ((cell_sub bx by').trans (union_subset ky (Subset.refl _)))
        ((cell_sub by' bx).trans (union_subset kx (Subset.refl _)))
    · intro x hx
      obtain ⟨bx,kx⟩ := mem_filter.mp hx
      have r := h.filled kx
      rw [lb _ bx,supply_cell bx,(cell_iff.mp bx).2.2.1,(cell_iff.mp bx).2.2.2] at r
      exact r
  have hm (x : Finset n) : x ∈ bad ↔ x ∈ B ∧ ¬K ⊆ x ∧ f x < 0 := by
    simp [bad,restB,and_assoc]
  have lo : bit (low A G K a b Y p q) * (-2 + I + J) ≤
      ∑ s ∈ bad, f s := by
    apply single_cost
    · simp [low,Finset.Nonempty,hm,B,f]
    · intro x hx y hy
      obtain ⟨bx,kx,lx⟩ := (hm _).mp hx
      obtain ⟨by',ky,ly⟩ := (hm _).mp hy
      exact Subset.antisymm (h.incomplete gen ly (cell_iff.mp bx).1 (cell_sub bx by') kx)
        (h.incomplete gen lx (cell_iff.mp by').1 (cell_sub by' bx) ky)
    · intro x hx
      obtain ⟨bx,kx,_⟩ := (hm _).mp hx
      have r := h.missing kx
      rw [lb _ bx,supply_cell bx] at r
      exact r
  have other : (∑ x ∈ restB.filter (fun x ↦ ¬ f x < 0), f x) ≥ 0 :=
    sum_nonneg (fun _ h' ↦ le_of_not_gt (mem_filter.mp h').2)
  change _ ≤ ∑ s ∈ B, f s
  rw [←sum_filter_add_sum_filter_not B (K ⊆ ·)]
  change _ ≤ (∑ s ∈ good, f s) + ∑ s ∈ restB, f s
  rw [←sum_filter_add_sum_filter_not restB (fun s ↦ f s < 0)]
  exact add_le_add high (le_add_of_le_of_nonneg lo other)

lemma four (A : Finset (Finset n)) (K : Finset n) (a b : n) (Y : Finset n)
    (f : Finset n → ℤ) :
    (∑ s ∈ A.filter (base K a b · = Y), f s) =
      (∑ s ∈ cell A K a b Y False False, f s) + (∑ s ∈ cell A K a b Y True False, f s) +
      (∑ s ∈ cell A K a b Y False True, f s) + (∑ s ∈ cell A K a b Y True True, f s) := by
  simp only [cell,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases h : base K a b s = Y <;> by_cases i : a ∈ s <;> by_cases j : b ∈ s <;>
    simp [i,j,h]

end
end FranklTwin

#print axioms FranklTwin.Pair.sum_cell
