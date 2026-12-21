import Allowance
/-!
# Credit for minimal nonempty residuals
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}

lemma Plan.credit_data (p : Plan G u W b) (rank : RankThree G)
    (hu : u ∈ G) (pos : 0 < credit G u s) :
    (u \ s).Nonempty ∧ 2 * mass W u (u \ s) ≤ mass W u u ∧
    (credit G u s = 1 ∨ (credit G u s = 2 ∧ mass W u (u \ s) ≤ b ∧ Fresh G u s)) ∧
    (b < mass W u (u \ s) → Fresh G u s) := by
  have c : Clean G u s := by by_contra h; simp [credit,h] at pos
  rw [credit,if_pos c] at pos ⊢
  let C := G.filter (Parent s u)
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨gx,pa⟩ := mem_filter.mp hx
  have sub : u \ s ⊆ u ∩ x := subset_inter sdiff_subset pa.sub
  have bound := p.cap gx (Ne.symm pa.ne) sdiff_subset pa.sub
  refine ⟨pa.1,bound,?_⟩
  have large (big : b < mass W u (u \ s)) {y} (gy : y ∈ G) (uy : u ≠ y)
      (sy : u \ s ⊆ y) : y = x := by
    by_contra h
    have high : mass W u (u \ s) ≤ b :=
      (below W u (subset_inter sub sy)).trans (p.triple _ gx _ gy pa.ne uy (Ne.symm h))
    omega
  have fresh (big : b < mass W u (u \ s)) : Fresh G u s := by
    refine ⟨c,?_⟩
    intro y gy eq
    by_contra ne
    have yx := large big gy (Ne.symm ne) (by rw [← eq]; exact sdiff_subset)
    exact ne_of_ssubset pa.2 (yx ▸ eq.symm)
  refine ⟨?_,fresh⟩
  by_cases big : b < mass W u (u \ s)
  · left
    apply card_eq_one.mpr
    refine ⟨x,Subset.antisymm ?_ (singleton_subset_iff.mpr hx)⟩
    intro y hy
    obtain ⟨gy,py⟩ := mem_filter.mp hy
    exact mem_singleton.mpr (large big gy py.ne py.sub)
  obtain ⟨p,hp'⟩ := pa.1
  let D := G.filter (p ∈ ·)
  have hD : D.card ≤ 3 := rank p
  have sub' : insert u C ⊆ D := by
    apply insert_subset (mem_filter.mpr ⟨hu,(mem_sdiff.mp hp').1⟩)
    intro y hy
    obtain ⟨gy,py⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨gy,py.sub hp'⟩
  have miss {y} (eq : y \ s = u \ s) : y ∉ C := by
    intro h
    exact ne_of_ssubset (mem_filter.mp h).2.2 eq.symm
  have cap := card_le_card sub'
  rw [card_insert_of_notMem (miss rfl)] at cap
  change C.card = 1 ∨ (C.card = 2 ∧ _)
  change 0 < C.card at pos
  by_cases eq : C.card = 1
  · exact Or.inl eq
  right
  refine ⟨by omega,by omega,c,?_⟩
  intro y gy ey
  by_contra ney
  have my : y ∉ insert u C := by simp [ney,miss ey]
  have py : p ∈ y := (mem_sdiff.mp (show p ∈ y \ s by rw [ey]; exact hp')).1
  have cap' := card_le_card (insert_subset (show y ∈ D from mem_filter.mpr ⟨gy,py⟩) sub')
  rw [card_insert_of_notMem my,card_insert_of_notMem (miss rfl)] at cap'
  omega

end
end FranklOverlap
