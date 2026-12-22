import SquareRoots

/-! # Admissible width of a short generator in a rooted panel -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

set_option maxHeartbeats 550000
variable {k : ℕ}

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.width (k : ℕ) (gz : z ∈ G) (cz : (z ∩ P).card = 3) :
    (lost x (rows A x t) ∩ z).card ≤ (panel v f x (rows A x t) k).width := by
  let B := lost x (rows A x t)
  let S := x ∩ shorts G P
  have sy : B ⊆ x := lost_sub
  have ss : S ⊆ x := inter_subset_left
  rw [panel,Panel.width]
  rw [plus_eq,←d.m.lab.range_eq,sum_image d.m.lab.inj]
  simp only [sum_boole,Nat.cast_id]
  apply le_trans (card_sdiff_add_card_inter (B ∩ z) S).symm.le
  refine Nat.add_le_add (card_le_card ?_) (le_min ?_ ?_)
  · intro p hp
    obtain ⟨bp,np⟩ := mem_sdiff.mp hp
    obtain ⟨pb,pz⟩ := mem_inter.mp bp
    have px := sy pb
    have nh : ¬Short G P p := fun e => np (mem_inter.mpr ⟨px,mem_shorts.mpr e⟩)
    rw [mem_filter,Bool.and_eq_true,Bool.and_eq_true,d.m.lab.inj.at_point lost_sub px,
      d.m.usable_eq d.base d.gx px,Bool.not_eq_true',←Bool.not_eq_true,d.m.fast px]
    exact ⟨px,⟨pb,short_usable d.base gz cz pz⟩,nh⟩
  · rw [←cz]
    refine card_le_card (inter_subset_inter inter_subset_right ?_)
    exact inter_subset_right.trans (filter_subset _ _)
  rw [d.m.short,←d.m.lab.inj.inter sy ss,d.m.lab.count (inter_subset_left.trans sy)]
  exact card_le_card (inter_subset_inter inter_subset_left Subset.rfl)

variable (r : Rooted A G x t v f k)
include r

lemma Cell.sender (pr : p ∈ roots x (rows A x t)) (ne : (Inputs A p t).Nonempty) :
    p ∈ senders A t (lost x (rows A x t)) ∧
    senders A t (lost x (rows A x t)) = roots x (rows A x t) := by
  have px := (mem_filter.mp pr).1
  have np : (Proper (rows A x t) x).Nonempty := by
    have eq := (row_degree d.base d.gx px d.ht).symm.trans (root_count d.valid r.ny r.nr)
    rw [if_pos pr] at eq
    exact card_pos.mp (eq ▸ card_pos.mpr ne)
  have e := root_senders d.base d.gx d.ht d.valid r.ny r.nr np
  exact ⟨e.symm ▸ pr,e⟩

lemma Cell.cap (pr : p ∈ roots x (rows A x t)) (gz : z ∈ G) (cz : (z ∩ P).card = 3) :
    (Minor.rows A p t z).card ≤ (panel v f x (rows A x t) k).cap := by
  by_cases ne : (Minor.rows A p t z).Nonempty
  · obtain ⟨s,hs⟩ := ne
    obtain ⟨se,eq⟩ := d.sender r pr ⟨s,(mem_filter.mp hs).1⟩
    have hsub := (code_data d.base d.atop se hs).2
    have rz : roots x (rows A x t) ⊆ z := by
      rw [←eq]
      exact (hsub.1.trans hsub.2.1).trans inter_subset_right
    have he := d.m.fits d.base d.gx gz cz FranklFive.M.roots_sub rz
    have bound := FranklSquare.count d.base d.atop se (d.width k gz cz)
    rw [eq] at bound
    rw [panel,Panel.cap]
    rw [if_pos he,d.m.lab.count FranklFive.M.roots_sub]
    exact bound
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  exact Nat.zero_le _

end
end FranklSquare
#print axioms FranklSquare.Cell.cap

