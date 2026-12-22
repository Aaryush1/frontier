import FiveRootShare
import SquareRootBoard
import SquarePrices

/-! # A common divisor for all visible points of a rooted cell -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

def panel (v : Tile) (f : n → ℕ) (x : Finset n) (Y : Finset (Finset n)) (k : ℕ) : Panel :=
  ⟨v,code f (roots x Y),code f (lost x Y),k⟩

structure Rooted (A G : Finset (Finset n)) (x t : Finset n)
    (v : Tile) (f : n → ℕ) (k : ℕ) : Prop where
  ny : (Rest (rows A x t)).Nonempty
  nr : (roots x (rows A x t)).Nonempty
  bounds : Limits (panel v f x (rows A x t) k)
  marked : Marked A G x t → 2 ≤ k
  lower : ∀ p ∈ x, Seen A x t p → k ≤ (fans A G t p).card
  exact : (Proper (rows A x t) x).Nonempty →
    ∀ p ∈ x, Seen A x t p → k = (fans A G t p).card

lemma root_lost (c : Base A G P h) (gx : x ∈ G) (ht : t ∈ outputs A x)
    (v : Valid x (rows A x t) U D h) (ny : (Rest (rows A x t)).Nonempty)
    (nr : (roots x (rows A x t)).Nonempty) (np : (Proper (rows A x t) x).Nonempty)
    (pr : p ∈ roots x (rows A x t)) :
    Lost A t p = lost x (rows A x t) := by
  have px := (mem_filter.mp pr).1
  ext q
  constructor
  · intro hq
    obtain ⟨s,hs,qs⟩ := mem_biUnion.mp hq
    have ms := row_mem (inputs_in_cell c.uc (c.gen.1 gx) (outputs_mem.mp ht).2 px hs)
    exact lost_in v ms qs
  intro hq
  obtain ⟨y,hy,qy⟩ := proper_covers v ny nr np hq
  have hi := (root_input_iff v ny nr (proper_sub hy)).mpr ⟨pr,hy⟩
  obtain ⟨s,hs,rfl⟩ := mem_image.mp (proper_sub hy)
  exact mem_biUnion.mpr ⟨s,mem_filter.mpr
    ⟨(cell_mem.mp hs).1,(row_input px hs ht).mp hi⟩,qy⟩

lemma root_senders (c : Base A G P h) (gx : x ∈ G) (ht : t ∈ outputs A x)
    (v : Valid x (rows A x t) U D h) (ny : (Rest (rows A x t)).Nonempty)
    (nr : (roots x (rows A x t)).Nonempty) (np : (Proper (rows A x t) x).Nonempty) :
    senders A t (lost x (rows A x t)) = roots x (rows A x t) := by
  ext p
  constructor
  · intro hp
    have px := (mem_filter.mp (Minor.sender_data hp).2.2).1
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨ha,ex,_,_⟩ := group_data he
    have hs : e.2 ∈ cell A x t :=
      inputs_in_cell c.uc (c.gen.1 gx) (outputs_mem.mp ht).2 px (mem_filter.mpr ⟨ha,ex⟩)
    exact ((root_input_iff v ny nr (row_mem hs)).mp ((row_input px hs ht).mpr ex)).1
  intro pr
  have px := (mem_filter.mp pr).1
  have nd : (Inputs A p t).Nonempty := by
    rw [←card_pos,←row_degree c gx px ht,root_count v ny nr,if_pos pr]
    exact card_pos.mpr np
  obtain ⟨s,hs⟩ := nd
  rw [←root_lost c gx ht v ny nr np pr]
  exact (input_sender (act_of_point (c.gen.1 gx) px) hs).2


lemma root_count_one (c : Base A G P h) (gx : x ∈ G) (ht : t ∈ outputs A x)
    (px : p ∈ x) (seen : Seen A x t p)
    (full : (Lost A t p).card = 5) : (fans A G t p).card = 1 := by
  have sub (z) (gz : z ∈ G) (pz : p ∈ z) (zt : z ⊆ t) : Lost A t p = z := by
    refine eq_of_subset_of_card_le ?_ (by rw [full];exact c.small _ gz)
    intro q hq
    exact requires c.uc hq (c.gen.1 gz) zt pz
  have eq := sub _ gx px (outputs_mem.mp ht).2
  refine card_eq_one.mpr ⟨x,Subset.antisymm ?_ (singleton_subset_iff.mpr
    (fan_mem.mpr ⟨gx,px,(outputs_mem.mp ht).2,seen⟩))⟩
  intro z hz
  obtain ⟨gz,pz,zt,_⟩ := fan_mem.mp hz
  exact mem_singleton.mpr ((sub _ gz pz zt).symm.trans eq)


variable (d : Cell A G P h w x t v f)
include d

lemma Cell.lost_iff (px : p ∈ x) : p ∈ lost x (rows A x t) ↔ Seen A x t p :=
  mem_filter.trans ((and_iff_right px).trans (row_seen (d.xt px)).symm)

lemma Cell.same_root (ny : (Rest (rows A x t)).Nonempty)
    (nr : (roots x (rows A x t)).Nonempty)
    (pr : p ∈ roots x (rows A x t)) (ql : q ∈ lost x (rows A x t)) :
    fans A G t q = fans A G t p := by
  by_cases np : (Proper (rows A x t) x).Nonempty
  · apply fan_lost d.base
    rw [root_lost d.base d.gx d.ht d.valid ny nr np pr]
    exact ql
  have eq := (root_top_iff d.valid ny nr).mp (bare_root_top d.valid ny nr np ql)
  have e : p = q := mem_singleton.mp (eq ▸ pr)
  rw [e]

lemma Cell.pick_root (ny : (Rest (rows A x t)).Nonempty)
    (nr : (roots x (rows A x t)).Nonempty) : ∃ k, Rooted A G x t v f k := by
  obtain ⟨p,pr⟩ := nr
  have nr : (roots x (rows A x t)).Nonempty := ⟨p,pr⟩
  have px := (mem_filter.mp pr).1
  have pl := lost_in d.valid (root_mem d.valid ny nr) pr
  have seen := (d.lost_iff px).mp pl
  have nd (np : (Proper (rows A x t) x).Nonempty) : (Inputs A p t).Nonempty := by
    rw [←card_pos,←row_degree d.base d.gx px d.ht,root_count d.valid ny nr,if_pos pr]
    exact card_pos.mpr np
  have src : Source A t p := by
    by_cases np : (Proper (rows A x t) x).Nonempty
    · exact .inl (nd np)
    exact .inr ((row_top px d.ht).mp (bare_root_top d.valid ny nr np pl))
  have pos := fan_pos d.gx px d.xt seen
  let k := min (fans A G t p).card 4
  refine ⟨k,ny,nr,⟨le_min pos (by decide),min_le_right _ _,?_,?_⟩,?_,?_,?_⟩
  · intro own
    change v.own ≠ 0 at own
    rw [d.m.own] at own
    have np : (priv G x).Nonempty := nonempty_iff_ne_empty.mpr fun he => own (by rw [he,code_zero])
    obtain ⟨q,hq⟩ := np
    have ql := lost_in d.valid (root_mem d.valid ny nr) (d.valid.rare hq)
    obtain ⟨qx,nq⟩ := mem_filter.mp hq
    have le := card_le_card (fans_subset A G t q)
    rw [d.base.private_eq d.gx qx nq,card_singleton,d.same_root ny nr pr ql] at le
    change min (fans A G t p).card 4 = 1
    omega
  · intro full
    change v.s.count (code f (lost x (rows A x t))) = 5 at full
    rw [d.m.lab.count lost_sub] at full
    have np : (Proper (rows A x t) x).Nonempty := by
      by_contra ne
      have sub : lost x (rows A x t) ⊆ {p} := by
        intro q ql
        have e := (root_top_iff d.valid ny nr).mp (bare_root_top d.valid ny nr ne ql)
        exact mem_singleton.mpr (mem_singleton.mp (e ▸ pr)).symm
      have hh := card_le_card sub
      rw [full,card_singleton] at hh
      omega
    rw [←root_lost d.base d.gx d.ht d.valid ny nr np pr] at full
    change min (fans A G t p).card 4 = 1
    rw [root_count_one d.base d.gx d.ht px seen full]
    decide
  · intro mk
    exact le_min (mk p px seen src) (by decide)
  · intro q qx qs
    rw [d.same_root ny nr pr ((d.lost_iff qx).mpr qs)]
    exact min_le_left _ _
  intro np q qx qs
  obtain ⟨s,hs⟩ := nd np
  rw [d.same_root ny nr pr ((d.lost_iff qx).mpr qs)]
  exact min_eq_left (fan_four d.base d.atop hs)

variable {k : ℕ}
variable (r : Rooted A G x t v f k)
include r

lemma Cell.framed : Framed (panel v f x (rows A x t) k).frame (codes f (rows A x t)) := by
  rw [Panel.frame,panel]
  dsimp only
  rw [d.m.own]
  exact d.m.lab.framed d.valid r.ny r.nr (.inl rfl)

lemma Cell.optional (pl : p ∈ lost x (rows A x t)) (pr : p ∉ roots x (rows A x t)) :
    Token A G t p := by
  obtain ⟨q,qr⟩ := r.nr
  obtain ⟨_,y,hy,py⟩ := mem_filter.mp pl
  have yn : y.Nonempty := ⟨p,py⟩
  have ynr : y ≠ roots x (rows A x t) := fun e => pr (e ▸ py)
  have mp : y ∈ Proper (rows A x t) x :=
    mem_filter.mpr ⟨rest_mem.mpr ⟨hy,yn⟩,.inl ynr⟩
  have hit : Hit (rows A x t) q p :=
    ⟨y,hy,(root_input_iff d.valid r.ny r.nr hy).mpr ⟨qr,mp⟩,py⟩
  refine hit_token d.base d.ht hit ?_
  rintro ⟨z,hz,hi,_⟩
  exact pr ((root_input_iff d.valid r.ny r.nr hz).mp hi).1

end
end FranklSquare
#print axioms FranklSquare.Cell.pick_root
#print axioms FranklSquare.Cell.optional

