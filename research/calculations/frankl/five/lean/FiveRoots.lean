import FiveMarks

/-!
# A common nonempty deficit

By intersection closure the common part of the nonempty deficits
belongs to the family as soon as it is nonempty. Every point in it
has exactly the same inputs, and each participating point then sees
exactly the same supports.
-/

namespace FranklFive
open Finset UnionClosed FranklGraph FranklTransversal FranklFour
open FranklQuartic (Shared)
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}

def Rest (Y : Finset (Finset n)) := Y.erase ∅

def Proper (Y : Finset (Finset n)) (x : Finset n) :=
  (Rest Y).filter (fun y => y ≠ roots x Y ∨ (roots x Y).card ≠ 1)

omit [DecidableEq n] in
lemma root_in (hy : y ∈ Y) (hn : y.Nonempty) : roots x Y ⊆ y :=
  fun _ hp => (mem_filter.mp hp).2 _ hy hn

lemma root_mem (v : Valid x Y U D h) (ny : (Rest Y).Nonempty) (nr : (roots x Y).Nonempty) :
    roots x Y ∈ Y := by
  obtain ⟨y,hy,low⟩ := exists_min_image (Rest Y) card ny
  obtain ⟨ne,hy⟩ := mem_erase.mp hy
  have ry := root_in (x:=x) hy (nonempty_iff_ne_empty.mpr ne)
  have yr : y ⊆ roots x Y := by
    intro p py
    refine mem_filter.mpr ⟨v.rows _ hy py,?_⟩
    intro z hz nz
    have yn : (y ∩ z).Nonempty := nr.mono (subset_inter ry (root_in hz nz))
    have hh := low _ (mem_erase.mpr ⟨yn.ne_empty,v.meet _ hy _ hz⟩)
    have eq := eq_of_subset_of_card_le inter_subset_left hh
    exact (mem_inter.mp (show p ∈ y ∩ z from eq.symm ▸ py)).2
  rwa [Subset.antisymm ry yr]

lemma lost_in (v : Valid x Y U D h) (hy : y ∈ Y) : y ⊆ lost x Y :=
  fun _ hp => mem_filter.mpr ⟨v.rows _ hy hp,y,hy,hp⟩

lemma root_top_iff (v : Valid x Y U D h) (ny : (Rest Y).Nonempty)
    (nr : (roots x Y).Nonempty) : {p} ∈ Y ↔ roots x Y = {p} := by
  constructor
  · intro hp
    exact eq_of_subset_of_card_le (root_in hp (singleton_nonempty p))
      (by rw [card_singleton];exact card_pos.mpr nr)
  intro he
  exact he ▸ root_mem v ny nr

lemma root_input_iff (v : Valid x Y U D h) (ny : (Rest Y).Nonempty)
    (nr : (roots x Y).Nonempty) (hy : y ∈ Y) :
    InputAt Y p y ↔ p ∈ roots x Y ∧ y ∈ Proper Y x := by
  constructor
  · rintro ⟨py,ne,hz⟩
    have ye : y.Nonempty := ⟨p,py⟩
    have pr := hz _ (root_mem v ny nr) nr (root_in hy ye)
    refine ⟨pr,mem_filter.mpr ⟨mem_erase.mpr ⟨ye.ne_empty,hy⟩,?_⟩⟩
    by_cases e : y = roots x Y
    · refine .inr fun h => ne (e.trans ?_)
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr pr) (by rw [card_singleton,h])).symm
    exact .inl e
  rintro ⟨pr,mp⟩
  obtain ⟨me,mo⟩ := mem_filter.mp mp
  have yn := nonempty_iff_ne_empty.mpr (mem_erase.mp me).1
  refine ⟨root_in hy yn pr,?_,fun _ hz hn _ => root_in hz hn pr⟩
  intro he
  have eq := (root_top_iff v ny nr).mp (he ▸ hy)
  exact mo.elim (fun e => e (he.trans eq.symm)) (fun e => e (by rw [eq,card_singleton]))

lemma root_count (v : Valid x Y U D h) (ny : (Rest Y).Nonempty)
    (nr : (roots x Y).Nonempty) :
    degree Y p = if p ∈ roots x Y then (Proper Y x).card else 0 := by
  have e : Y.filter (InputAt Y p) = if p ∈ roots x Y then Proper Y x else ∅ := by
    ext y
    by_cases hy : y ∈ Y
    · by_cases e : p ∈ roots x Y <;>
        simp [hy,root_input_iff v ny nr hy,e]
    have hn : y ∉ Proper Y x := fun he => hy (mem_erase.mp (mem_filter.mp he).1).2
    split <;> simp [hy,hn]
  rw [degree,e]
  split <;> simp

lemma proper_sub (hy : y ∈ Proper Y x) : y ∈ Y :=
  (mem_erase.mp (mem_filter.mp hy).1).2

lemma proper_covers (_v : Valid x Y U D h) (_ny : (Rest Y).Nonempty)
    (_nr : (roots x Y).Nonempty) (np : (Proper Y x).Nonempty) (hq : q ∈ lost x Y) :
    ∃ y ∈ Proper Y x, q ∈ y := by
  obtain ⟨_,y,hy,qy⟩ := mem_filter.mp hq
  by_cases ne : y ≠ roots x Y
  · exact ⟨_,mem_filter.mpr ⟨mem_erase.mpr ⟨(show y.Nonempty from ⟨q,qy⟩).ne_empty,hy⟩,
      Or.inl ne⟩,qy⟩
  obtain ⟨z,hz⟩ := np
  have zn := nonempty_iff_ne_empty.mpr (mem_erase.mp (mem_filter.mp hz).1).1
  refine ⟨z,hz,root_in (x:=x) (proper_sub hz) zn ?_⟩
  rwa [←not_ne_iff.mp ne]

lemma proper_size (v : Valid x Y U D h) (ny : (Rest Y).Nonempty)
    (nr : (roots x Y).Nonempty) :
    (Proper Y x).card + (if (roots x Y).card = 1 then 1 else 0) = (Rest Y).card := by
  by_cases e : (roots x Y).card = 1
  · have he : Proper Y x = (Rest Y).erase (roots x Y) := by
      ext y
      simp [Proper,e,and_comm]
    rw [if_pos e,he]
    exact card_erase_add_one (mem_erase.mpr ⟨nr.ne_empty,root_mem v ny nr⟩)
  simp [Proper,e]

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

end
end FranklFive
#print axioms FranklFive.root_senders
