import FiveGlobal

/-!
# Support counts after projection

Every subordinate has multiplicity at most three. Within one block
the visible supports of all its points coincide. A sender has at most
three such supports and has at least two in the absence of a common
nonempty deficit.
-/

namespace FranklFive
open Finset UnionClosed FranklGraph FranklTransversal FranklFour
open FranklQuartic (Shared)
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
  {P x y t s : Finset n} {h : n → n} {p q : n}

lemma Base.point_dom (c : Base A G P h) (gx : x ∈ G) (px : p ∈ x) :
    h p ∈ x ∩ P := by
  obtain ⟨hp,f⟩ := c.dom p (act_of_point (c.gen.1 gx) px)
  exact mem_inter.mpr ⟨f _ (c.gen.1 gx) px,hp⟩

lemma Base.distinct (c : Base A G P h) (ap : p ∈ Active A) (aq : q ∈ Active A)
    (eq : col G p = col G q) : p = q := by
  apply c.sep _ ap _ aq
  ext s
  constructor
  · intro h
    obtain ⟨a,ps⟩ := mem_filter.mp h
    obtain ⟨x,gx,px,xs⟩ := c.gen.2 _ a _ ps
    have xg : x ∈ col G p := mem_filter.mpr ⟨gx,px⟩
    rw [eq] at xg
    exact mem_filter.mpr ⟨a,xs (mem_filter.mp xg).2⟩
  intro h
  obtain ⟨a,qs⟩ := mem_filter.mp h
  obtain ⟨x,gx,qx,xs⟩ := c.gen.2 _ a _ qs
  have xg : x ∈ col G q := mem_filter.mpr ⟨gx,qx⟩
  rw [←eq] at xg
  exact mem_filter.mpr ⟨a,xs (mem_filter.mp xg).2⟩

lemma Base.sub_three (c : Base A G P h) (ap : p ∈ Active A) (hp : p ∉ P) :
    (col G p).card ≤ 3 := by
  obtain ⟨hq,f⟩ := c.dom _ ap
  have le : col G p ⊆ col G (h p) := by
    intro x hx
    obtain ⟨gx,px⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨gx,f _ (c.gen.1 gx) px⟩
  by_contra! hi
  have eq := eq_of_subset_of_card_le le (by have := c.mult (h p); omega)
  exact hp ((c.distinct ap (c.psub hq) eq) ▸ hq)

lemma Base.private_eq (_c : Base A G P h) (gx : x ∈ G) (px : p ∈ x)
    (np : ¬Shared G p) : col G p = {x} := by
  have le : ({x} : Finset (Finset n)) ⊆ col G p :=
    singleton_subset_iff.mpr (mem_filter.mpr ⟨gx,px⟩)
  change ¬2 ≤ (col G p).card at np
  exact (eq_of_subset_of_card_le le (by rw [card_singleton];omega)).symm

lemma Base.private_unique (c : Base A G P h) (gx : x ∈ G) (px : p ∈ x) (qx : q ∈ x)
    (np : ¬Shared G p) (nq : ¬Shared G q) : p = q :=
  c.distinct (act_of_point (c.gen.1 gx) px) (act_of_point (c.gen.1 gx) qx)
    ((c.private_eq gx px np).trans (c.private_eq gx qx nq).symm)

lemma Base.max_shared (c : Base A G P h) (hp : p ∈ P) : Shared G p := by
  obtain ⟨s,as',ps⟩ := mem_biUnion.mp (c.psub hp)
  obtain ⟨x,gx,px,_⟩ := c.gen.2 _ as' _ ps
  by_contra np
  have he : x ⊆ {p} := by
    intro q qx
    refine mem_singleton.mpr (c.maximal _ hp _ ?_)
    intro y gy py
    have hy : y ∈ col G p := mem_filter.mpr ⟨gy,py⟩
    rw [c.private_eq gx px np,mem_singleton] at hy
    exact hy ▸ qx
  have hs := card_le_card ((inter_subset_left (s₂:=P)).trans he)
  rw [card_singleton] at hs
  have := c.triple _ (c.gen.1 gx) ⟨p,px⟩
  omega

lemma Base.private_row (c : Base A G P h) (gx : x ∈ G) (px : p ∈ x) (np : ¬Shared G p)
    (hs : s ∈ cell A x t) (ps : p ∈ s) : s = t := by
  obtain ⟨as',eq⟩ := cell_mem.mp hs
  obtain ⟨y,gy,py,ys⟩ := c.gen.2 _ as' _ ps
  have hy : y ∈ col G p := mem_filter.mpr ⟨gy,py⟩
  rw [c.private_eq gx px np,mem_singleton] at hy
  subst y
  exact (union_eq_left.mpr ys).symm.trans eq

lemma fans_subset (A G : Finset (Finset n)) (t : Finset n) (p : n) :
    fans A G t p ⊆ col G p := filter_subset _ _

lemma fan_pos (gx : x ∈ G) (px : p ∈ x) (xt : x ⊆ t) (seen : Seen A x t p) :
    0 < (fans A G t p).card := card_pos.mpr ⟨x,fan_mem.mpr ⟨gx,px,xt,seen⟩⟩

lemma fan_lost (c : Base A G P h) (hqp : q ∈ Lost A t p) :
    fans A G t q = fans A G t p := by
  ext x
  rw [fan_mem,fan_mem]
  constructor
  · rintro ⟨gx,_,xt,s,hs,qs⟩
    have ps : p ∉ s := fun e => qs (requires c.uc hqp (cell_mem.mp hs).1 (cell_sub hs) e)
    have pt : p ∈ t := by
      obtain ⟨_,w,_⟩ := mem_biUnion.mp hqp
      exact (mem_filter.mp w).2.2.2.1
    rw [←cell_union hs] at pt
    exact ⟨gx,(mem_union.mp pt).resolve_left ps,xt,s,hs,ps⟩
  rintro ⟨gx,px,xt,_⟩
  obtain ⟨s,hs,qs⟩ := mem_biUnion.mp hqp
  exact ⟨gx,(mem_union.mp (show q ∈ s ∪ x by
    rw [cell_union (inputs_in_cell c.uc (c.gen.1 gx) xt px hs)]
    exact (mem_sdiff.mp qs).1)).resolve_left (mem_sdiff.mp qs).2,
    xt,s,inputs_in_cell c.uc (c.gen.1 gx) xt px hs,(mem_sdiff.mp qs).2⟩

lemma input_sender (ap : p ∈ Active A) (hs : s ∈ Inputs A p t) :
    Lost A t p ∈ Blocks A t ∧ p ∈ senders A t (Lost A t p) := by
  have he : (⟨p,s⟩ : Entry n) ∈ Pairs A t := mem_sigma.mpr ⟨ap,hs⟩
  exact ⟨mem_image.mpr ⟨⟨p,s⟩,he,rfl⟩,mem_image.mpr ⟨⟨p,s⟩,mem_filter.mpr ⟨he,rfl⟩,rfl⟩⟩

lemma fan_three (c : Base A G P h) (ht : t ∈ A) (hs : s ∈ Inputs A p t) :
    (fans A G t p).card ≤ 3 := by
  have he := (mem_filter.mp hs).2
  by_cases hp : p ∈ P
  · obtain ⟨q,hq⟩ := extension_extra ht he
    obtain ⟨qt,qs⟩ := mem_sdiff.mp hq
    have hh : q ∈ Lost A t p :=
      mem_biUnion.mpr ⟨s,hs,mem_sdiff.mpr ⟨qt,fun h => qs (mem_insert_of_mem h)⟩⟩
    by_contra! hc
    have e := eq_of_subset_of_card_le (fans_subset A G t p) (by have := c.mult p;omega)
    apply qs
    refine mem_insert.mpr (.inl (c.maximal _ hp _ ?_))
    intro x gx px
    have fx : x ∈ fans A G t p := e.symm ▸ (show x ∈ col G p from mem_filter.mpr ⟨gx,px⟩)
    exact requires c.uc hh (c.gen.1 gx) (fan_mem.mp fx).2.2.1 px
  exact (card_le_card (fans_subset A G t p)).trans
    (c.sub_three (act_of_point ht he.2.2.1) hp)

lemma fan_two (c : Base A G P h) (gx : x ∈ G) (px : p ∈ x) (xt : x ⊆ t)
    (source : (Inputs A p t).Nonempty ∨ t.erase p ∈ A)
    (hy : y ∈ cell A x t) (py : p ∈ y) (ne : y ≠ t) : 2 ≤ (fans A G t p).card := by
  have active (z) (gz : z ∈ G) (pz : p ∈ z) (zt : z ⊆ t) : z ∈ fans A G t p := by
    refine fan_mem.mpr ⟨gz,pz,zt,?_⟩
    rcases source with ⟨s,hs⟩|he
    · exact sees_input c.uc (c.gen.1 gz) zt pz hs
    exact sees_top zt pz he
  obtain ⟨z,gz,pz,zy⟩ := c.gen.2 _ (cell_mem.mp hy).1 _ py
  have zx : z ≠ x := by
    rintro rfl
    exact ne ((union_eq_left.mpr zy).symm.trans (cell_union hy))
  exact one_lt_card.mpr ⟨z,active z gz pz (zy.trans (cell_sub hy)),x,active x gx px xt,zx⟩

end
end FranklFive
#print axioms FranklFive.fan_lost
