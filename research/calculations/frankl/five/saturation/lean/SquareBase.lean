import FiveReduce
import FiveMarks

/-!
# Reduction to distinct generator columns at multiplicity five

We reuse the projection and row lemmas from FranklFive. The hypothesis
on the generating columns now allows five supporting generators.
-/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal FranklFour FranklFive
open FranklQuartic (Shared)
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
  {P x y t s : Finset n} {h : n → n} {p q : n}

structure Base (A G : Finset (Finset n)) (P : Finset n) (h : n → n) : Prop where
  uc : IsUnionClosed A
  gen : Generates A G
  rare : Rare A
  small : SizeBound G 5
  mult : Multiplicity G 5
  sep : Separate A
  pne : P.Nonempty
  psub : P ⊆ Active A
  maximal : ∀ p ∈ P, ∀ q, (∀ x ∈ G, p ∈ x → q ∈ x) → q = p
  dom : ∀ u ∈ Active A, h u ∈ P ∧ ∀ s ∈ A, u ∈ s → h u ∈ s
  triple : ∀ s ∈ A, s.Nonempty → 3 ≤ (s ∩ P).card

lemma reduce_five (uc : IsUnionClosed A) (gen : Generates A G) (small : SizeBound G 5)
    (mult : Multiplicity G 5)
    (rare : Rare A) (hne : (Active A).Nonempty) :
    ∃ (A' G' : Finset (Finset n)) (P : Finset n) (h : n → n), Base A' G' P h := by
  obtain ⟨B,H,ub,gb,sb,mb,rb,nb,sep⟩ := project_bounds uc gen small mult rare hne
  obtain ⟨p,hp⟩ := nb
  let _ : Nonempty n := ⟨p⟩
  choose! h hh using
    (fun u (hu : u ∈ Active B) => choose_maximal hu)
  exact ⟨B,H,maximalSet B,h,ub,gb,rb,sb,mb,sep,⟨_,(hh p hp).1⟩,filter_subset _ _,
    fun _ hq _ all => maximal_through sep gb hq all,hh,
      fun _ hx ne => three_maximal ub rb hh hx ne⟩

theorem five_half [Nonempty n]
    (contr : ∀ (A G : Finset (Finset n)) (P : Finset n) (h : n → n), Base A G P h → False)
    (hne : A ≠ {∅}) (uc : IsUnionClosed A) (gen : Generates A G)
    (small : SizeBound G 5) (mult : Multiplicity G 5) :
    ∃ i, (1 / 2 : ℚ) * A.card ≤ (A.filter (i ∈ ·)).card := by
  by_contra! he
  have rare : Rare A := by
    intro p
    have hq : 2 * ((A.filter (p ∈ ·)).card : ℚ) < A.card := by linarith [he p]
    exact_mod_cast hq
  have ne : (Active A).Nonempty := by
    by_contra nn
    obtain ⟨p⟩ := ‹Nonempty n›
    have hp := rare p
    have sub : A ⊆ {∅} := by
      intro s hs
      apply mem_singleton.mpr
      exact eq_empty_of_forall_notMem (fun q hq => nn ⟨q,act_of_point hs hq⟩)
    exact hne (eq_of_subset_of_card_le sub (by rw [card_singleton]; omega))
  obtain ⟨B,H,P,h,c⟩ := reduce_five uc gen small mult rare ne
  exact contr B H P h c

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

lemma Base.sub_four (c : Base A G P h) (ap : p ∈ Active A) (hp : p ∉ P) :
    (col G p).card ≤ 4 := by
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

lemma fan_four (c : Base A G P h) (ht : t ∈ A) (hs : s ∈ Inputs A p t) :
    (fans A G t p).card ≤ 4 := by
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
    (c.sub_four (act_of_point ht he.2.2.1) hp)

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

lemma row_degree (c : Base A G P h) (gx : x ∈ G) (px : p ∈ x)
    (ht : t ∈ outputs A x) :
    degree (rows A x t) p = (Inputs A p t).card := by
  have eq : (cell A x t).filter (Extends A · p t) = Inputs A p t := by
    ext s
    exact mem_filter.trans (by
      constructor
      · rintro ⟨hs,he⟩
        exact mem_filter.mpr ⟨(cell_mem.mp hs).1,he⟩
      exact fun hs => ⟨inputs_in_cell c.uc (c.gen.1 gx) (outputs_mem.mp ht).2 px hs,
        (mem_filter.mp hs).2⟩)
  unfold degree
  rw [←eq]
  exact row_count fun _ hs => row_input px hs ht

lemma Base.valid (c : Base A G P h) (gx : x ∈ G) (ne : x.Nonempty)
    (ht : t ∈ outputs A x) : Valid x (rows A x t) (x \ P) (priv G x) h := by
  have comp : x \ (x \ P) = x ∩ P := by ext p;simp only [mem_sdiff,mem_inter];tauto
  refine ⟨c.small _ gx,comp.symm ▸ c.triple _ (c.gen.1 gx) ne,sdiff_subset,?_,?_,?_,
    fun _ hy => row_sub hy,row_zero ht,row_closed c.uc x t,?_,?_⟩
  · intro p hp
    obtain ⟨px,np⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨px,fun e => np (c.max_shared e)⟩
  · apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨px,np⟩ := mem_filter.mp hp
    obtain ⟨qx,nq⟩ := mem_filter.mp hq
    exact c.private_unique gx px qx np nq
  · intro p hp
    rw [comp]
    exact c.point_dom gx (mem_sdiff.mp hp).1
  · intro p hp
    obtain ⟨px,np⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨px,?_⟩
    intro y hy hy'
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
    refine mem_sdiff.mpr ⟨(outputs_mem.mp ht).2 px,fun ps => ?_⟩
    rw [c.private_row gx px np hs ps,sdiff_self] at hy'
    exact not_nonempty_empty hy'
  intro y hy p hpx hd
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  have px := (mem_sdiff.mp hpx).1
  have e := (c.dom p (act_of_point (c.gen.1 gx) px)).2
  exact mem_sdiff.mpr ⟨(outputs_mem.mp ht).2 px,fun ps =>
    (mem_sdiff.mp hd).2 (e s (cell_mem.mp hs).1 ps)⟩

lemma rootless_two (c : Base A G P h) (gx : x ∈ G) (px : p ∈ x) (ht : t ∈ outputs A x)
    (nr : roots x (rows A x t) = ∅)
    (source : (Inputs A p t).Nonempty ∨ t.erase p ∈ A) : 2 ≤ (fans A G t p).card := by
  have hn : p ∉ roots x (rows A x t) := by simp [nr]
  obtain ⟨y,hy,ne,py⟩ := point_visible hn px
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  have ps : p ∈ s := by_contra fun e => py (mem_sdiff.mpr ⟨(outputs_mem.mp ht).2 px,e⟩)
  refine fan_two c gx px (outputs_mem.mp ht).2 source hs ps ?_
  rintro rfl
  exact (sdiff_nonempty.mp ne) Subset.rfl

end
end FranklSquare
#print axioms FranklSquare.five_half
#print axioms FranklSquare.Base.valid
