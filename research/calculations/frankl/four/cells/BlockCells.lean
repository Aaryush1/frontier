import cells.Actual

/-!
# Bijection between mixed lost blocks and enabled generator cells

An enabled cell contains all the inputs corresponding to any of its
roots. Its lost coordinates recover the whole block. Light coordinates
force the associated generator to be unique.
-/
namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y B C P : Finset n} {i j p q r : n} {h : n → n}
open FranklFiber

def cellLive (A G : Finset (Finset n)) (P x t : Finset n) : Prop :=
  enabled (x ∩ Lights G P) (losses x (traces A x t)) (roots x (traces A x t))

def visible (G : Finset (Finset n)) (P t : Finset n) :=
  (marked G P).filter (· ⊆ t)

lemma loss_sub : losses x (traces A x t) ⊆ x := filter_subset _ _
lemma roots_sub : roots x (traces A x t) ⊆ x := filter_subset _ _

lemma root_contains (uc : IsUnionClosed A) (pr : p ∈ roots x (traces A x t))
    (av : v ∈ A) (vt : v ⊆ t) (pv : p ∈ v) :
    losses x (traces A x t) ⊆ v := by
  intro q hq
  obtain ⟨qx,s,hs,ns⟩ := mem_filter.mp hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
  have m : v ∪ u ∈ cell A x t := by
    refine cell_mem.mpr ⟨uc _ av _ (cell_mem.mp hu).1,?_⟩
    rw [union_assoc,cell_union hu,union_eq_right.mpr vt]
  have e : (v ∪ u) ∩ x = x := by
    by_contra ne
    exact (mem_filter.mp pr).2 _ (trace_mem m) ne
      (mem_inter.mpr ⟨mem_union_left _ pv,roots_sub pr⟩)
  have qv : q ∈ (v ∪ u) ∩ x := by rw [e];exact qx
  exact (mem_union.mp (mem_inter.mp qv).1).resolve_right (fun w ↦ ns (mem_inter.mpr ⟨w,qx⟩))

lemma live_only (st : Setup A G P h) (gx : x ∈ G)
    (live : cellLive A G P x t) (pr : p ∈ roots x (traces A x t))
    (gy : y ∈ G) (py : p ∈ y) (yt : y ⊆ t) : y = x := by
  obtain ⟨q,hq⟩ := live.2.1
  obtain ⟨qb,ql⟩ := mem_inter.mp hq
  exact cell_unique (mem_filter.mp (mem_inter.mp ql).2).2 gy gx qb live.2.2
    (root_contains st.uc pr (st.gen.1 gy) yt py) loss_sub

lemma inputs_in_cell (uc : IsUnionClosed A) (ax : x ∈ A) (xt : x ⊆ t)
    (px : p ∈ x) (hs : s ∈ Inputs A p t) : s ∈ cell A x t := by
  obtain ⟨as,e⟩ := mem_filter.mp hs
  exact cell_mem.mpr ⟨as,e.2.2.2 _ (uc _ as _ ax) subset_union_left (mem_union_right _ px)
    (union_subset e.2.1 xt)⟩

lemma light_inputs (st : Setup A G P h) (gx : x ∈ G) (xt : x ⊆ t)
    (live : cellLive A G P x t) (pr : p ∈ roots x (traces A x t)) :
    Inputs A p t = (cell A x t).filter (Unavailable A p) := by
  ext s
  constructor
  · intro hs
    exact mem_filter.mpr ⟨inputs_in_cell st.uc (st.gen.1 gx) xt (roots_sub pr) hs,
      (mem_filter.mp hs).2.1⟩
  intro hs
  obtain ⟨c,u⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨(cell_mem.mp c).1,u,cell_sub c,xt (roots_sub pr),?_⟩
  intro v av sv pv vt
  obtain ⟨y,gy,py,yv⟩ := st.gen.2 v av p pv
  have eq := live_only st gx live pr gy py (yv.trans vt)
  apply Subset.antisymm vt
  rw [← cell_union c]
  exact union_subset sv (eq ▸ yv)

lemma lost_sub_losses (uc : IsUnionClosed A) (ax : x ∈ A) (xt : x ⊆ t)
    (px : p ∈ x) : Lost A t p ⊆ losses x (traces A x t) := by
  intro q hq
  obtain ⟨s,hs,m⟩ := mem_biUnion.mp hq
  obtain ⟨qt,ns⟩ := mem_sdiff.mp m
  have c := inputs_in_cell uc ax xt px hs
  rw [← cell_union c] at qt
  exact mem_filter.mpr ⟨(mem_union.mp qt).resolve_left ns,
    _,trace_mem c, fun e ↦ ns (mem_inter.mp e).1⟩

lemma cell_lost (st : Setup A G P h) (gx : x ∈ G) (xt : x ⊆ t)
    (live : cellLive A G P x t) (pr : p ∈ roots x (traces A x t)) :
    Lost A t p = losses x (traces A x t) := by
  have px := roots_sub pr
  have aux (q) (hq : q ∈ losses x (traces A x t)) (ne : q ≠ p) :
      q ∈ Lost A t p ∧ p ∈ Lost A t p := by
    obtain ⟨qx,v,hv,nv⟩ := mem_filter.mp hq
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    have ns : q ∉ s := fun e ↦ nv (mem_inter.mpr ⟨e,qx⟩)
    have np : p ∉ s := by
      intro ps
      exact (mem_filter.mp pr).2 _ (trace_mem hs) (fun e ↦ nv (e.symm ▸ qx))
        (mem_inter.mpr ⟨ps,px⟩)
    have un : insert p s ∉ A := by
      intro m
      have c := cell_mem.mpr ⟨m,cell_insert px (cell_union hs)⟩
      exact (mem_filter.mp pr).2 _ (trace_mem c) (fun e ↦
        (mem_insert.mp (mem_inter.mp (show q ∈ insert p s ∩ x by rw [e];exact qx)).1).elim ne ns)
        (mem_inter.mpr ⟨mem_insert_self _ _,px⟩)
    have k : s ∈ Inputs A p t := by
      rw [light_inputs st gx xt live pr]
      exact mem_filter.mpr ⟨hs,np,un⟩
    exact ⟨mem_biUnion.mpr ⟨s,k,mem_sdiff.mpr ⟨xt qx,ns⟩⟩,
      mem_biUnion.mpr ⟨s,k,mem_sdiff.mpr ⟨xt px,np⟩⟩⟩
  refine Subset.antisymm (lost_sub_losses st.uc (st.gen.1 gx) xt px) ?_
  intro q hq
  by_cases ne : q ≠ p
  · exact (aux q hq ne).1
  have k : ∃ r ∈ losses x (traces A x t), r ≠ p := by
    by_contra! all
    have sub : losses x (traces A x t) ⊆ {p} := fun _ hr ↦ mem_singleton.mpr (all _ hr)
    have b := card_le_card sub
    rw [card_singleton] at b
    exact Nat.not_succ_le_self 1 (live.2.2.trans b)
  obtain ⟨r,hr,nr⟩ := k
  rw [not_ne_iff.mp ne]
  exact (aux r hr nr).2

lemma root_sender (st : Setup A G P h) (gx : x ∈ G) (xt : x ⊆ t)
    (live : cellLive A G P x t) (pr : p ∈ roots x (traces A x t)) :
    p ∈ senders A t (losses x (traces A x t)) := by
  have eq := cell_lost st gx xt live pr
  obtain ⟨q,hq⟩ := live.2.1
  have m := (mem_inter.mp hq).1
  rw [← eq] at m
  obtain ⟨s,hs,_⟩ := mem_biUnion.mp m
  have ac : p ∈ Active A := mem_biUnion.mpr ⟨x,st.gen.1 gx,roots_sub pr⟩
  exact mem_image.mpr ⟨⟨p,s⟩,mem_filter.mpr ⟨mem_sigma.mpr ⟨ac,hs⟩,eq⟩,rfl⟩

lemma cell_senders (st : Setup A G P h) (gx : x ∈ G) (xt : x ⊆ t)
    (live : cellLive A G P x t) :
    senders A t (losses x (traces A x t)) = roots x (traces A x t) := by
  refine Subset.antisymm ?_ (fun _ pr ↦ root_sender st gx xt live pr)
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨_,_,eq,_,pb⟩ := group_data ha
  apply cell_root (loss_sub pb) st.gen
  intro y gy py yt
  obtain ⟨q,hq⟩ := live.2.1
  obtain ⟨qb,ql⟩ := mem_inter.mp hq
  refine cell_unique (mem_filter.mp (mem_inter.mp ql).2).2 gy gx qb live.2.2 ?_ loss_sub
  rw [← eq]
  exact fun _ hr ↦ requires st.uc hr (st.gen.1 gy) yt py

lemma live_block (st : Setup A G P h) (gx : x ∈ G) (xt : x ⊆ t)
    (live : cellLive A G P x t) :
    losses x (traces A x t) ∈ (Blocks A t).filter (fun B ↦ (B ∩ Lights G P).Nonempty) := by
  obtain ⟨p,pr⟩ := live.1
  obtain ⟨a,ha,_⟩ := mem_image.mp (root_sender st gx xt live pr)
  obtain ⟨am,e⟩ := mem_filter.mp ha
  obtain ⟨q,hq⟩ := live.2.1
  exact mem_filter.mpr ⟨mem_image.mpr ⟨a,am,e⟩,
    q,mem_inter.mpr ⟨(mem_inter.mp hq).1,(mem_inter.mp (mem_inter.mp hq).2).2⟩⟩

lemma block_live (st : Setup A G P h) (ht : t ∈ A)
    (hb : B ∈ (Blocks A t).filter (fun B ↦ (B ∩ Lights G P).Nonempty)) :
    ∃ x ∈ visible G P t, cellLive A G P x t ∧ losses x (traces A x t) = B := by
  obtain ⟨bl,q,hq⟩ := mem_filter.mp hb
  obtain ⟨qb,ql⟩ := mem_inter.mp hq
  obtain ⟨a,ha⟩ := group_nonempty bl
  obtain ⟨_,e,eq,_,pb⟩ := group_data ha
  obtain ⟨x,gx,px,xt⟩ := st.gen.2 _ ht _ e.2.2.1
  have route (y) (gy : y ∈ G) (py : a.1 ∈ y) (yt : y ⊆ t) : B ⊆ y := by
    rw [← eq]
    exact fun _ hr ↦ requires st.uc hr (st.gen.1 gy) yt py
  have bx := route x gx px xt
  have size := (block_size st.gen st.uc ht st.small ha).1
  have pr : a.1 ∈ roots x (traces A x t) :=
    cell_root px st.gen fun y gy py yt ↦
      cell_unique (mem_filter.mp ql).2 gy gx qb size (route y gy py yt) bx
  have sub : B ⊆ losses x (traces A x t) := by
    rw [← eq]
    exact lost_sub_losses st.uc (st.gen.1 gx) xt px
  have xl : q ∈ x ∩ Lights G P := mem_inter.mpr ⟨bx qb,ql⟩
  have live : cellLive A G P x t :=
    ⟨⟨_,pr⟩,⟨q,mem_inter.mpr ⟨sub qb,xl⟩⟩,size.trans (card_le_card sub)⟩
  exact ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨gx,⟨q,xl⟩⟩,xt⟩,live,
    (cell_lost st gx xt live pr).symm.trans eq⟩

lemma live_unique (mx : x ∈ visible G P t) (my : y ∈ visible G P t)
    (live : cellLive A G P x t)
    (e : losses x (traces A x t) = losses y (traces A y t)) : x = y := by
  obtain ⟨q,hq⟩ := live.2.1
  obtain ⟨qb,ql⟩ := mem_inter.mp hq
  refine cell_unique (mem_filter.mp (mem_inter.mp ql).2).2
    (mem_filter.mp (mem_filter.mp mx).1).1 (mem_filter.mp (mem_filter.mp my).1).1
    qb live.2.2 loss_sub ?_
  rw [e]
  exact loss_sub

end
end FranklFour
