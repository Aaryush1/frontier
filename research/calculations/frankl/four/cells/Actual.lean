import cells.Trace
import QuarticDef
import fiber.ScoreDef

/-!
# Connecting actual cells to the four-coordinate score
-/
namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y B C P : Finset n} {i j p q r : n} {h : n → n}
open FranklFiber

def cellGuard (G : Finset (Finset n)) (P : Finset n) (h : n → n) (x : Finset n) :=
  ((x \ P).filter (FranklQuartic.Shared G)).image h

def marked (G : Finset (Finset n)) (P : Finset n) :=
  G.filter fun x ↦ (x ∩ Lights G P).Nonempty

lemma cell_light_size (li : Light G p) (gx : x ∈ G) (px : p ∈ x) : x.card = 4 := by
  obtain ⟨u,_,v,_,hu,hv,_,eq⟩ := li
  have m : x ∈ G.filter (p ∈ ·) := mem_filter.mpr ⟨gx,px⟩
  rw [eq,mem_insert,mem_singleton] at m
  rcases m with rfl | rfl
  · exact hu
  exact hv

lemma cell_pair (li : Light G p) (gx : x ∈ G) (px : p ∈ x)
    (gy : y ∈ G) (py : p ∈ y) (ne : x ≠ y) : x ∩ y = {p} := by
  obtain ⟨u,_,v,_,_,_,uv,eq⟩ := li
  have m (s) (gs : s ∈ G) (ps : p ∈ s) : s = u ∨ s = v := by
    have e : s ∈ G.filter (p ∈ ·) := mem_filter.mpr ⟨gs,ps⟩
    rwa [eq,mem_insert,mem_singleton] at e
  rcases m x gx px with rfl|rfl <;> rcases m y gy py with rfl|rfl
  · exact (ne rfl).elim
  · exact uv
  · rwa [inter_comm]
  exact (ne rfl).elim

lemma cell_unique (li : Light G p) (gx : x ∈ G) (gy : y ∈ G)
    (pb : p ∈ B) (size : 2 ≤ B.card) (bx : B ⊆ x) (by' : B ⊆ y) : x = y := by
  by_contra ne
  have z := card_le_card (subset_inter bx by')
  rw [cell_pair li gx (bx pb) gy (by' pb) ne,card_singleton] at z
  omega

lemma cell_small (st : Setup A G P h) (gx : x ∈ G) : (x \ P).card ≤ 1 := by
  by_cases e : x.Nonempty
  · have k := st.triple x (st.gen.1 gx) e
    have b := st.small x gx
    have t := card_sdiff_add_card_inter x P
    omega
  rw [not_nonempty_iff_eq_empty.mp e]
  simp

lemma cell_dom (st : Setup A G P h) (gx : x ∈ G) (px : p ∈ x) :
    h p ∈ P ∧ h p ∈ x := by
  obtain ⟨z,d⟩ := st.dom p (mem_biUnion.mpr ⟨x,st.gen.1 gx,px⟩)
  exact ⟨z,d x (st.gen.1 gx) px⟩

lemma guard_heavy (st : Setup A G P h) (gx : x ∈ G) (qp : q ∈ cellGuard G P h x) :
    q ∈ x ∧ q ∈ P ∧ ¬ Light G q := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp qp
  obtain ⟨ps,sh⟩ := mem_filter.mp hp
  obtain ⟨px,np⟩ := mem_sdiff.mp ps
  obtain ⟨inP,hx⟩ := cell_dom st gx px
  refine ⟨hx,inP,?_⟩
  intro li
  have le : G.filter (p ∈ ·) ⊆ {x} := by
    intro y hy
    obtain ⟨gy,py⟩ := mem_filter.mp hy
    apply mem_singleton.mpr
    by_contra ne
    have m : p ∈ y ∩ x := mem_inter.mpr ⟨py,px⟩
    rw [cell_pair li gy (cell_dom st gy py).2 gx hx ne,mem_singleton] at m
    exact np (m.symm ▸ inP)
  have b := card_le_card le
  rw [card_singleton] at b
  unfold FranklQuartic.Shared FranklQuartic.rank at sh
  omega

lemma cell_guard_eq (st : Setup A G P h) (gx : x ∈ G) (px : p ∈ x \ P) :
    cellGuard G P h x = ∅ ↔ ¬ FranklQuartic.Shared G p := by
  constructor
  · intro e sh
    have z : h p ∈ cellGuard G P h x := mem_image_of_mem _ (mem_filter.mpr ⟨px,sh⟩)
    rw [e] at z
    exact notMem_empty _ z
  intro n
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨q,hq⟩
  obtain ⟨r,hr,_⟩ := mem_image.mp hq
  obtain ⟨rx,s⟩ := mem_filter.mp hr
  exact n (card_le_one.mp (cell_small st gx) r rx p px ▸ s)

lemma cell_private (st : Setup A G P h) (gx : x ∈ G) (px : p ∈ x \ P)
    (z : cellGuard G P h x = ∅) (hs : s ∈ traces A x t) (ps : p ∈ s) : s = x := by
  have ns := (cell_guard_eq st gx px).mp z
  have small : (G.filter (p ∈ ·)).card ≤ 1 := by
    unfold FranklQuartic.Shared FranklQuartic.rank at ns
    omega
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
  obtain ⟨y,gy,py,yv⟩ := st.gen.2 v (cell_mem.mp hv).1 p (mem_inter.mp ps).1
  have eq := card_le_one.mp small y (mem_filter.mpr ⟨gy,py⟩) x
    (mem_filter.mpr ⟨gx,(mem_sdiff.mp px).1⟩)
  exact inter_eq_right.mpr (eq ▸ yv)

lemma cell_root (px : p ∈ x) (gen : Generates A G)
    (one : ∀ y ∈ G, p ∈ y → y ⊆ t → y = x) :
    p ∈ roots x (traces A x t) := by
  refine mem_filter.mpr ⟨px,?_⟩
  intro v hv ne pv
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
  obtain ⟨y,gy,py,ys⟩ := gen.2 s (cell_mem.mp hs).1 p (mem_inter.mp pv).1
  have eq := one y gy py (ys.trans (cell_sub hs))
  exact ne (inter_eq_right.mpr (eq ▸ ys))

lemma cell_free (st : Setup A G P h) (gx : x ∈ G) (li : Light G p) (px : p ∈ x)
    (np : p ∉ roots x (traces A x t)) (hs : s ∈ traces A x t) :
    insert p s ∈ traces A x t := by
  have r : ¬ (∀ y ∈ G, p ∈ y → y ⊆ t → y = x) :=
    fun e ↦ np (cell_root px st.gen e)
  push Not at r
  obtain ⟨y,gy,py,yt,ne⟩ := r
  have i := cell_pair li gy py gx px ne
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
  have m : y ∪ v ∈ cell A x t := by
    refine cell_mem.mpr ⟨st.uc _ (st.gen.1 gy) _ (cell_mem.mp hv).1,?_⟩
    rw [union_assoc,cell_union hv,union_eq_right.mpr yt]
  have a := trace_mem m
  rwa [union_inter_distrib_right,i,singleton_union] at a

lemma cell_valid (st : Setup A G P h) (mx : x ∈ marked G P) (ht : t ∈ outputs A x) :
    Valid x (traces A x t) (x ∩ Lights G P) (x \ P) (cellGuard G P h x) := by
  obtain ⟨gx,li⟩ := mem_filter.mp mx
  obtain ⟨p,hp⟩ := li
  obtain ⟨px,lp⟩ := mem_inter.mp hp
  refine ⟨cell_light_size (mem_filter.mp lp).2 gx px,trace_top ht,
    fun _ hs ↦ trace_sub hs,trace_closed st.uc _ _,inter_subset_left,⟨p,hp⟩,
    sdiff_subset,fun _ hq ↦ (guard_heavy st gx hq).1,?_,?_,?_,cell_small st gx,
    card_image_le.trans (card_filter_le _ _),?_,?_,?_⟩
  · exact disjoint_left.mpr fun _ hu hl ↦
      (mem_sdiff.mp hu).2 (mem_filter.mp (mem_inter.mp hl).2).1
  · exact disjoint_left.mpr fun _ hh hl ↦
      (guard_heavy st gx hh).2.2 (mem_filter.mp (mem_inter.mp hl).2).2
  · exact disjoint_left.mpr fun _ hh hu ↦ (mem_sdiff.mp hu).2 (guard_heavy st gx hh).2.1
  · exact fun e _ hu _ hs ps ↦ cell_private st gx hu e hs ps
  · intro i hi s hs is j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    have eq := card_le_one.mp (cell_small st gx) k (mem_filter.mp hk).1 i hi
    subst k
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hs
    exact mem_inter.mpr ⟨(st.dom i (mem_biUnion.mpr
      ⟨x,st.gen.1 gx,(mem_sdiff.mp hi).1⟩)).2 _ (cell_mem.mp hv).1 (mem_inter.mp is).1,
      (cell_dom st gx (mem_sdiff.mp hi).1).2⟩
  intro i hi nr _ hs
  obtain ⟨ix,il⟩ := mem_inter.mp hi
  exact cell_free st gx (mem_filter.mp il).2 ix nr hs

end
end FranklFour
