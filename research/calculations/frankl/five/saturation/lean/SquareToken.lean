import SquareDef

/-!
# A token for each lost non-sender

Choose a support outside the common deficit. It forces the lost point.
An input losing that point covers all visible points of the new support
and gives a different active support for each of them.
-/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s : Finset n} {h : n → n} {p q : n}

lemma source_fan (c : Base A G P h) (gx : x ∈ G) (px : p ∈ x) (xt : x ⊆ t)
    (src : Source A t p) : x ∈ fans A G t p := by
  refine fan_mem.mpr ⟨gx,px,xt,?_⟩
  rcases src with ⟨s,hs⟩|ht
  · exact sees_input c.uc (c.gen.1 gx) xt px hs
  exact sees_top xt px ht

lemma token_of_lost (c : Base A G P h) (hl : q ∈ Lost A t p)
    (hs : s ∈ A) (st : s ⊆ t) (ps : p ∉ s) (qs : q ∈ s) :
    Token A G t q := by
  obtain ⟨z,gz,qz,zs⟩ := c.gen.2 _ hs _ qs
  have pz : p ∉ z := fun m => ps (zs m)
  obtain ⟨u,hu,hq⟩ := mem_biUnion.mp hl
  have pt := (mem_filter.mp hu).2.2.2.1
  have zt := zs.trans st
  have forced (v : Finset n) (hv : v ∈ cell A z t) (r : n) (hr : r ∈ Lost A t p) : r ∈ v :=
    requires c.uc hr (cell_mem.mp hv).1 (cell_sub hv)
      ((mem_union.mp (show p ∈ v ∪ z by rwa [cell_union hv])).resolve_right pz)
  refine ⟨z,gz,qz,zt,fun ⟨v,hv,nq⟩ => nq (forced _ hv q hl),?_⟩
  intro r rz seen src
  obtain ⟨v,hv,nr⟩ := seen
  have ru : r ∈ u := by_contra fun m =>
    nr (forced _ hv r (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨zt rz,m⟩⟩))
  obtain ⟨w,gw,rw,wu⟩ := c.gen.2 _ (mem_filter.mp hu).1 _ ru
  have wt := wu.trans (mem_filter.mp hu).2.2.1
  refine one_lt_card.mpr ⟨z,source_fan c gz rz zt src,w,source_fan c gw rw wt src,?_⟩
  rintro rfl
  exact (mem_sdiff.mp hq).2 (wu qz)

def Hit (Y : Finset (Finset n)) (p q : n) : Prop :=
  ∃ y ∈ Y, InputAt Y p y ∧ q ∈ y

omit [DecidableEq n] in
lemma hit_seen (e : Hit Y p q) : SeenIn Y q := by
  obtain ⟨y,hy,_,qy⟩ := e
  exact ⟨y,hy,qy⟩

lemma hit_lost (ht : t ∈ outputs A x) (e : Hit (rows A x t) p q) : q ∈ Lost A t p := by
  obtain ⟨y,hy,hi,qy⟩ := e
  have px := row_sub hy hi.1
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  exact mem_biUnion.mpr ⟨s,mem_filter.mpr ⟨(cell_mem.mp hs).1,(row_input px hs ht).mp hi⟩,qy⟩

lemma hit_source (ht : t ∈ outputs A x) (e : Hit (rows A x t) p q) :
    (Inputs A p t).Nonempty := by
  obtain ⟨y,hy,hi,_⟩ := e
  have px := row_sub hy hi.1
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  exact ⟨s,mem_filter.mpr ⟨(cell_mem.mp hs).1,(row_input px hs ht).mp hi⟩⟩

lemma hit_token (c : Base A G P h) (ht : t ∈ outputs A x)
    (e : Hit (rows A x t) p q) (ne : ¬Hit (rows A x t) q q) : Token A G t q := by
  have hl := hit_lost ht e
  obtain ⟨y,hy,hi,qy⟩ := e
  have neq : y ≠ {q} := by
    intro h
    have eq : p = q := mem_singleton.mp (h ▸ hi.1)
    exact hi.2.1 (by rwa [eq])
  by_contra nn
  apply ne
  refine ⟨y,hy,⟨qy,neq,?_⟩,qy⟩
  intro z hz nz sub
  by_contra nq
  have pt := (outputs_mem.mp ht).2 (row_sub hy qy)
  have h := row_cell hz
  exact nn (token_of_lost c hl (cell_mem.mp h).1 (cell_sub h)
    (fun m => (mem_sdiff.mp m).2 (hi.2.2 z hz nz sub)) (mem_sdiff.mpr ⟨pt,nq⟩))

end
end FranklSquare
#print axioms FranklSquare.hit_token
