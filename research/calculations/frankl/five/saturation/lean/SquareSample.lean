import SquareToken
import SquareBoard

/-!
# Projecting an alternative support

If there are just two visible supports of a source, choose the one
other than the cell generator. Its projection to the cell lies in every
proper row through the point, and can be added to every row.
-/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u : ℕ}

def Trial (x : Finset n) (Y : Finset (Finset n)) (p : n) :=
  ∃ w ⊆ x, p ∈ w ∧ ∀ y ∈ Rest Y, (p ∉ y → y ∩ w = ∅) ∧ y \ w ∈ Y

lemma trial_of_two (c : Base A G P h) (gx : x ∈ G) (px : p ∈ x)
    (ht : t ∈ outputs A x) (src : Source A t p)
    (count : (fans A G t p).card = 2) : Trial x (rows A x t) p := by
  let F := fans A G t p
  have fx : x ∈ F := source_fan c gx px (outputs_mem.mp ht).2 src
  have nz : (F.erase x).Nonempty := by
    rw [←card_pos,card_erase_of_mem fx]
    change 0 < (fans A G t p).card - 1
    omega
  obtain ⟨z,hz⟩ := nz
  obtain ⟨zx,fz⟩ := mem_erase.mp hz
  obtain ⟨gz,pz,zt,_⟩ := fan_mem.mp fz
  have eq : ({z,x} : Finset (Finset n)) = F :=
    eq_of_subset_of_card_le (insert_subset fz (singleton_subset_iff.mpr fx))
      (by rw [card_pair zx];exact count.le)
  refine ⟨z ∩ x,inter_subset_right,mem_inter.mpr ⟨pz,px⟩,?_⟩
  intro y hy
  obtain ⟨hy,ny⟩ := rest_mem.mp hy
  have sy := row_sub hy
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  constructor
  · intro np
    have ps : p ∈ s := by_contra fun m => np (mem_sdiff.mpr ⟨(outputs_mem.mp ht).2 px,m⟩)
    obtain ⟨w,gw,pw,ws⟩ := c.gen.2 _ (cell_mem.mp hs).1 _ ps
    have fw : w ∈ F := source_fan c gw pw (ws.trans (cell_sub hs)) src
    rw [←eq,mem_insert,mem_singleton] at fw
    have wz := fw.resolve_right fun we => (sdiff_nonempty.mp ny)
      ((cell_union hs) ▸ union_subset Subset.rfl (we ▸ ws))
    subst w
    refine eq_empty_of_forall_notMem fun r hr => ?_
    obtain ⟨rs,rz⟩ := mem_inter.mp hr
    exact (mem_sdiff.mp rs).2 (ws (mem_inter.mp rz).1)
  have mem : s ∪ z ∈ cell A x t := cell_mem.mpr ⟨c.uc _ (cell_mem.mp hs).1 _ (c.gen.1 gz),by
    rw [union_right_comm,cell_union hs,union_eq_left.mpr zt]⟩
  have he : (t \ s) \ (z ∩ x) = t \ (s ∪ z) := by
    ext r
    by_cases e : r ∈ t \ s
    · simp [mem_sdiff.mp e,sy e]
    simp only [mem_sdiff,mem_inter,mem_union] at e ⊢
    tauto
  rw [he]
  exact row_mem mem

lemma code_difference (inj : Inject x f) (sy : y ⊆ x) (sz : z ⊆ x) :
    code f (y \ z) = code f y ^^^ (code f y &&& code f z) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_and]
  by_cases hy : (code f y).testBit i = true
  · obtain ⟨p,hp,rfl⟩ := code_test.mp hy
    rw [(inj.at_point sy (sy hp)).mpr hp]
    by_cases hz : p ∈ z
    · rw [(inj.at_point sz (sy hp)).mpr hz]
      change (code f (y \ z)).testBit (f p) = false
      simp [←Bool.not_eq_true,inj.at_point (sdiff_subset.trans sy) (sy hp),hz]
    rw [(inj.at_point (sdiff_subset.trans sy) (sy hp)).mpr (mem_sdiff.mpr ⟨hp,hz⟩)]
    have h : (code f z).testBit (f p) = false := by
      simp [←Bool.not_eq_true,inj.at_point sz (sy hp),hz]
    rw [h]
    rfl
  have hh : (code f (y \ z)).testBit i ≠ true := by
    intro hh
    obtain ⟨q,hq,rfl⟩ := code_test.mp hh
    exact hy (code_test.mpr ⟨q,(mem_sdiff.mp hq).1,rfl⟩)
  simp [hh,hy]

lemma trial_alone (lab : Label v.s x U h f) (ok : Valid x Y U D h)
    (a : View (codes f Y) l u) (tr : Trial x Y p) : v.alone l u (f p) = true := by
  obtain ⟨w,sw,pw,hw⟩ := tr
  rw [Tile.alone,someIdx_iff]
  refine ⟨code f w,mem_range.mpr (lab.row_lt sw),?_⟩
  rw [Tile.sample,Bool.and_eq_true,allIdx_iff]
  refine ⟨code_test.mpr ⟨p,pw,rfl⟩,?_⟩
  intro i _
  by_cases hi : l.testBit i = true
  · obtain ⟨y,hy,rfl⟩ := lab.known ok a hi
    obtain ⟨h1,h2⟩ := hw y hy
    have sy := rest_sub ok hy
    simp only [hi,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    constructor
    · by_cases e : p ∈ y
      · exact Or.inl (code_test.mpr ⟨p,e,rfl⟩)
      exact Or.inr (by rw [←lab.inj.inter sy sw,h1 e,code_zero])
    rw [←code_difference lab.inj sy sw]
    by_cases he : y \ w = ∅
    · exact Or.inl (by rw [he,code_zero])
    exact Or.inr (a.maybe _ (code_row (rest_mem.mpr ⟨h2,nonempty_iff_ne_empty.mpr he⟩) _))
  simp [hi]

end
end FranklSquare
#print axioms FranklSquare.trial_of_two
#print axioms FranklSquare.trial_alone
