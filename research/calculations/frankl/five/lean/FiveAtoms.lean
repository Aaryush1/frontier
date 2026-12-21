import FiveEncode
import FiveReserve

/-!
# The sender estimates at a certificate leaf

Known rows are enough to exclude an impossible input. If even the
possible rows contain no nonempty proper subset of a row, it is an
atom and gives the fixed rebate to each of its sending locks.
-/

namespace FranklFive.M
open Finset
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {x U D y z : Finset n} {Y : Finset (Finset n)}
  {h : n → n} {f : n → ℕ} {s : Shape} {p : n} {i l u : ℕ}

def eligible (l y i : ℕ) := y.testBit i && y != bit i && blk l y i
def marked (u y i : ℕ) :=
  (u &&& down y == bit y) && y.testBit i && y != bit i

def atAward (s : Shape) (l y i : ℕ) : ℚ := if eligible l y i then s.send i else 0
def atCut (s : Shape) (u y i : ℕ) : ℚ := if marked u y i then s.cut i else 0

lemma Label.send_bid (lab : Label s x U h f) (px : p ∈ x) :
    (s.send (f p) : ℚ) = 60 * bid U p := by
  simp only [Shape.send,bid,lab.sub _ px]
  split <;> norm_num

lemma Label.cut_rebate (lab : Label s x U h f) (px : p ∈ x) :
    (s.cut (f p) : ℚ) = 60 * rebate U p := by
  simp only [Shape.cut,rebate,lab.sub _ px]
  split <;> norm_num

lemma Label.award_le (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (px : p ∈ x) :
    60 * bid U p * degree Y p ≤ ∑ y ∈ Rest Y, atAward s l (code f y) (f p) := by
  let K := (Rest Y).filter fun y => eligible l (code f y) (f p)
  have hsub : Y.filter (InputAt Y p) ⊆ K := by
    intro y hy
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    have hr := (rest_mem (y:=y)).mpr ⟨hy,⟨p,ey.1⟩⟩
    refine mem_filter.mpr ⟨hr,?_⟩
    simp only [eligible,Bool.and_eq_true,bne_iff_ne,lab.inj.at_point (v.rows _ hy) px,
      ne_eq,lab.bit_row px (v.rows _ hy)]
    exact ⟨⟨ey.1,ey.2.1⟩,lab.unblocked v a hr ey⟩
  have hc : (degree Y p : ℚ) ≤ K.card := by exact_mod_cast card_le_card hsub
  unfold atAward
  rw [←sum_filter,sum_const,nsmul_eq_mul,←lab.send_bid px,mul_comm]
  exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)

lemma Label.mark_data (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (px : p ∈ x) (hy : y ∈ Rest Y)
    (mark : marked u (code f y) (f p) = true) :
    p ∈ y ∧ y ≠ {p} ∧ ∀ z ∈ Rest Y, z ⊆ y → z = y := by
  have sy := rest_sub v hy
  simp only [marked,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,lab.inj.at_point sy px,
    ne_eq,lab.bit_row px sy] at mark
  refine ⟨mark.1.2,mark.2,?_⟩
  intro z hz sub
  have hi : (u &&& down (code f y)).testBit (code f z) = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,down_iff]
    exact ⟨a.maybe _ (code_row hz _),code_ne (rest_mem.mp hz).2 _,
      (lab.inj.sub (rest_sub v hz) sy).mpr sub⟩
  rw [mark.1.1,bit_iff] at hi
  exact lab.inj.inj (rest_sub v hz) sy hi.symm

lemma Label.mark_count (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (px : p ∈ x) :
    ((Rest Y).filter fun y => marked u (code f y) (f p)).card ≤ 1 := by
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy,my⟩ := mem_filter.mp hy
  obtain ⟨hz,mz⟩ := mem_filter.mp hz
  obtain ⟨py,_,sy⟩ := lab.mark_data v a px hy my
  obtain ⟨pz,_,sz⟩ := lab.mark_data v a px hz mz
  have meet : y ∩ z ∈ Rest Y := rest_mem.mpr
    ⟨v.meet _ (rest_mem.mp hy).1 _ (rest_mem.mp hz).1,⟨p,mem_inter.mpr ⟨py,pz⟩⟩⟩
  exact (sy _ meet inter_subset_left).symm.trans (sz _ meet inter_subset_right)

lemma Label.mark_active (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (px : p ∈ x) (hy : y ∈ Rest Y)
    (mark : marked u (code f y) (f p) = true) :
    SeenIn Y p ∧ {p} ∉ Y ∧ 0 < degree Y p := by
  obtain ⟨py,ne,sm⟩ := lab.mark_data v a px hy mark
  have my := (rest_mem.mp hy).1
  refine ⟨⟨_,my,py⟩,?_,card_pos.mpr ⟨_,mem_filter.mpr ⟨my,py,ne,?_⟩⟩⟩
  · intro hp
    exact ne (sm _ (rest_mem.mpr ⟨hp,singleton_nonempty _⟩) (singleton_subset_iff.mpr py)).symm
  intro z hz nn sub
  exact (sm _ (rest_mem.mpr ⟨hz,nn⟩) sub) ▸ py

lemma Label.cut_le (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (px : p ∈ x) :
    (∑ y ∈ Rest Y, atCut s u (code f y) (f p)) ≤
      if SeenIn Y p ∧ {p} ∉ Y ∧ 0 < degree Y p then 60 * rebate U p else 0 := by
  unfold atCut
  rw [←sum_filter,sum_const,nsmul_eq_mul,←lab.cut_rebate px]
  split
  · have h := lab.mark_count v a px
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by exact_mod_cast h)
  rename_i e
  have emp : ((Rest Y).filter fun y => marked u (code f y) (f p)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    exact e (lab.mark_active v a px (mem_filter.mp hy).1 (mem_filter.mp hy).2)
  simp [emp]

lemma Label.coupon_room (lab : Label s x U h f) (v : Valid x Y U D h)
    (a : View (codes f Y) l u) (co : s.coupon l u = true) : Room x Y U := by
  simp only [Shape.coupon,someIdx_iff,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at co
  obtain ⟨i,hi,⟨ki,si⟩,r,_,⟨⟨lr,ri⟩,br⟩,j,hj,⟨kj,ij⟩,rj⟩ := co
  obtain ⟨p,px,rfl⟩ := lab.onto (mem_range.mp hi)
  obtain ⟨q,qx,rfl⟩ := lab.onto (mem_range.mp hj)
  obtain ⟨y,hy,rfl⟩ := lab.known v a lr
  have py := (lab.inj.at_point (rest_sub v hy) px).mp ri
  have qy := (lab.inj.at_point (rest_sub v hy) qx).mp rj
  have ne : q ≠ p := fun e => ij (congrArg _ e.symm)
  have pu : p ∉ U := fun e => ki.not_gt ((lab.sub _ px).mp e)
  have qu : q ∉ U := fun e => kj.not_gt ((lab.sub _ qx).mp e)
  have top : {p} ∈ Y := by
    have K := lab.known_mem v a (singleton_subset_iff.mpr px) (by rwa [code_singleton])
    exact (rest_mem.mp K).1
  exact ⟨p,mem_sdiff.mpr ⟨px,pu⟩,top,y,(rest_mem.mp hy).1,
    ⟨py,fun e => ne (mem_singleton.mp (e ▸ qy)),lab.covers v a hy py br⟩,q,qy,qu,ne⟩

end
end FranklFive.M
#print axioms FranklFive.M.Label.coupon_room
