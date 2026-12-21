import FiveFreePrice

/-!
# A rebate from tied denominators

A singleton sender that also loses a distinct maximal point has some
slack. Either the singleton sender is visible on three or more supports,
or the other point is a nonsending lock visible on only two. Either
case saves at least 17/2 compared with the separate estimates.
-/

namespace FranklFive
open Finset UnionClosed FranklGraph FranklTransversal FranklFour
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U : Finset n} {h : n → n} {p q : n}
  {w : n → Finset n → Finset n → ℚ}

def Room (x : Finset n) (Y : Finset (Finset n)) (U : Finset n) : Prop :=
  ∃ p ∈ x \ U, {p} ∈ Y ∧ ∃ y ∈ Y, InputAt Y p y ∧ ∃ q ∈ y, q ∉ U ∧ q ≠ p

def freeScore (x : Finset n) (Y : Finset (Finset n)) (U : Finset n) (h : n → n) : ℚ :=
  (∑ p ∈ x, (soft Y U p + adj x Y U ∅ h p)) - if Room x Y U then 17/2 else 0

lemma saving_top (c : Base A G P h) (fl : Flow A G P w) (gx : x ∈ G) (ht : t ∈ outputs A x)
    (px : p ∈ x) (hp : p ∈ P) (pt : {p} ∈ rows A x t) (hc : 3 ≤ (fans A G t p).card) :
    share A G P w x t p + 17/2 ≤ soft (rows A x t) (x \ P) p := by
  have ha := (row_top px ht).mp pt
  obtain ⟨at',xt⟩ := outputs_mem.mp ht
  have seen := sees_top xt px ha
  have cost : cellCost A p t = 1 := if_pos ⟨xt px,ha⟩
  have free : ¬ Locked A p t := fun h => h.2 ha
  have hi := charge_bound fl gx c px at'
  have hn : (3:ℚ) ≤ (fans A G t p).card := by exact_mod_cast hc
  have hm : 0 ≤ ((Inputs A p t).card : ℚ) := Nat.cast_nonneg _
  have hpu : p ∉ x \ P := fun e => (mem_sdiff.mp e).2 hp
  rw [share,if_pos seen,raw,if_neg free,cost,sub_zero,mul_one,soft,if_pos pt,
    row_degree c gx px ht,beta,if_pos hp,toll,if_neg hpu]
  rw [bid,if_neg hpu] at hi ⊢
  rw [←le_sub_iff_add_le,div_le_iff₀ (show (0:ℚ) < (fans A G t p).card by linarith)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hn (by linarith only [hm]))
  linarith only [hi,hm]

lemma no_inputs_lost_top (uc : IsUnionClosed A) (hq : q ∈ Lost A t p) (ne : q ≠ p)
    (ha : t.erase p ∈ A) : Inputs A q t = ∅ := by
  apply eq_empty_of_forall_notMem
  intro s hs
  have e := (mem_filter.mp hs).2
  have hq' : q ∈ Lost A t q := mem_biUnion.mpr
    ⟨s,hs,mem_sdiff.mpr ⟨e.2.2.1,e.1.1⟩⟩
  exact (must_lock uc (shared uc hq hq') ne.symm).2 ha

lemma saving_lock (c : Base A G P h) (gx : x ∈ G) (ht : t ∈ outputs A x)
    (px : p ∈ x) (qx : q ∈ x) (hq : q ∈ P) (hqp : q ∈ Lost A t p) (ne : q ≠ p)
    (ha : t.erase p ∈ A) (hc : (fans A G t p).card = 2) :
    share A G P w x t q + 17/2 ≤ soft (rows A x t) (x \ P) q := by
  have eq := no_inputs_lost_top c.uc hqp ne ha
  have hl := must_lock c.uc hqp ne
  have hcount : (fans A G t q).card = 2 := by rw [fan_lost c hqp,hc]
  have cost : cellCost A q t = 0 := if_neg (fun e => hl.2 e.2)
  obtain ⟨_,hs,qs⟩ := mem_biUnion.mp hqp
  have seen : Seen A x t q :=
    ⟨_,inputs_in_cell c.uc (c.gen.1 gx) (outputs_mem.mp ht).2 px hs,(mem_sdiff.mp qs).2⟩
  have seen' := (row_seen hl.1).mp seen
  have top : {q} ∉ rows A x t := fun e => hl.2 ((row_top qx ht).mp e)
  have hpu : q ∉ x \ P := fun e => (mem_sdiff.mp e).2 hq
  norm_num [share,seen,raw,hl,cost,hcount,price_max G P hq,charge,eq,soft,
    row_degree c gx qx ht,seen',top,hpu,deduction]

lemma free_discount (c : Base A G P h) (fl : Flow A G P w) (gx : x ∈ G) (ht : t ∈ outputs A x)
    (nr : roots x (rows A x t) = ∅) (room : Room x (rows A x t) (x \ P)) :
    ∃ i ∈ x, share A G P w x t i + 17/2 ≤ soft (rows A x t) (x \ P) i := by
  obtain ⟨p,hp,pt,y,hy,ey,q,qy,qu,ne⟩ := room
  obtain ⟨px,pu⟩ := mem_sdiff.mp hp
  have qx := row_sub hy qy
  have pp : p ∈ P := by_contra fun e => pu (mem_sdiff.mpr ⟨px,e⟩)
  have qp : q ∈ P := by_contra fun e => qu (mem_sdiff.mpr ⟨qx,e⟩)
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hy
  have he : s ∈ Inputs A p t :=
    mem_filter.mpr ⟨(cell_mem.mp hs).1,(row_input px hs ht).mp ey⟩
  by_cases hc : 3 ≤ (fans A G t p).card
  · exact ⟨p,px,saving_top c fl gx ht px pp pt hc⟩
  have h2 := rootless_two c gx px ht nr (Or.inl ⟨s,he⟩)
  have hqp : q ∈ Lost A t p := mem_biUnion.mpr ⟨s,he,qy⟩
  exact ⟨q,qx,saving_lock c gx ht px qx qp hqp ne ((row_top px ht).mp pt) (by omega)⟩

lemma free_bound (c : Base A G P h) (fl : Flow A G P w) (gx : x ∈ G) (ht : t ∈ outputs A x)
    (nr : roots x (rows A x t) = ∅) :
    (∑ p ∈ x, piece A G P w (multiplier G P h) x t p) ≤
      freeScore x (rows A x t) (x \ P) h := by
  let f := fun p => soft (rows A x t) (x \ P) p - share A G P w x t p
  have hf (p) (px : p ∈ x) : 0 ≤ f p := sub_nonneg.mpr (free_soft c fl gx px ht nr)
  have hsum : (if Room x (rows A x t) (x \ P) then (17:ℚ)/2 else 0) ≤ ∑ p ∈ x, f p := by
    split
    · rename_i room
      obtain ⟨i,ix,hi⟩ := free_discount c fl gx ht nr room
      exact (show (17:ℚ)/2 ≤ f i from le_sub_iff_add_le'.mpr hi).trans (single_le_sum hf ix)
    exact sum_nonneg hf
  have e (p) (px : p ∈ x) : piece A G P w (multiplier G P h) x t p =
      share A G P w x t p + adj x (rows A x t) (x \ P) ∅ h p := by
    rw [point_piece P h px ht,free_uniform c gx ht nr]
  rw [sum_congr rfl e,freeScore,sum_add_distrib,sum_add_distrib]
  unfold f at hsum
  rw [sum_sub_distrib] at hsum
  exact le_sub_iff_add_le.mpr (by linarith only [hsum])

end
end FranklFive
#print axioms FranklFive.free_bound
