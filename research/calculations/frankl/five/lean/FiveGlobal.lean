import FiveDef
import aggregate.WeightedFlow
import cells.BlockCells
import cells.Toggle

/-!
# Sharing charges, lock prices and toggle adjustments over generator cells

A point is visible in a cell when some row in it omits the point. A
charge or an upper toggle is visible at every active support. The lock
price is divided between exactly those supports where the lock is
visible. If there is no such support the deduction can be discarded.
-/

namespace FranklFive
open Finset UnionClosed FranklGraph FranklTransversal FranklFour
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
  {P x t s : Finset n} {h : n → n} {p : n}
  {w : n → Finset n → Finset n → ℚ}

def beta (P : Finset n) (p : n) : ℚ := if p ∈ P then 26 else 0

def Seen (A : Finset (Finset n)) (x t : Finset n) (p : n) : Prop :=
  ∃ s ∈ cell A x t, p ∉ s

def fans (A G : Finset (Finset n)) (t : Finset n) (p : n) :=
  (col G p).filter fun x => x ⊆ t ∧ Seen A x t p

def raw (A G : Finset (Finset n)) (P : Finset n) (w : n → Finset n → Finset n → ℚ)
    (t : Finset n) (p : n) : ℚ :=
  charge A w t p - (if Locked A p t then price G P p else 0) + 4 * beta P p * cellCost A p t

def share (A G : Finset (Finset n)) (P : Finset n) (w : n → Finset n → Finset n → ℚ)
    (x t : Finset n) (p : n) : ℚ :=
  if Seen A x t p then raw A G P w t p / (fans A G t p).card else 0

def excess (A : Finset (Finset n)) (x t : Finset n) (p : n) : ℚ :=
  (((cell A x t).filter (p ∉ ·)).card : ℚ) - ((cell A x t).filter (p ∈ ·)).card

def edges (A : Finset (Finset n)) (x t : Finset n) (p : n) : ℚ :=
  ((cell A x t).filter fun s => p ∉ s ∧ insert p s ∈ A).card

def piece (A G : Finset (Finset n)) (P : Finset n) (w : n → Finset n → Finset n → ℚ)
    (α : Finset n → n → ℚ) (x t : Finset n) (p : n) : ℚ :=
  share A G P w x t p + α x p * excess A x t p - beta P p * edges A x t p

lemma sees_input (uc : IsUnionClosed A) (ax : x ∈ A) (xt : x ⊆ t) (px : p ∈ x)
    (hs : s ∈ Inputs A p t) : Seen A x t p :=
  ⟨s,inputs_in_cell uc ax xt px hs,(mem_filter.mp hs).2.1.1⟩

lemma sees_top (xt : x ⊆ t) (px : p ∈ x) (ht : t.erase p ∈ A) : Seen A x t p := by
  refine ⟨_,cell_mem.mpr ⟨ht,?_⟩,notMem_erase _ _⟩
  apply Subset.antisymm (union_subset (erase_subset _ _) xt)
  intro q hq
  by_cases e : q = p
  · exact mem_union_right _ (e ▸ px)
  exact mem_union_left _ (mem_erase.mpr ⟨e,hq⟩)

lemma fan_mem : x ∈ fans A G t p ↔ x ∈ G ∧ p ∈ x ∧ x ⊆ t ∧ Seen A x t p := by
  simp only [fans,col,mem_filter,and_assoc]

lemma no_fans (c : Base A G P h) (ht : t ∈ A) (e : fans A G t p = ∅) :
    raw A G P w t p ≤ 0 := by
  have no (pt : p ∈ t) (f : ∀ x ∈ G, p ∈ x → x ⊆ t → Seen A x t p) : False := by
    obtain ⟨x,gx,px,xt⟩ := c.gen.2 _ ht _ pt
    have hx : x ∈ fans A G t p := fan_mem.mpr ⟨gx,px,xt,f x gx px xt⟩
    rw [e] at hx
    exact notMem_empty x hx
  have hi : Inputs A p t = ∅ := by
    apply eq_empty_of_forall_notMem
    intro s hs
    exact no (mem_filter.mp hs).2.2.2.1 (fun _ gx px xt => sees_input c.uc (c.gen.1 gx) xt px hs)
  have cost : cellCost A p t = 0 := if_neg (fun z => no z.1 fun _ _ px xt => sees_top xt px z.2)
  rw [raw,charge,hi,sum_empty,cost,mul_zero,add_zero,sub_nonpos]
  split
  · exact price_nonneg _ _ _
  exact le_rfl

lemma share_point (c : Base A G P h) (ht : t ∈ A) :
    raw A G P w t p ≤
      ∑ x ∈ (col G p).filter (· ⊆ t), share A G P w x t p := by
  simp only [share,←sum_filter,filter_filter,sum_const,nsmul_eq_mul]
  change _ ≤ ((fans A G t p).card : ℚ) * (_ / _)
  by_cases he : fans A G t p = ∅
  · rw [he,card_empty,Nat.cast_zero,zero_mul]
    exact no_fans c ht he
  have nz : ((fans A G t p).card : ℚ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)
  rw [mul_div_cancel₀ _ nz]

lemma share_sum (c : Base A G P h) (p : n) :
    (∑ t ∈ A, raw A G P w t p) ≤
      ∑ x ∈ col G p, ∑ t ∈ outputs A x, share A G P w x t p := by
  refine (sum_le_sum fun t ht => share_point (w:=w) (p:=p) c ht).trans_eq ?_
  simp_rw [outputs,sum_filter]
  rw [sum_comm]

lemma edge_sum (c : Base A G P h) (gx : x ∈ G) (_px : p ∈ x) :
    (∑ t ∈ outputs A x, edges A x t p) = ∑ t ∈ A, cellCost A p t := by
  unfold edges cellCost
  rw [←Nat.cast_sum,trace_partition c.uc (c.gen.1 gx),cell_toggle_bij,←sum_filter,sum_const]
  simp

lemma excess_sum (c : Base A G P h) (gx : x ∈ G) :
    0 ≤ ∑ t ∈ outputs A x, excess A x t p := by
  unfold excess
  rw [sum_sub_distrib,←Nat.cast_sum,←Nat.cast_sum,trace_partition c.uc (c.gen.1 gx),
    trace_partition c.uc (c.gen.1 gx),sub_nonneg]
  have h := A.card_filter_add_card_filter_not (p ∈ ·)
  have r := c.rare p
  exact_mod_cast (show (A.filter (p ∈ ·)).card ≤ (A.filter (p ∉ ·)).card by omega)

lemma piece_lower (c : Base A G P h) (α : Finset n → n → ℚ)
    (hn : ∀ x ∈ G, ∀ q ∈ x, 0 ≤ α x q) (p : n) :
    (∑ t ∈ A, charge A w t p) - ((A.filter (Locked A p)).card : ℚ) * price G P p ≤
      ∑ x ∈ col G p, ∑ t ∈ outputs A x, piece A G P w α x t p := by
  have he : (∑ x ∈ col G p, ∑ t ∈ outputs A x, beta P p * edges A x t p) =
      ((col G p).card : ℚ) * (beta P p * ∑ t ∈ A, cellCost A p t) := by
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_congr rfl ?_
    intro x hx
    obtain ⟨gx,px⟩ := mem_filter.mp hx
    rw [←mul_sum,edge_sum c gx px]
  have ha : 0 ≤ ∑ x ∈ col G p, ∑ t ∈ outputs A x, α x p * excess A x t p := by
    refine sum_nonneg fun x hx => ?_
    obtain ⟨gx,px⟩ := mem_filter.mp hx
    rw [←mul_sum]
    exact mul_nonneg (hn _ gx _ px) (excess_sum c gx)
  have hcost : 0 ≤ beta P p * ∑ t ∈ A, cellCost A p t :=
    mul_nonneg (by unfold beta; split <;> norm_num)
      (sum_nonneg (fun _ _ => by unfold cellCost; split <;> norm_num))
  have hb := mul_le_mul_of_nonneg_right (show ((col G p).card : ℚ) ≤ 4 by exact_mod_cast c.mult p)
    hcost
  have hs := share_sum (w:=w) c p
  unfold raw at hs
  rw [sum_add_distrib,sum_sub_distrib,←sum_filter,sum_const,nsmul_eq_mul,←mul_sum] at hs
  simp only [piece,sum_sub_distrib,sum_add_distrib,he]
  linarith only [hs,ha,hb]

lemma incidence (c : Base A G P h) (f : Finset n → n → ℚ) :
    (∑ p ∈ Active A, ∑ x ∈ col G p, f x p) = ∑ x ∈ G, ∑ p ∈ x, f x p := by
  simp_rw [col,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro x gx
  rw [←sum_filter]
  have e : (Active A).filter (· ∈ x) = x := by
    ext p
    exact mem_filter.trans (and_iff_right_of_imp fun hp => act_of_point (c.gen.1 gx) hp)
  rw [e]

theorem pieces_positive (c : Base A G P h) (fl : Flow A G P w) (α : Finset n → n → ℚ)
    (hn : ∀ x ∈ G, ∀ q ∈ x, 0 ≤ α x q) :
    0 < ∑ x ∈ G, ∑ t ∈ outputs A x, ∑ p ∈ x, piece A G P w α x t p := by
  have lower (p) (hp : p ∈ Active A) :
      ((A.filter (Unavailable A p)).card : ℚ) * price G P p ≤ ∑ t ∈ A, charge A w t p := by
    rw [total_per_point,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun s hs => fl.outgoing p hp s (mem_filter.mp hs).1 (mem_filter.mp hs).2)
  have hlt (p : n) :
      ((A.filter (Locked A p)).card : ℚ) < (A.filter (Unavailable A p)).card := by
    exact_mod_cast locked_lt c.rare p
  let f := fun x p => ∑ t ∈ outputs A x, piece A G P w α x t p
  have he : (∑ x ∈ G, ∑ t ∈ outputs A x, ∑ p ∈ x, piece A G P w α x t p) =
      ∑ p ∈ Active A, ∑ x ∈ col G p, f x p := by
    rw [incidence c]
    exact sum_congr rfl (fun _ _ => sum_comm)
  rw [he,←sum_const_zero (s:=Active A)]
  apply sum_lt_sum
  · intro p hp
    refine le_trans (sub_nonneg.mpr ?_) (piece_lower c α hn p)
    exact (mul_le_mul_of_nonneg_right (hlt p).le (price_nonneg G P p)).trans (lower p hp)
  obtain ⟨p,hp⟩ := c.pne
  refine ⟨p,c.psub hp,lt_of_lt_of_le (sub_pos.mpr ?_) (piece_lower c α hn p)⟩
  exact (mul_lt_mul_of_pos_right (hlt p) (by rw [price_max G P hp];norm_num)).trans_le
    (lower p (c.psub hp))

end
end FranklFive
#print axioms FranklFive.pieces_positive
