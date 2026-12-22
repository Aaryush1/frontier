import SquareCases

/-! # Certificate charges and the coarse estimate for one point -/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal FranklFour FranklFive FranklFive.M
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {f : n → ℕ} {v : Tile} {l u i : ℕ} {w : n → Finset n → Finset n → ℚ}
  {α : Finset n → n → ℚ}

def startAt (v : Tile) (l i : ℕ) : ℚ :=
  if l &&& v.s.axis i == 0 then (120 * v.mark i : ℕ) else 0
def billAt (v : Tile) (l i : ℕ) : ℚ :=
  if l &&& v.s.axis i != 0 then v.pin i else 0
def reduceAt (v : Tile) (l u i : ℕ) (b : Bool) : ℚ :=
  if b then if l.testBit (bit i) && !v.alone l u i then (20 * v.toll i * v.mult i : ℕ) else 0
  else 0
def singleAt (v : Tile) (y i : ℕ) : ℚ :=
  if y = bit i then v.single i else 0
def cutAt (v : Tile) (u y i : ℕ) : ℚ :=
  if marked u y i then v.cut i else 0

lemma start_nonneg (v : Tile) (l i : ℕ) : 0 ≤ startAt v l i := by
  rw [startAt]; split <;> positivity

lemma bill_le (v : Tile) (l i : ℕ) : billAt v l i ≤ v.pin i := by
  rw [billAt]; split <;> simp

variable (d : Cell A G P h w x t v f)
include d

lemma Cell.cut (a : View (codes f (rows A x t)) l u) (px : p ∈ x) :
    (∑ y ∈ Rest (rows A x t), cutAt v u (code f y) (f p)) ≤
      if t.erase p ∉ A ∧ (Inputs A p t).Nonempty then (v.cut (f p) : ℚ) else 0 := by
  unfold cutAt
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  split
  · have h := d.m.lab.mark_count d.valid a px
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by exact_mod_cast h)
  rename_i e
  have emp : ((Rest (rows A x t)).filter fun y => marked u (code f y) (f p)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨_,nq,hi⟩ := d.m.lab.mark_active d.valid a px (mem_filter.mp hy).1 (mem_filter.mp hy).2
    rw [row_degree d.base d.gx px d.ht] at hi
    exact e ⟨mt (row_top px d.ht).mpr nq,card_pos.mp hi⟩
  simp [emp]

lemma Cell.single (px : p ∈ x) :
    (∑ y ∈ Rest (rows A x t), singleAt v (code f y) (f p)) =
      if t.erase p ∈ A then (v.single (f p) : ℚ) else 0 := by
  calc
    _ = ∑ y ∈ Rest (rows A x t), if y = {p} then (v.single (f p) : ℚ) else 0 := by
      refine sum_congr rfl ?_
      intro y hy
      simp only [singleAt,d.m.lab.bit_row px (rest_sub d.valid hy)]
    _ = _ := by
      rw [sum_ite_eq']
      simp [rest_mem,row_top px d.ht]

lemma Cell.known_top (a : View (codes f (rows A x t)) l u) (px : p ∈ x)
    (k : l.testBit (bit (f p)) = true) : t.erase p ∈ A := by
  have h := d.m.lab.known_mem d.valid a (singleton_subset_iff.mpr px) (by rwa [code_singleton])
  exact (row_top px d.ht).mp (rest_mem.mp h).1

lemma Cell.reduce (a : View (codes f (rows A x t)) l u) (px : p ∈ x) (b : Bool) :
    reduceAt v l u (f p) b ≤ if t.erase p ∈ A then third v l u (f p) else 0 := by
  unfold reduceAt
  split_ifs
  · rename_i _ he _
    rw [Bool.and_eq_true,Bool.not_eq_true'] at he
    have na := he.2
    rw [third,if_pos na]
  · rename_i _ he ht
    rw [Bool.and_eq_true] at he
    exact (ht (d.known_top a px he.1)).elim
  all_goals first | exact le_rfl | exact third_nonneg _ _ _ _

lemma Cell.invisible (a : View (codes f (rows A x t)) l u) (px : p ∈ x)
    (ns : ¬Seen A x t p) :
    residual A G P w x t p ≤ startAt v l (f p) - billAt v l (f p) := by
  have eq : l &&& v.s.axis (f p) = 0 := by
    by_contra ne
    exact ns ((row_seen (d.xt px)).mpr (d.m.lab.visited d.valid a px ne))
  have nt : {p} ∉ rows A x t := fun e =>
    ns (sees_top d.xt px ((row_top px d.ht).mp e))
  rw [residual,share,if_neg ns,zero_add,gift,vtop,if_neg nt,mul_zero,sub_zero,
    startAt,billAt,eq]
  simp only [beq_self_eq_true,if_true,bne_self_eq_false,Bool.false_eq_true,if_false,sub_zero,d.m.mark_eq px]
  split
  · exact le_rfl
  exact bonus_nonneg _ _ _

lemma Cell.coarse (a : View (codes f (rows A x t)) l u) (px : p ∈ x)
    (nr : roots x (rows A x t) = ∅) (b : Bool) :
    residual A G P w x t p ≤ startAt v l (f p) - billAt v l (f p) - reduceAt v l u (f p) b +
      ∑ y ∈ Rest (rows A x t),
        (bid v l (code f y) (f p) + singleAt v (code f y) (f p) - cutAt v u (code f y) (f p)) := by
  rw [sum_sub_distrib,sum_add_distrib,d.single px]
  have cut := d.cut a px
  have red := d.reduce a px b
  have sb := start_nonneg v l (f p)
  have pb := bill_le v l (f p)
  change _ ≤ _ + (offers v f (rows A x t) l p + _ - _)
  by_cases he : t.erase p ∈ A
  · simp only [he,not_true_eq_false,false_and,if_true,if_false] at cut red ⊢
    linarith only [d.at_top a px nr he,cut,red,sb,pb]
  simp only [he,not_false_eq_true,true_and,if_false] at cut red ⊢
  by_cases seen : Seen A x t p
  · linarith only [d.at_lock a px nr seen he,cut,red,sb,pb]
  have no : ¬(Inputs A p t).Nonempty := fun ⟨_,hs⟩ =>
    seen (sees_input d.base.uc (d.base.gen.1 d.gx) d.xt px hs)
  rw [if_neg no] at cut
  linarith only [d.invisible a px seen,red,cut,offers_nonneg v f (rows A x t) l p]

end
end FranklSquare
#print axioms FranklSquare.Cell.coarse

