import FiveMarks

/-!
# Per-point estimates in the absence of a common deficit

The visible-support count is at least two for each sender or top
toggle. For a sending lock it is at most three. These bounds let us use
a single affine price per role, with a fixed rebate for sending locks.
-/

namespace FranklFive
open Finset UnionClosed FranklGraph FranklTransversal FranklFour
open FranklQuartic (Shared)
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G Y : Finset (Finset n)}
  {P x y z t s U D : Finset n} {h : n → n} {p q : n}
  {w : n → Finset n → Finset n → ℚ}

def bid (U : Finset n) (p : n) : ℚ := if p ∈ U then 9 else 17/2
def deduction (U : Finset n) (p : n) : ℚ := if p ∈ U then 6 else 17/2
def rebate (U : Finset n) (p : n) : ℚ := if p ∈ U then 3 else 17/3

def soft (Y : Finset (Finset n)) (U : Finset n) (p : n) : ℚ :=
  bid U p * degree Y p + if {p} ∈ Y then 2 * toll U p
    else if SeenIn Y p then
      -(deduction U p + if 0 < degree Y p then rebate U p else 0)
    else 0

lemma charge_bound (fl : Flow A G P w) (gx : x ∈ G) (c : Base A G P h) (px : p ∈ x)
    (at' : t ∈ A) : charge A w t p ≤ 2 * bid (x \ P) p * (Inputs A p t).card := by
  by_cases nn : (Inputs A p t).Nonempty
  · obtain ⟨s,hs⟩ := nn
    obtain ⟨hb,hz⟩ := input_sender (act_of_point (c.gen.1 gx) px) hs
    by_cases hp : p ∈ P
    · have e : 2 * bid (x \ P) p = 17 := by norm_num [bid,hp]
      rw [e]
      exact fl.maximal _ at' _ hb _ hz hp
    have h' := fl.minor _ at' _ hb _ hz hp
    rw [price_sub G P hp] at h'
    have hb' : 2 * bid (x \ P) p = 18 := by norm_num [bid,px,hp]
    rw [hb']
    have hm : ((min (Inputs A p t).card (FranklFour.Minor.cap 4
        (senders A t (Lost A t p)).card) : ℕ) : ℚ) ≤ (Inputs A p t).card := by
      exact_mod_cast min_le_left _ _
    split_ifs at h' <;> linarith [Nat.cast_nonneg (α:=ℚ) (Inputs A p t).card]
  simp [charge,not_nonempty_iff_eq_empty.mp nn]

private lemma top_price {k m z : ℚ} (hk : 2 ≤ k) (hm : 0 ≤ m)
    (hz : z ≤ 2 * bid U p * m) :
    (z + 4 * toll U p) / k ≤ bid U p * m + 2 * toll U p := by
  have hn : 0 ≤ bid U p * m + 2 * toll U p := by
    unfold bid toll
    split <;> positivity
  apply (div_le_iff₀ (by linarith : 0 < k)).mpr
  exact le_trans (by linarith only [hz]) (mul_le_mul_of_nonneg_left hk hn)

private lemma send_price {k m z : ℚ} (hk : 2 ≤ k) (hk' : k ≤ 3) (hm : 1 ≤ m)
    (hz : z ≤ 2 * bid U p * m) :
    (z - rate U ∅ p) / k ≤ bid U p * m + -(deduction U p + rebate U p) := by
  apply (div_le_iff₀ (by linarith : 0 < k)).mpr
  by_cases h : 0 ≤ bid U p * m + -(deduction U p + rebate U p)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hk h)
    unfold bid rate deduction rebate at *
    simp only [notMem_empty,if_false]
    split_ifs at * <;> linarith
  have hs := mul_le_mul_of_nonpos_left hk' (le_of_not_ge h)
  refine le_trans ?_ hs
  unfold bid rate deduction rebate at *
  simp only [notMem_empty,if_false]
  split_ifs at * <;> linarith

private lemma bare_price {k : ℚ} (hk : 0 < k) (hk' : k ≤ 4) (hs : p ∈ U → k ≤ 3) :
    (0 - rate U ∅ p) / k ≤ -(deduction U p) := by
  apply (div_le_iff₀ hk).mpr
  by_cases hp : p ∈ U
  · norm_num [rate,deduction,hp]
    linarith [hs hp]
  norm_num [rate,deduction,hp]
  linarith

lemma free_uniform (c : Base A G P h) (gx : x ∈ G) (ht : t ∈ outputs A x)
    (nr : roots x (rows A x t) = ∅) : priv G x = ∅ := by
  by_cases ne : x.Nonempty
  · have sub := (c.valid gx ne ht).rare
    rw [nr] at sub
    exact Subset.antisymm sub (empty_subset _)
  apply eq_empty_of_forall_notMem
  intro p hp
  exact ne ⟨p,(mem_filter.mp hp).1⟩

lemma free_soft (c : Base A G P h) (fl : Flow A G P w)
    (gx : x ∈ G) (px : p ∈ x) (ht : t ∈ outputs A x)
    (nr : roots x (rows A x t) = ∅) :
    share A G P w x t p ≤ soft (rows A x t) (x \ P) p := by
  obtain ⟨at',xt⟩ := outputs_mem.mp ht
  have pt := xt px
  have hb := charge_bound fl gx c px at'
  simp only [share,soft,row_degree c gx px ht,row_top px ht,←row_seen pt]
  by_cases top : t.erase p ∈ A
  · have seen := sees_top xt px top
    have h2 : (2:ℚ) ≤ (fans A G t p).card := by
      exact_mod_cast rootless_two c gx px ht nr (Or.inr top)
    simp only [if_pos seen,raw,Locked,top,not_true_eq_false,and_false,if_false,
      sub_zero,cellCost,pt,and_self,if_true,mul_one,point_toll P px]
    exact top_price h2 (Nat.cast_nonneg _) hb
  rw [if_neg top]
  by_cases seen : Seen A x t p
  · have hk : (0:ℚ) < (fans A G t p).card := by exact_mod_cast fan_pos gx px xt seen
    have hr : price G P p = rate (x \ P) ∅ p := by
      rw [point_rate G P px,free_uniform c gx ht nr]
    have cost : cellCost A p t = 0 := if_neg (fun e => top e.2)
    rw [if_pos seen,if_pos seen,raw,if_pos (show Locked A p t from ⟨pt,top⟩),cost,
      mul_zero,add_zero,hr]
    by_cases nn : (Inputs A p t).Nonempty
    · obtain ⟨s,hs⟩ := nn
      have h2 : (2:ℚ) ≤ (fans A G t p).card := by
        exact_mod_cast rootless_two c gx px ht nr (Or.inl ⟨s,hs⟩)
      have h3 : ((fans A G t p).card : ℚ) ≤ 3 := by exact_mod_cast fan_three c at' hs
      have hn : 0 < (Inputs A p t).card := card_pos.mpr ⟨s,hs⟩
      rw [if_pos hn]
      exact send_price h2 h3 (by exact_mod_cast hn : (1:ℚ) ≤ (Inputs A p t).card) hb
    have h4 : ((fans A G t p).card : ℚ) ≤ 4 := by
      exact_mod_cast (card_le_card (fans_subset A G t p)).trans (c.mult p)
    have hs : p ∈ x \ P → ((fans A G t p).card : ℚ) ≤ 3 := by
      intro hp
      exact_mod_cast (card_le_card (fans_subset A G t p)).trans
        (c.sub_three (act_of_point at' pt) (mem_sdiff.mp hp).2)
    simpa only [charge,not_nonempty_iff_eq_empty.mp nn,sum_empty,card_empty,Nat.cast_zero,
      mul_zero,zero_add,lt_self_iff_false,if_false,add_zero] using bare_price hk h4 hs
  have he : Inputs A p t = ∅ := eq_empty_of_forall_notMem fun _ hs =>
    seen (sees_input c.uc (c.gen.1 gx) xt px hs)
  simp [seen,he]

end
end FranklFive
#print axioms FranklFive.free_soft
