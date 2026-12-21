import QuarticDef

/-!
# Aggregating charges over all unavailable inputs

Strict rarity forces total charges to exceed total lock prices when
every unavailable input sends the point price and at least one active
price is positive. Grouping charges by their lost blocks can only
increase this excess, because distinct blocks spend disjoint locks.
-/

namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {A : Finset (Finset n)}
  {W : n → ℚ} {w : n → Finset n → Finset n → ℚ}

lemma sender_total (A : Finset (Finset n)) (w : n → Finset n → Finset n → ℚ)
    (t : Finset n) :
    (∑ B ∈ Blocks A t, ∑ p ∈ senders A t B, charge A w t p) =
      ∑ p ∈ Active A, charge A w t p := by
  let Z := (Active A).filter fun p ↦ (Inputs A p t).Nonempty
  have hz (p) (hp : p ∈ Z) : Lost A t p ∈ Blocks A t := by
    obtain ⟨ha,s,hs⟩ := mem_filter.mp hp
    have hh : (⟨p,s⟩ : Entry n) ∈ Pairs A t := mem_sigma.mpr ⟨ha,hs⟩
    exact mem_image.mpr ⟨⟨p,s⟩,hh,rfl⟩
  have eq (B) (_ : B ∈ Blocks A t) : senders A t B = Z.filter (fun p ↦ Lost A t p = B) := by
    ext p
    constructor
    · intro hp
      obtain ⟨⟨q,s⟩,ha,he⟩ := mem_image.mp hp
      change q = p at he
      subst q
      obtain ⟨hh,hb⟩ := mem_filter.mp ha
      obtain ⟨hm,hs⟩ := mem_sigma.mp hh
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hm,s,hs⟩,hb⟩
    intro hp
    obtain ⟨hm,hb⟩ := mem_filter.mp hp
    obtain ⟨ha,s,hs⟩ := mem_filter.mp hm
    exact mem_image.mpr ⟨⟨p,s⟩,mem_filter.mpr ⟨mem_sigma.mpr ⟨ha,hs⟩,hb⟩,rfl⟩
  have he : (∑ B ∈ Blocks A t, ∑ p ∈ senders A t B, charge A w t p) =
      ∑ B ∈ Blocks A t, ∑ p ∈ Z.filter (fun p ↦ Lost A t p = B), charge A w t p :=
    sum_congr rfl (fun B hB ↦ by rw [eq B hB])
  rw [he,sum_fiberwise_of_maps_to hz]
  refine sum_subset (filter_subset _ _) ?_
  intro p hp hz'
  have hem : Inputs A p t = ∅ :=
    not_nonempty_iff_eq_empty.mp (fun h ↦ hz' (mem_filter.mpr ⟨hp,h⟩))
  simp [charge,hem]

lemma lock_total (uc : IsUnionClosed A)
    (hw : ∀ p ∈ Active A, 0 ≤ W p) (t : Finset n) (ht : t ∈ A) :
    (∑ B ∈ Blocks A t, ∑ p ∈ B ∩ Locks A t, W p) ≤
      ∑ p ∈ (Active A).filter (fun p ↦ Locked A p t), W p := by
  let K : Finset n → Finset n := fun B ↦ B ∩ Locks A t
  have dis : Set.PairwiseDisjoint (↑(Blocks A t)) K := by
    intro B hb C hc ne
    exact (disjoint_blocks uc hb hc ne).mono inter_subset_left inter_subset_left
  rw [←sum_biUnion dis]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ ↦ hw p (mem_filter.mp hp).1)
  intro p hp
  obtain ⟨B,_,hm⟩ := mem_biUnion.mp hp
  obtain ⟨pt,hl⟩ := mem_filter.mp (mem_inter.mp hm).2
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨t,ht,pt⟩,hl⟩

lemma total_per_point (w : n → Finset n → Finset n → ℚ)
    (A : Finset (Finset n)) (p : n) :
    (∑ t ∈ A, charge A w t p) =
      ∑ s ∈ A.filter (Unavailable A p), ∑ t ∈ A.filter (Extends A s p), w p s t := by
  have he : (∑ s ∈ A.filter (Unavailable A p), ∑ t ∈ A.filter (Extends A s p), w p s t) =
      ∑ s ∈ A, ∑ t ∈ A.filter (Extends A s p), w p s t := by
    refine sum_subset (filter_subset _ _) ?_
    intro s hs hn
    apply sum_eq_zero
    intro t ht
    exact (hn (mem_filter.mpr ⟨hs,(mem_filter.mp ht).2.1⟩)).elim
  rw [he]
  simp only [charge,Inputs,sum_filter]
  exact sum_comm

lemma total_per_lock (W : n → ℚ) (A : Finset (Finset n)) :
    (∑ t ∈ A, ∑ p ∈ (Active A).filter (fun p ↦ Locked A p t), W p) =
      ∑ p ∈ Active A, ((A.filter (Locked A p)).card : ℚ) * W p := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro p _
  rw [←sum_filter,sum_const,nsmul_eq_mul]

theorem global_net_pos (uc : IsUnionClosed A) (rare : Rare A)
    (hw : ∀ p ∈ Active A, 0 ≤ W p) (hpos : ∃ p ∈ Active A, 0 < W p)
    (hsend : ∀ p ∈ Active A, ∀ s ∈ A, Unavailable A p s →
      W p ≤ ∑ t ∈ A.filter (Extends A s p), w p s t) :
    0 < ∑ t ∈ A, ∑ B ∈ Blocks A t, net A W w t B := by
  simp only [net,sum_sub_distrib,sender_total]
  apply sub_pos.mpr
  refine lt_of_le_of_lt (sum_le_sum (fun t ht ↦ lock_total uc hw t ht)) ?_
  rw [total_per_lock,sum_comm (s:=A)]
  have hlt (p : n) :
      ((A.filter (Locked A p)).card : ℚ) < (A.filter (Unavailable A p)).card := by
    exact_mod_cast locked_lt rare p
  have lower (p) (hp : p ∈ Active A) :
      ((A.filter (Unavailable A p)).card : ℚ) * W p ≤ ∑ t ∈ A, charge A w t p := by
    rw [total_per_point,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum (fun s hs ↦ hsend p hp s (mem_filter.mp hs).1 (mem_filter.mp hs).2)
  apply sum_lt_sum
  · intro p hp
    exact (mul_le_mul_of_nonneg_right (hlt p).le (hw p hp)).trans (lower p hp)
  obtain ⟨p,hp,hp'⟩ := hpos
  exact ⟨p,hp,(mul_lt_mul_of_pos_right (hlt p) hp').trans_le (lower p hp)⟩

end
end FranklFour
