import PairInequality

/-!
# Cancellation over all rows with the same outside
-/
open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights FranklOverlap
open scoped Classical
namespace FranklTwin
noncomputable section

variable {n : Type*} [DecidableEq n] {A G H : Finset (Finset n)}
variable {K U Y s t u v w x y z : Finset n} {a b c d i j : n}

lemma Pair.pay_fiber (h : Pair G K a b) (gen : Generates A G) (uc : IsUnionClosed A)
    (hy : Y ∈ A.image (base K a b)) :
    0 ≤ ∑ s ∈ A.filter (base K a b · = Y), combined G K a b s := by
  have top := h.top gen uc hy
  have z := pay (I := access G K a b Y False) (J := access G K b a Y False)
    (P := access G K a b Y True) (Q := access G K b a Y True)
    (X := full A K a b Y True False) (Y := full A K a b Y False True)
    (W := full A K a b Y True True)
    (U := low A G K a b Y False False) (V := low A G K a b Y True False)
    (R := low A G K a b Y False True) (Z := low A G K a b Y True True)
    access_mono access_mono (low_access gen) (fun e ↦ low_access gen (low_swap.mp e))
    (fun e ↦ low_access gen (low_swap.mp e)) (low_access gen) (h.from_low gen uc)
    (fun e ↦ full_swap.mpr (h.symm.from_low gen uc (low_swap.mp e)))
    (h.from_low gen uc) (fun e ↦ full_swap.mpr (h.symm.from_low gen uc (low_swap.mp e)))
    (h.low_not_full gen) (h.low_not_full gen) (h.low_not_full gen) (h.low_not_full gen)
  have m := add_le_add (add_le_add (add_le_add
    (h.sum_cell gen Y False False) (h.sum_cell gen Y True False))
    (h.sum_cell gen Y False True)) (h.sum_cell gen Y True True)
  simp only [true_and,false_and,yes top,yes trivial,no (show ¬False from id)]
    at m
  rw [four]
  exact z.trans (le_trans (by ring_nf; exact le_rfl) m)

lemma Pair.total_score (h : Pair G K a b) (gen : Generates A G) (uc : IsUnionClosed A) :
    0 ≤ ∑ s ∈ A, combined G K a b s := by
  have hf : ∀ s ∈ A, base K a b s ∈ A.image (base K a b) := fun _ hs ↦ mem_image_of_mem _ hs
  rw [←sum_fiberwise_of_maps_to hf]
  exact sum_nonneg fun _ hy ↦ h.pay_fiber gen uc hy

lemma core_bound (hc : c ∈ K) (hd : d ∈ K) (ne : c ≠ d) (s : Finset n) :
    coreScore K s ≤ 2 * bit (c ∈ s) + 2 * bit (d ∈ s) - 2 := by
  unfold coreScore
  split
  next f => rw [yes (f hc),yes (f hd)];omega
  split
  next e =>
    by_cases h : c ∈ s
    · rw [yes h]
      have := bit_mem (d ∈ s)
      omega
    have g : d ∈ s := by
      by_contra v
      exact ne (card_le_one.mp e.le c (mem_sdiff.mpr ⟨hc,h⟩) d (mem_sdiff.mpr ⟨hd,v⟩))
    rw [yes g,no h]
    omega
  have := bit_mem (d ∈ s)
  have := bit_mem (c ∈ s)
  omega

lemma sum_bit (A : Finset (Finset n)) (c : n) :
    (∑ s ∈ A, bit (c ∈ s)) = #(A.filter (c ∈ ·)) := by
  calc
    _ = ∑ _s ∈ A.filter (c ∈ ·), (1:ℤ) := by
      rw [sum_filter]
      exact sum_congr rfl (fun x _ ↦ by by_cases h : c ∈ x <;> simp [bit,h])
    _ = _ := by simp

lemma core_loss (rare : Rare A) (big : 2 ≤ #K) :
    (∑ s ∈ A, coreScore K s) < 0 := by
  obtain ⟨c,hc,d,hd,ne⟩ := one_lt_card.mp big
  refine lt_of_le_of_lt (sum_le_sum (fun s (_ : s ∈ A) ↦ core_bound hc hd ne s)) ?_
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_bit,sum_const,nsmul_eq_mul]
  have r := rare c
  have q := rare d
  omega

theorem Pair.value_pos (h : Pair G K a b) (gen : Generates A G) (uc : IsUnionClosed A)
    (rare : Rare A) (big : 2 ≤ #K) :
    0 < value A G (insert a K) + value A G (insert b K) := by
  have q := h.total_score gen uc
  simp_rw [h.rewrite,sum_add_distrib] at q
  unfold value
  linarith only [q,core_loss rare big]

end
end FranklTwin

#print axioms FranklTwin.Pair.total_score
#print axioms FranklTwin.Pair.value_pos
