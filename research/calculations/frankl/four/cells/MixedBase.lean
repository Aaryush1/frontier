import cells.Toggle
import cells.Transfer

/-!
# Summing the fibre estimates

For a fixed generator all local deficit and lock counts partition the
global counts. Their contribution has the right sign by strict rarity.
The two-generator calculation controls the toggles. Finally each mixed
block is accounted for by exactly one enabled cell.
-/
namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y B C P : Finset n} {i j p q r : n} {h : n → n}
open FranklFiber
variable {w : n → Finset n → Finset n → ℚ}

lemma mixed_point (st : Setup A G P h) (gx : x ∈ G) (px : p ∈ x) :
    0 ≤ ∑ t ∈ outputs A x, (deficit (traces A x t) p - locks (traces A x t) p) := by
  unfold deficit locks
  simp_rw [trace_unavailable px,trace_locked px]
  rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,trace_partition st.uc (st.gen.1 gx),
    trace_partition st.uc (st.gen.1 gx),sub_nonneg]
  exact_mod_cast (locked_lt st.rare p).le

lemma mixed_coeff (st : Setup A G P h) (gx : x ∈ G) :
    0 ≤ ∑ t ∈ outputs A x, ∑ p ∈ x,
      coeff (x ∩ Lights G P) (x \ P) (cellGuard G P h x) p *
        (deficit (traces A x t) p - locks (traces A x t) p) := by
  rw [sum_comm]
  refine sum_nonneg ?_
  intro p px
  rw [← mul_sum]
  exact mul_nonneg (coeff_nonneg _ _ _ _) (mixed_point st gx px)

lemma mixed_adjustment (st : Setup A G P h) :
    0 ≤ ∑ x ∈ marked G P, ∑ t ∈ outputs A x,
      adjustment x (traces A x t) (x ∩ Lights G P) (x \ P) (cellGuard G P h x) := by
  unfold adjustment
  simp_rw [sum_add_distrib,← mul_sum]
  exact add_nonneg (sum_nonneg fun _ mx ↦ mixed_coeff st (mem_filter.mp mx).1)
    (mul_nonneg (by norm_num) (cell_adjust_nonneg st))

lemma mixed_swap (A G : Finset (Finset n)) (P : Finset n)
    (f : Finset n → Finset n → ℚ) :
    (∑ t ∈ A, ∑ x ∈ visible G P t, f x t) =
      ∑ x ∈ marked G P, ∑ t ∈ outputs A x, f x t := by
  simp_rw [visible,outputs,sum_filter]
  rw [sum_comm]

lemma mixed_count (st : Setup A G P h) (ht : t ∈ A) (f : Finset n → ℚ) :
    (∑ B ∈ (Blocks A t).filter (fun B ↦ (B ∩ Lights G P).Nonempty), f B) =
      ∑ x ∈ (visible G P t).filter (fun x ↦ cellLive A G P x t),
        f (losses x (traces A x t)) := by
  symm
  refine sum_bij (fun x _ ↦ losses x (traces A x t)) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨v,live⟩ := mem_filter.mp hx
    obtain ⟨m,xt⟩ := mem_filter.mp v
    exact live_block st (mem_filter.mp m).1 xt live
  · intro x hx y hy e
    exact live_unique (mem_filter.mp hx).1 (mem_filter.mp hy).1 (mem_filter.mp hx).2 e
  · intro B hb
    obtain ⟨x,v,live,e⟩ := block_live st ht hb
    exact ⟨x,mem_filter.mpr ⟨v,live⟩,e⟩
  intro _ _
  rfl

lemma mixed_row (st : Setup A G P h) (up : Upper A G P w) (ht : t ∈ A) :
    (∑ B ∈ (Blocks A t).filter (fun B ↦ (B ∩ Lights G P).Nonempty),
      net A (weight G P) w t B) ≤
      ∑ x ∈ visible G P t,
        balance x (traces A x t) (x ∩ Lights G P) (x \ P) (cellGuard G P h x) := by
  rw [mixed_count st ht,sum_filter]
  refine sum_le_sum ?_
  intro x hx
  obtain ⟨m,xt⟩ := mem_filter.mp hx
  split
  · next live =>
      exact cell_balance st up (mem_filter.mp m).1 (outputs_mem.mpr ⟨ht,xt⟩) live
  next no =>
    unfold cellLive at no
    simp only [balance,if_neg no,le_refl]

theorem mixed_from_score (st : Setup A G P h) (up : Upper A G P w)
    (score : ∀ {x : Finset n} {F : Finset (Finset n)} {l u d : Finset n},
      Valid x F l u d → balance x F l u d + adjustment x F l u d ≤ 0) :
    (∑ t ∈ A, ∑ B ∈ (Blocks A t).filter (fun B ↦ (B ∩ Lights G P).Nonempty),
      net A (weight G P) w t B) ≤ 0 := by
  have sum := sum_le_sum (s:=A) fun _ ht ↦ mixed_row st up ht
  rw [mixed_swap A G P (fun x t ↦
    balance x (traces A x t) (x ∩ Lights G P) (x \ P) (cellGuard G P h x))] at sum
  refine sum.trans ?_
  have hsum := sum_nonpos (s:=marked G P) (fun _ mx ↦ sum_nonpos
    (s:=outputs A _) (fun _ ht ↦ score (cell_valid st mx ht)))
  simp_rw [sum_add_distrib] at hsum
  exact (le_add_of_nonneg_right (mixed_adjustment st)).trans hsum
end
end FranklFour
#print axioms FranklFour.mixed_from_score
