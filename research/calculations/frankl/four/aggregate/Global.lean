import aggregate.WeightedFlow
import aggregate.PureBlock

/-!
# Aggregating pure and mixed block estimates

The mixed-block argument may transfer weight between different
outputs. Only its total over all mixed blocks is needed here.
-/

namespace FranklFour
open Finset UnionClosed FranklGraph FranklTransversal
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
  {P : Finset n} {h : n → n} {w : n → Finset n → Finset n → ℚ}

/-- Use a mixed-block total bound together with the individual charge
caps to rule out a strictly rare family. -/
theorem global_contradiction (base : Setup A G P h) (upper : Upper A G P w)
    (hsend : ∀ p ∈ Active A, ∀ s ∈ A, Unavailable A p s →
      weight G P p ≤ ∑ t ∈ A.filter (Extends A s p), w p s t)
    (hmixed : (∑ t ∈ A, ∑ B ∈ (Blocks A t).filter (fun B ↦ (B ∩ Lights G P).Nonempty),
      net A (weight G P) w t B) ≤ 0) : False := by
  obtain ⟨p,hp⟩ := base.pne
  have pos := global_net_pos base.uc base.rare (fun q _ ↦ point_nonneg G P q)
    ⟨p,base.psub hp,positive_repr G hp⟩ hsend
  apply pos.not_ge
  refine le_trans (sum_le_sum ?_) hmixed
  intro t ht
  let mixed (B : Finset n) := (B ∩ Lights G P).Nonempty
  have hn : (∑ B ∈ (Blocks A t).filter (fun B ↦ ¬mixed B),
      net A (weight G P) w t B) ≤ 0 := by
    apply sum_nonpos
    intro B hB
    exact pure_nonpos base upper ht (mem_filter.mp hB).1 (mem_filter.mp hB).2
  rw [←sum_filter_add_sum_filter_not (Blocks A t) mixed]
  exact add_le_of_nonpos_right hn

end
end FranklFour
