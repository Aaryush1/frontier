import cells.MixedBase
import fiber.FiberScore

/-!
# Aggregate bound on blocks meeting light points
-/

namespace FranklFour
open Finset FranklTransversal
open scoped Classical

theorem mixed_nonpos {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
    {P : Finset n} {h : n → n} {w : n → Finset n → Finset n → ℚ}
    (st : Setup A G P h) (up : Upper A G P w) :
    (∑ t ∈ A, ∑ B ∈ (Blocks A t).filter (fun B ↦ (B ∩ Lights G P).Nonempty),
      net A (weight G P) w t B) ≤ 0 :=
  mixed_from_score st up FranklFiber.score_nonpos

end FranklFour
#print axioms FranklFour.mixed_nonpos
