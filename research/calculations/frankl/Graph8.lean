import FranklDensity
import GraphProfiles

/-! Eight generators with arbitrary ground size. -/
namespace FranklGraph
open Finset UnionClosed
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}

/-- At most eight generators, with no restriction on the number of points. -/
theorem eight_generators [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (small : G.card ≤ 8) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases low : (active A).card ≤ 9
  · exact FranklTrace.union_closed_nine ha uc low
  have q : 2 ^ (G.card-5) ≤ (2:ℕ)^3 := Nat.pow_le_pow_right (by decide) (by omega)
  exact wide_generators_half ha uc gen (by omega)
end FranklGraph
#print axioms FranklGraph.eight_generators
