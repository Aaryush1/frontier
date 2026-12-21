import FranklDensity
import FranklGraph
/-! Combining the generator-density theorem with the 54-member proof. -/
namespace FranklGraph
open Finset UnionClosed
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}

/-- Seven generators suffice, independent of the ground size. -/
theorem seven_generators [Nonempty n] (ha : A ≠ {∅}) (uc : IsUnionClosed A)
    (gen : Generates A G) (small : G.card ≤ 7) :
    ∃ i : n, (1 / 2 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  by_cases h : A.card ≤ 54
  · exact FranklTrace.union_closed_54 ha uc h
  have p : 2 ^ G.card ≤ (2:ℕ)^7 := Nat.pow_le_pow_right (by decide) small
  exact dense_generators_half ha uc gen (by omega)
end FranklGraph
#print axioms FranklGraph.seven_generators
