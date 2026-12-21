import Places23
import Evertse1984.SUnitSums

/-!
# Discharging the Diophantine input

The only estimate from Subspace-Theorems needed in this file is
NumberField.exists_pos_forall_placeProd_le (Evertse's Theorem 2).
We apply it over the rationals, with ε = 1/p. The local product
is definitionally the instance evaluated in Places23.lean.
-/
namespace CollatzPieces

theorem place_bound {p : ℕ} (hp : 0 < p) : PlaceBound p := by
  intro ι _
  obtain ⟨C,hc,he⟩ := NumberField.exists_pos_forall_placeProd_le
    primePair ι (ε := (p:ℝ)⁻¹) (by positivity)
  exact ⟨C,hc,he selected⟩

theorem valuation_cost {p : ℕ} (hp : 0 < p) : ValuationCost p :=
  ((place_bound hp).integer.powerEstimate hp).valuation

theorem valuation_bound : ValuationBound :=
  (valuation_cost (by decide : 0 < 4)).simple

end CollatzPieces

#print axioms NumberField.exists_pos_forall_placeProd_le
#print axioms CollatzPieces.valuation_cost
#print axioms CollatzPieces.valuation_bound
