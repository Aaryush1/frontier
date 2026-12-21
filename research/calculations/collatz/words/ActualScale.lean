import SpeedSum
import ScaleBases

/-!
# A scale from the three-place subspace theorem
-/
noncomputable section
namespace Vocabulary
open Filter

def actualScale {N : ℕ → ℕ} (hN : Tendsto N horizon atTop) : Scale BoundaryField where
  ring := moderateAlgebra hN
  rate := speed N
  const := speed_rat hN
  mul := fun v x hx y hy => speed_mul hN v x y hx hy
  add := fun v x hx y hy => speed_add hN v x y hx hy
  total := speed_total hN
  bases := scale_bases hN (speed_mul hN) (speed_upper hN) (common_balance hN)

end Vocabulary
