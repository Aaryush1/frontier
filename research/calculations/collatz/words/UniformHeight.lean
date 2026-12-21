import RelativeHeight
import HeightUpper
import ActualScale

/-!
# A bound independent of the number of summands and power ranges
-/
namespace Vocabulary
namespace LargeHeight

theorem impossible {q H : ℕ} (h : LargeHeight q H ((q+1)^2 * H + 1)) : False := by
  have he := h.upper_bound (actualScale h.tendsto) (fun _ hx => hx)
    h.coefficient_bound h.relative_bound
  change speed h.N 0 h.total - speed h.N 1 h.total ≤
    speed h.N 0 h.total - speed h.N 1 h.total - (↑((q+1)^2 * H + 1:ℕ):ℝ)
    + (q+1:ℝ)^2 * H at he
  push_cast at he
  linarith only [he]

end LargeHeight

theorem height_law : CollatzAlphabet.HeightLaw :=
  heightLaw_of_no_large fun q H => ⟨(q+1)^2 * H + 1,LargeHeight.impossible⟩

end Vocabulary
