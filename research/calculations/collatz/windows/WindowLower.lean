import WindowSelect
import WindowCentral
/-!
# Lower bounds for the expected excess population

At m shortcut steps, an interval of at least 2^m points has all
heights from 0 to m. At m+n steps the expected excess is at least
m times any atom of the n-bit binomial law.
-/
open Real
namespace CollatzVisits.Windows
noncomputable section

variable {m H : ℕ}

theorem population_choose (hh : 2^m ≤ H) (n r : ℕ) :
    (m:ℝ) * (n.choose r:ℝ) ≤ 2^n * batch (m+n) (seen excess) (window H) := by
  have h : (0:ℝ) < 2^n := by positivity
  rw [mul_comm ((2:ℝ)^n),← div_le_iff₀ h]
  apply window.propagate hh
  intro D hd
  rw [div_le_iff₀ h,mul_comm _ ((2:ℝ)^n)]
  exact hd.select n r

theorem population_lower (hh : 2^m ≤ H) (n : ℕ) :
    (m:ℝ) ≤ √(2*(n:ℝ)+3) * batch (m+n) (seen excess) (window H) := by
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^n)
  calc
    _ ≤ (m:ℝ) * (√(2*(n:ℝ)+3) * (n.choose (n/2):ℝ)) :=
      mul_le_mul_of_nonneg_left (central n) (by positivity)
    _ = √(2*(n:ℝ)+3) * ((m:ℝ) * (n.choose (n/2):ℝ)) := by ring
    _ ≤ _ := by
      rw [mul_assoc _ _ ((2:ℝ)^n),mul_comm _ ((2:ℝ)^n)]
      exact mul_le_mul_of_nonneg_left (population_choose hh n (n/2)) (sqrt_nonneg _)

end
end CollatzVisits.Windows
