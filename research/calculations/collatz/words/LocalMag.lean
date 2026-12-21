import Mathlib

/-!
# Three local magnitudes on rational numbers
-/
noncomputable section
namespace Vocabulary

def localMag (v : Fin 3) (x : ℚ) : ℝ :=
  if v = 0 then |(x:ℝ)| else if v = 1 then (padicNorm 2 x : ℝ) else (padicNorm 3 x : ℝ)

@[simp] lemma localMag_inf (x : ℚ) : localMag 0 x = |(x:ℝ)| := rfl
@[simp] lemma localMag_two (x : ℚ) : localMag 1 x = (padicNorm 2 x : ℝ) := rfl
@[simp] lemma localMag_three (x : ℚ) : localMag 2 x = (padicNorm 3 x : ℝ) := rfl

end Vocabulary
