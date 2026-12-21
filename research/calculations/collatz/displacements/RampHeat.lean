import TwinWalk
/-!
# Elementary smoothing of periodic nonnegative functions

One round replaces each entry by the mean of itself and its successor.
The total is preserved and the decrease of the sum of squares controls
all one-step differences.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

def heat : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, j => f j
  | t+1, f, j => (heat t f j + heat t f (j+1))/2

def cyclic (D : ℕ) (f : ℕ → ℝ) : Prop := ∀ j, f (j+D) = f j

def heatSum (D : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range D, f j

def energy (D : ℕ) (f : ℕ → ℝ) := ∑ j ∈ range D, (f j)^2

variable {D : ℕ} {f : ℕ → ℝ}

@[simp] lemma heat_zero (f : ℕ → ℝ) : heat 0 f = f := rfl

lemma heat_next (t : ℕ) (f : ℕ → ℝ) (j : ℕ) :
    heat (t+1) f j = (heat t f j + heat t f (j+1))/2 := by rw [heat]

lemma cyclic.heat (hc : cyclic D f) (t : ℕ) : cyclic D (heat t f) := by
  induction t with
  | zero => exact hc
  | succ t ih =>
    intro j
    rw [heat_next,heat_next,ih j,show j+D+1=j+1+D by omega,ih (j+1)]

lemma cyclic.wrap (hc : cyclic D f) (G : ℝ → ℝ) :
    ∑ j ∈ range D, G (f (j+1)) = ∑ j ∈ range D, G (f j) := by
  have h := sum_range_succ' (fun j => G (f j)) D
  rw [sum_range_succ,show f D = f 0 by simpa using hc 0] at h
  exact (add_right_cancel h).symm

lemma heat_total (hc : cyclic D f) (t : ℕ) : heatSum D (heat t f) = heatSum D f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold heatSum
    simp only [heat_next,← sum_div,sum_add_distrib]
    rw [(hc.heat t).wrap (fun x => x),add_self_div_two]
    exact ih

lemma heat_energy (hc : cyclic D f) (t : ℕ) :
    ∑ j ∈ range D, (heat t f j - heat t f (j+1))^2 =
      4*(energy D (heat t f)-energy D (heat (t+1) f)) := by
  have h : 4*energy D (heat t f) =
      ∑ j ∈ range D, (2*(heat t f j)^2 + 2*(heat t f (j+1))^2) := by
    rw [sum_add_distrib,← mul_sum,← mul_sum,(hc.heat t).wrap (fun x => x^2)]
    unfold energy;ring
  rw [mul_sub,h,energy,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [heat_next]
  ring

lemma energy_bound (h : ∀ j, 0 ≤ f j) (D : ℕ) :
    energy D f ≤ (heatSum D f)^2 := by
  rw [sq,heatSum,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [sq]
  exact mul_le_mul_of_nonneg_right (single_le_sum (fun i _ => h i) hj) (h j)

lemma cyclic.values (hc : cyclic D f) (hp : 0 < D) (j : ℕ) :
    ∃ i < D, f j = f i := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < D
    · exact ⟨j,hj,rfl⟩
    obtain ⟨i,hi,he⟩ := ih (j-D) (by omega)
    exact ⟨i,hi,(by simpa only [Nat.sub_add_cancel (le_of_not_gt hj)] using hc (j-D) :
      f j = f (j-D)).trans he⟩

end
end CollatzVisits.Twins
