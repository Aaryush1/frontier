import ClockGap
import ModeratePower
import ActualScale
import UnitFromVariables

/-!
# Moving units for the state and its scaled height

At 2 the logarithmic rate of the ratio of powers records the elapsed
time, including when the initial state varies with the scale.
-/
noncomputable section
namespace Vocabulary
open Filter Topology

def ratio (t k : ℕ → ℕ) (n : ℕ) : ℚ := (2:ℚ)^(t n)/3^(k n)

variable {N t k : ℕ → ℕ} {R : ℕ}

lemma moderate_ratio (ht : ∀ n, t n ≤ R*N n) (hk : ∀ n, k n ≤ t n) :
    Moderate N (↑(ratio t k)) := by
  have h := moderate_power N (fun n => (t n:ℤ)) (fun n => -(k n:ℤ)) (R+R)
    (fun n => by simp only [Int.natAbs_natCast,Int.natAbs_neg,add_mul]
                 exact Nat.add_le_add (ht n) ((hk n).trans (ht n)))
  unfold ratio
  simpa only [div_eq_mul_inv,zpow_neg,zpow_natCast] using h

lemma ratio_time (hN : Tendsto N horizon atTop)
    (ht : ∀ n, t n ≤ R*N n) (hk : ∀ n, k n ≤ t n) :
    Tendsto (fun n => (t n:ℝ) / (N n:ℝ)) horizon (𝓝 (-speed N 1 (↑(ratio t k)))) := by
  apply (speed_tendsto hN 1 (ratio t k) (moderate_ratio ht hk)).neg.congr'
  filter_upwards with n
  have hp : (2:ℚ)^(t n) ≠ 0 := by positivity
  have hr : (3:ℚ)^(k n) ≠ 0 := by positivity
  have he : localMag 1 (ratio t k n) * localMag 1 (3^(k n)) =
      localMag 1 (2^(t n)) := by rw [← mag_mul,ratio,div_mul_cancel₀ _ hr]
  have hh := clock_gap (k n) (t n)
  rw [← he,Real.logb_mul (mag_pos 1 (show ratio t k n ≠ 0 from div_ne_zero hp hr)).ne' (mag_pos 1 hr).ne'] at hh
  change -(Real.logb 2 (localMag 1 (ratio t k n))/(N n:ℝ)) = _
  rw [← neg_div,show -Real.logb 2 (localMag 1 (ratio t k n)) = t n by linarith only [hh]]

lemma clear_ratio {a b : BoundaryField}
    (h : a * integral (fun n => (2:ℤ)^(t n)) =
      b * integral (fun n => (3:ℤ)^(k n))) :
    a * (↑(ratio t k) : BoundaryField) = b := by
  let y := integral (fun n => (3:ℤ)^(k n))
  have hn : y ≠ 0 := by
    intro hz
    have he : (fun n => (Int.cast ((3:ℤ)^(k n)) : ℚ)) =ᶠ[horizon] (fun _ => (0:ℚ)) := Germ.coe_eq.mp hz
    obtain ⟨n,hx⟩ := he.exists
    norm_num at hx
  have he : (↑(ratio t k) : BoundaryField) * y = integral (fun n => (2:ℤ)^(t n)) := by
    apply Germ.coe_eq.mpr
    filter_upwards with n
    push_cast
    unfold ratio
    exact div_mul_cancel₀ _ (by positivity)
  exact mul_right_cancel₀ hn (by rw [mul_assoc,he]; exact h)

lemma time_separation (hN : Tendsto N horizon atTop)
    {s l : ℕ → ℕ} {D : ℕ}
    (ht : ∀ n, t n ≤ R*N n) (hk : ∀ n, k n ≤ t n)
    (hs : ∀ n, s n ≤ R*N n) (hl : ∀ n, l n ≤ s n)
    (hd : ∀ n, t n + D*N n ≤ s n) :
    (D:ℝ) ≤ speed N 1 (↑(ratio t k)) - speed N 1 (↑(ratio s l)) := by
  have hh := (ratio_time hN hs hl).sub (ratio_time hN ht hk)
  rw [neg_sub_neg] at hh
  apply ge_of_tendsto hh
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  rw [← sub_div,le_div_iff₀ (by positivity : (0:ℝ)<N n),le_sub_iff_add_le']
  exact_mod_cast hd n

end Vocabulary
