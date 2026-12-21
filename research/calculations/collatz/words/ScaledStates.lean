import LateCloseness
import ClockShift
import ClockEstimate
import IndependentHeight

/-!
# Size and closeness at a collection of high states
-/
noncomputable section
namespace CollatzAlphabet
open Vocabulary Filter CollatzVisits

def state (x t : ℕ → ℕ) : BoundaryField := integral (fun n => (T^[t n] (x n):ℤ))
def ticks (x t : ℕ → ℕ) (n : ℕ) := oddCount (x n) (t n)
def corrected (x t : ℕ → ℕ) (n : ℕ) := scaled (x n) (t n)

variable {N x t s : ℕ → ℕ} {R L : ℕ}

lemma ticks_le (x t : ℕ → ℕ) (n : ℕ) : ticks x t n ≤ t n :=
  count_le _ _

lemma state_nz (hp : ∀ n, 0 < T^[t n] (x n)) : state x t ≠ 0 := by
  intro hz
  have he : (fun n => (Int.cast (T^[t n] (x n):ℤ):ℚ)) =ᶠ[horizon] (fun _ => (0:ℚ)) :=
    Germ.coe_eq.mp hz
  obtain ⟨n,h⟩ := he.exists
  exact (hp n).ne' (by simpa using h)

lemma state_moderate (hu : ∀ n, T^[t n] (x n) ≤ 2^(L*N n)) :
    Moderate N (state x t) := by
  refine ⟨1,0,L,one_pos,fun n => (T^[t n] (x n):ℤ),.of_forall ?_,?_⟩
  · simpa only [Int.natAbs_natCast] using hu
  have he : common N 1 0 = 1 := by
    apply Germ.coe_eq.mpr
    filter_upwards with n
    simp
  rw [he,mul_one]
  rfl

lemma state_allowance (hN : Tendsto N horizon atTop)
    (hp : ∀ n, 0 < T^[t n] (x n)) (hu : ∀ n, T^[t n] (x n) ≤ 2^(L*N n)) (v : Place) :
    speed N v (state x t) ≤ allowance L v := by
  let y (n : ℕ) : ℤ := T^[t n] (x n)
  apply le_of_tendsto (speed_tendsto hN v (fun n => (y n:ℚ)) (state_moderate hu))
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
  by_cases hv : v = 0
  · rw [allowance,if_pos hv]
    exact growth_int_upper hn (x:=y n) (by simpa [y] using hu n) v
  rw [allowance,if_neg hv]
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  have hn' : (y n:ℚ) ≠ 0 := by have := hp n; unfold y; positivity
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (mag_pos v hn')
    (local_upper_padic (y n) hv)
  simpa only [Real.logb_one] using h

lemma corrected_eq (x t : ℕ → ℕ) :
    (↑(corrected x t) : BoundaryField) = (↑(ratio t (ticks x t)) : BoundaryField) * state x t := by
  apply Germ.coe_eq.mpr
  filter_upwards with n
  change scaled (x n) (t n) = ratio t (ticks x t) n * (Int.cast (T^[t n] (x n):ℤ):ℚ)
  simp only [scaled,ratio,ticks,Int.cast_natCast]
  ring

lemma corrected_moderate (ht : ∀ n, t n ≤ R*N n)
    (hu : ∀ n, T^[t n] (x n) ≤ 2^(L*N n)) : Moderate N (↑(corrected x t)) := by
  rw [corrected_eq]
  exact (moderate_ratio ht (ticks_le x t)).mul (state_moderate hu)

lemma corrected_pos (hp : ∀ n, 0 < T^[t n] (x n)) (n : ℕ) : 0 < corrected x t n := by
  have := hp n
  unfold corrected scaled
  positivity

lemma corrected_ne (hp : ∀ n, 0 < T^[t n] (x n)) :
    (↑(corrected x t) : BoundaryField) ≠ 0 := by
  intro h
  have he : corrected x t =ᶠ[horizon] (fun _ => (0:ℚ)) := Germ.coe_eq.mp h
  obtain ⟨n,hn⟩ := he.exists
  exact (corrected_pos hp n).ne' hn

lemma corrected_close (hN : Tendsto N horizon atTop)
    (hs : ∀ n, s n ≤ R*N n) (ht : ∀ n, t n ≤ s n)
    (hu : ∀ n, T^[s n] (x n) ≤ 2^(L*N n)) (hv : ∀ n, T^[t n] (x n) ≤ 2^(L*N n))
    (hh : ∀ n u, t n ≤ u → u ≤ s n → 2^(N n) ≤ T^[u] (x n)) :
    AtMost (actualScale hN) 0 (speed N 0 (↑(corrected x s)) - 1/2)
      ((↑(corrected x s) : BoundaryField) - ↑(corrected x t)) := by
  refine exponential_error hN R _ _ (corrected_moderate hs hu)
    (corrected_moderate (fun n => (ht n).trans (hs n)) hv)
    (corrected_pos fun n => lt_of_lt_of_le (by positivity) (hh n _ (ht n) le_rfl)) ?_
  intro n
  apply le_trans (scaled_close (hh n) le_rfl (ht n))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs n) (scaled_nonneg _ _)

end CollatzAlphabet
