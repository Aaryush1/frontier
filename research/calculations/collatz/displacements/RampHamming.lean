import RampLift
import TwinBlocks
/-!
# Hamming distance and active turns

Charge each parity disagreement until the walk reaches height 2M.
Thereafter a single payment of M² covers the capped Hamming distance.
The convex height test makes the expected payment at most 5M times
the expected terminal height.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

def disagreement (x y : ℕ) : ℕ := if Even x ↔ Even y then 0 else 1

def mismatches : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t+1, x, y => disagreement x y + mismatches t (T x) (T y)

def clipped (M n x y : ℕ) : ℝ := min ((M:ℝ)^2) (mismatches n x y:ℝ)

def tick (s : S) : ℝ := if s.2%2 = 0 then 0 else 1

def chips (M : ℕ) : ℕ → S → ℝ
  | 0, _ => 0
  | n+1, s => if 2*M ≤ s.1 then (M:ℝ)^2 else
      tick s + (chips M n (left s) + chips M n (right s))/2

lemma mismatches_symm (n x y : ℕ) : mismatches n x y = mismatches n y x := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [mismatches,mismatches,ih]
    simp only [disagreement,iff_comm (a:=Even x) (b:=Even y)]

lemma clipped_symm (M n x y : ℕ) : clipped M n x y = clipped M n y x := by
  rw [clipped,clipped,mismatches_symm]

lemma clip_step {s : S} {x y : ℕ} (h : linked s x y) (M n : ℕ) :
    clipped M (n+1) x y ≤ tick s + clipped M n (T x) (T y) := by
  obtain ⟨m,k⟩ := s
  have h1 : (disagreement x y:ℝ) = tick (m,k) := by
    simp only [disagreement,tick,iff_comm (a:=Even x) (b:=Even y),linked_parity h]
    split <;> simp
  rw [clipped,mismatches,Nat.cast_add,h1,clipped]
  have h2 : 0 ≤ tick (m,k) := by unfold tick;split <;> norm_num
  rw [add_min]
  exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_left h2)) (min_le_right _ _)

lemma tick_price {M : ℕ} {s : S} (hs : s.1 < 2*M) :
    tick s + 2*ramp M s ≤ 2*run 1 (ramp M) s := by
  obtain ⟨m,k⟩ := s
  unfold tick
  split
  · linarith [ramp_step M (m,k)]
  next h => linarith [ramp_active (show m < 2*M from hs) (show k%2 ≠ 0 from h)]

lemma chips_bound (M n : ℕ) (s : S) :
    chips M n s + 2*ramp M s ≤ 5*M*run n height s := by
  induction n generalizing s with
  | zero =>
    rw [chips,run_zero]
    linarith [ramp_le M s,mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) (height_nonneg s)]
  | succ n ih =>
    rw [chips]
    split
    next h =>
      have hh : 2*(M:ℝ) ≤ height s := by unfold height;exact_mod_cast h
      have hx := mul_le_mul_of_nonneg_left (height_ge (n+1) s) (Nat.cast_nonneg (α:=ℝ) M)
      have hy := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) M)
      linarith [ramp_le M s,sq_nonneg (M:ℝ)]
    next h =>
      have hx := tick_price (lt_of_not_ge h)
      rw [run_one] at hx
      rw [run_succ]
      linarith [ih (left s),ih (right s)]

end
end CollatzVisits.Twins
