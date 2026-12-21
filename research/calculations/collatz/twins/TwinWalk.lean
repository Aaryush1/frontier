import Sparse
/-!
# A finite walk for synchronizing Collatz trajectories

The pair (m,k) stands for two current states u,v satisfying v = 3^m u + k.
Exchange the order whenever the lower odd-step count changes sides. The two
branches refer to the parity of u. The joint meeting state is (0,0).
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

abbrev S := ℕ × ℤ

def left (s : S) : S :=
  if s.2 % 2 = 0 then (s.1, s.2 / 2)
  else (s.1 + 1, (3 * s.2 + 1) / 2)

def right (s : S) : S :=
  if s.2 % 2 = 0 then (s.1, (3 * s.2 + 1 - 3 ^ s.1) / 2)
  else if s.1 = 0 then (1, (1 - 3 * s.2) / 2)
  else (s.1 - 1, (s.2 - 3 ^ (s.1 - 1)) / 2)

def live (s : S) : ℝ := if s = (0, 0) then 0 else 1

def height (s : S) : ℝ := s.1

/-- Average over the complete binary tree, with no probability library needed. -/
def run : ℕ → (S → ℝ) → S → ℝ
  | 0, f, s => f s
  | n+1, f, s => (run n f (left s) + run n f (right s)) / 2

variable {n t : ℕ} {s : S} {f g : S → ℝ}

@[simp] lemma left_zero : left (0, 0) = (0, 0) := by decide

@[simp] lemma right_zero : right (0, 0) = (0, 0) := by decide

@[simp] lemma live_zero : live (0, 0) = 0 := by simp [live]

lemma live_of_ne (hs : s ≠ (0, 0)) : live s = 1 := if_neg hs

lemma live_nonneg (s : S) : 0 ≤ live s := by
  unfold live
  split <;> norm_num

lemma height_nonneg (s : S) : 0 ≤ height s := by unfold height; positivity

@[simp] lemma run_zero (f : S → ℝ) (s : S) : run 0 f s = f s := rfl

lemma run_succ (n : ℕ) (f : S → ℝ) (s : S) :
    run (n+1) f s = (run n f (left s) + run n f (right s)) / 2 := by rw [run]

lemma run_one (f : S → ℝ) (s : S) : run 1 f s = (f (left s) + f (right s)) / 2 := rfl

@[simp] lemma run_absorbed (n : ℕ) (f : S → ℝ) : run n f (0, 0) = f (0, 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run_succ,left_zero,right_zero,ih]; ring

lemma run_add_time (n t : ℕ) (f : S → ℝ) (s : S) :
    run (n+t) f s = run n (run t f) s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,run_succ,ih,ih,run_succ]

lemma run_mono (n : ℕ) (h : ∀ s, f s ≤ g s) (s : S) : run n f s ≤ run n g s := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih => rw [run_succ,run_succ]; linarith [ih (left s), ih (right s)]

@[simp] lemma run_const (n : ℕ) (c : ℝ) (s : S) : run n (fun _ => c) s = c := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run_succ,ih,ih]; ring

lemma run_nonneg (n : ℕ) (h : ∀ s, 0 ≤ f s) (s : S) : 0 ≤ run n f s := by
  simpa only [run_const] using run_mono (f := fun _ => 0) n h s

lemma run_add (n : ℕ) (f g : S → ℝ) (s : S) :
    run n (fun z => f z + g z) s = run n f s + run n g s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run_succ,ih,ih,run_succ,run_succ]; ring

lemma run_scale (n : ℕ) (f : S → ℝ) (c : ℝ) (s : S) :
    run n (fun z => c * f z) s = c * run n f s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [run_succ,ih,ih,run_succ]; ring

lemma run_le_const (n : ℕ) {c : ℝ} (h : ∀ s, f s ≤ c) (s : S) : run n f s ≤ c := by
  simpa only [run_const] using run_mono (g := fun _ => c) n h s

lemma run_square (n : ℕ) (f : S → ℝ) (s : S) :
    (run n f s)^2 ≤ run n (fun z => (f z)^2) s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run_succ,run_succ]
    nlinarith [ih (left s), ih (right s), sq_nonneg (run n f (left s) - run n f (right s))]

lemma live_le_one (s : S) : live s ≤ 1 := by
  unfold live
  split <;> norm_num

lemma alive (n : ℕ) (s : S) : run n live s ≤ live s := by
  by_cases hs : s = (0, 0)
  · rw [hs,run_absorbed]
  rw [live_of_ne hs]
  exact run_le_const n live_le_one s

lemma alive_anti (h : t ≤ n) (s : S) : run n live s ≤ run t live s := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [run_add_time]
  exact run_mono _ (alive d) _

end
end CollatzVisits.Twins
