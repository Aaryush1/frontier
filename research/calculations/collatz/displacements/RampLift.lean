import TwinLower
/-!
# A convex height test for counting active steps

The test is quadratic at small heights and linear thereafter.
Its expected value cannot decrease. Every active turn from a height
less than 2M contributes at least one half in expectation.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

def corner (j : ℕ) (s : S) := max 0 (height s-j)

def ramp (M : ℕ) (s : S) := ∑ j ∈ range (2*M), corner j s

lemma corner_nonneg (j : ℕ) (s : S) : 0 ≤ corner j s := le_max_left _ _

lemma corner_le (j : ℕ) (s : S) : corner j s ≤ height s :=
  max_le (height_nonneg _) (sub_le_self _ (by positivity))

lemma ramp_nonneg (M : ℕ) (s : S) : 0 ≤ ramp M s :=
  sum_nonneg (fun j _ => corner_nonneg j s)

lemma ramp_le (M : ℕ) (s : S) : ramp M s ≤ 2*M*height s := by
  have h := sum_le_sum (s := range (2*M)) (fun j _ => corner_le j s)
  rw [sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h
  exact h

lemma corner_step (j : ℕ) (s : S) : corner j s ≤ run 1 (corner j) s := by
  apply max_le (run_nonneg 1 (corner_nonneg j) _)
  have h := (height_step s).1
  rw [run_one] at h ⊢
  have hl : height (left s)-j ≤ corner j (left s) := le_max_right _ _
  have hr : height (right s)-j ≤ corner j (right s) := le_max_right _ _
  linarith

lemma ramp_diff (M : ℕ) (s : S) :
    ∑ j ∈ range (2*M), (run 1 (corner j) s - corner j s) =
      run 1 (ramp M) s - ramp M s := by
  simp only [run_one,ramp,sum_sub_distrib,← sum_div,sum_add_distrib]

lemma ramp_step (M : ℕ) (s : S) : ramp M s ≤ run 1 (ramp M) s := by
  apply sub_nonneg.mp
  rw [← ramp_diff]
  exact sum_nonneg (fun j _ => sub_nonneg.mpr (corner_step _ _))

lemma ramp_mono {t n : ℕ} (ht : t ≤ n) (M : ℕ) (s : S) :
    run t (ramp M) s ≤ run n (ramp M) s := by
  induction n,ht using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [run_add_time]
    exact ih.trans (run_mono n (ramp_step M) s)

lemma ramp_ge (M n : ℕ) (s : S) : ramp M s ≤ run n (ramp M) s :=
  ramp_mono (Nat.zero_le _) _ _

lemma ramp_active {m M : ℕ} {k : ℤ} (hm : m < 2*M) (hk : k%2 ≠ 0) :
    1/2 ≤ run 1 (ramp M) (m,k) - ramp M (m,k) := by
  rw [← ramp_diff]
  apply le_trans _ (single_le_sum
    (fun j _ => sub_nonneg.mpr (corner_step j (m,k))) (mem_range.mpr hm))
  rw [run_one]
  have hl : corner m (left (m,k)) = 1 := by simp [corner,height,left,hk]
  have h0 : corner m (m,k) = 0 := by simp [corner,height]
  rw [hl,h0]
  linarith [corner_nonneg m (right (m,k))]

end
end CollatzVisits.Twins
