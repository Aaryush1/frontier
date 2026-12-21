import RampHamming
/-!
# Capped Hamming cost on an odd arithmetic progression

One compares the genuine trajectories to the two branches of
the pair walk. Exchanging the labels leaves the cost unchanged.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

def clipSum (M n : ℕ) (u v : ℕ → ℕ) :=
  ∑ i ∈ range (2^n), clipped M n (u i) (v i)

lemma clipSum_le (M n : ℕ) (u v : ℕ → ℕ) :
    clipSum M n u v ≤ 2^n*(M:ℝ)^2 := by
  have h := sum_le_sum (s:=range (2^n))
    (fun i _ => show clipped M n (u i) (v i) ≤ (M:ℝ)^2 from min_le_left _ _)
  rw [sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h
  exact h

lemma clipSum_step (M n : ℕ) {s : S} {u v : ℕ → ℕ}
    (hs : ∀ i, linked s (u i) (v i)) (r : ℕ) :
    ∑ i ∈ range (2^n), clipped M (n+1) (sample u r i) (sample v r i) ≤
      2^n*tick s + clipSum M n (fun i => T (sample u r i)) (fun i => T (sample v r i)) := by
  have h := sum_le_sum (s:=range (2^n)) (fun i _ => clip_step (hs (2*i+r)) M n)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  push_cast at h
  exact h

lemma clipSum_symm (M n : ℕ) (u v : ℕ → ℕ) : clipSum M n u v = clipSum M n v u :=
  sum_congr rfl (fun _ _ => clipped_symm _ _ _ _)

lemma clipSum_bound (M n : ℕ) (s : S) (u v : ℕ → ℕ)
    (hu : line u) (hv : line v) (hs : ∀ i, linked s (u i) (v i)) :
    clipSum M n u v ≤ 2^n * chips M n s := by
  induction n generalizing s u v with
  | zero => simp [clipSum,clipped,mismatches,chips]
  | succ n ih =>
    rw [chips]
    split
    · exact clipSum_le _ _ _ _
    let bill (r : ℕ) := ∑ i ∈ range (2^n),
      clipped M (n+1) (sample u r i) (sample v r i)
    have even (r : ℕ) (hr : Even (u r)) :
        bill r ≤ 2^n*tick s + 2^n * chips M n (left s) := by
      apply (clipSum_step M n hs r).trans
      apply add_le_add le_rfl
      exact ih _ _ _ (hu.step r) (hv.step r)
        (fun i => (move_left (hs (2*i+r)) ((hu.parity r i).mpr hr) n).1)
    have odd (r : ℕ) (hr : ¬ Even (u r)) :
        bill r ≤ 2^n*tick s + 2^n * chips M n (right s) := by
      apply (clipSum_step M n hs r).trans
      apply add_le_add le_rfl
      have ho (i : ℕ) := mt (hu.parity r i).mp hr
      by_cases hf : flip s
      · rw [clipSum_symm]
        exact ih _ _ _ (hv.step r) (hu.step r)
          (fun i => (move_right_flip (hs (2*i+r)) (ho i) hf n).1)
      exact ih _ _ _ (hu.step r) (hv.step r)
        (fun i => (move_right (hs (2*i+r)) (ho i) hf n).1)
    have split : clipSum M (n+1) u v = bill 0 + bill 1 := by
      rw [clipSum,pow_succ',pair_split]
      rfl
    rw [split,pow_succ]
    by_cases h : Even (u 0)
    · linarith [even 0 h,odd 1 (hu.split.mp h)]
    linarith [odd 0 h,even 1 (by by_contra a;exact h (hu.split.mpr a))]

lemma capped_average (M n h : ℕ) :
    ∑ i ∈ range (2^n), clipped M n i (i+h) ≤ 2^n*(5*M*run n height (0,h)) := by
  have hu : line (fun i => i) := ⟨1,0,by decide,fun _ => by simp⟩
  have hv : line (fun i => i+h) := ⟨1,h,by decide,fun _ => by simp⟩
  apply (clipSum_bound M n (0,h) _ _ hu hv (fun i => by simp [linked])).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [chips_bound M n (0,h),ramp_nonneg M (0,h)]

end
end CollatzVisits.Twins
