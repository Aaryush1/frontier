import TwinMove
/-!
# Exact finite averages on odd arithmetic progressions

The affine walk describes all the dyadic lifts of a pair of starts.
Sampling either parity of the index and taking one shortcut step again
gives two arithmetic progressions of odd step size.
-/
open Finset
namespace CollatzVisits.Twins
noncomputable section

def line (u : ℕ → ℕ) : Prop := ∃ a b : ℕ, Odd a ∧ ∀ i, u i = a*i+b

def sample (u : ℕ → ℕ) (r i : ℕ) := u (2*i+r)

lemma line.parity {u : ℕ → ℕ} (hu : line u) (r i : ℕ) :
    Even (sample u r i) ↔ Even (u r) := by
  obtain ⟨a,b,_,h⟩ := hu
  unfold sample
  rw [h,h r,Nat.mul_add a,Nat.mul_left_comm a 2,Nat.even_iff,Nat.even_iff]
  omega

lemma line.split {u : ℕ → ℕ} (hu : line u) : Even (u 0) ↔ ¬ Even (u 1) := by
  obtain ⟨a,b,ha,h⟩ := hu
  rw [h,h,Nat.even_iff,Nat.even_iff,mul_zero,mul_one]
  rw [Nat.odd_iff] at ha
  omega

lemma line.step {u : ℕ → ℕ} (hu : line u) (r : ℕ) :
    line (fun i => T (sample u r i)) := by
  have hp := hu.parity r
  obtain ⟨a,b,ha,h⟩ := hu
  have hz (i : ℕ) : sample u r i = 2*(a*i) + u r := by
    rw [sample,h,h r]; ring
  by_cases hr : Even (u r)
  · refine ⟨a,T (u r),ha,fun i => ?_⟩
    have he := peel_even ((hp i).mpr hr)
    have := peel_even hr
    have := hz i
    dsimp only
    omega
  refine ⟨3*a,T (u r),Odd.mul (by decide) ha,fun i => ?_⟩
  have he := peel_odd (mt (hp i).mp hr)
  have := peel_odd hr
  have := hz i
  dsimp only
  rw [mul_assoc]
  omega

lemma pair_split (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range (2*N), f i =
      (∑ i ∈ range N, f (2*i+0)) + (∑ i ∈ range N, f (2*i+1)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, show 2*n+2=2*n+1+1 by omega, sum_range_succ, sum_range_succ _ (2*n),
      ih, sum_range_succ _ n, sum_range_succ _ n]
    simp only [Nat.add_zero]
    ring

def census (n : ℕ) (s : S) (u v : ℕ → ℕ) : ℝ :=
  ∑ i ∈ range (2^n), miss s.1 n (u i) (v i)

lemma exact_walk (n : ℕ) (s : S) (u v : ℕ → ℕ)
    (hu : line u) (hv : line v) (hs : ∀ i, linked s (u i) (v i)) :
    census n s u v = 2^n * run n live s := by
  induction n generalizing s u v with
  | zero => simp [census,start_miss (hs 0)]
  | succ n ih =>
    let bill (r : ℕ) := ∑ i ∈ range (2^n),
      miss s.1 (n+1) (sample u r i) (sample v r i)
    have even (r : ℕ) (hr : Even (u r)) : bill r = 2^n * run n live (left s) := by
      have step (i : ℕ) := move_left (hs (2*i+r)) ((hu.parity r i).mpr hr) n
      rw [← ih (left s) _ _ (hu.step r) (hv.step r) (fun i => (step i).1)]
      exact sum_congr rfl (fun i _ => (step i).2)
    have odd (r : ℕ) (hr : ¬ Even (u r)) : bill r = 2^n * run n live (right s) := by
      by_cases hf : flip s
      · have step (i : ℕ) :=
          move_right_flip (hs (2*i+r)) (mt (hu.parity r i).mp hr) hf n
        rw [← ih (right s) _ _ (hv.step r) (hu.step r) (fun i => (step i).1)]
        exact sum_congr rfl (fun i _ => (step i).2)
      have step (i : ℕ) := move_right (hs (2*i+r)) (mt (hu.parity r i).mp hr) hf n
      rw [← ih (right s) _ _ (hu.step r) (hv.step r) (fun i => (step i).1)]
      exact sum_congr rfl (fun i _ => (step i).2)
    have split : census (n+1) s u v = bill 0 + bill 1 := by
      rw [census,pow_succ',pair_split]
      rfl
    rw [split,pow_succ,run_succ]
    by_cases h : Even (u 0)
    · rw [even 0 h,odd 1 (hu.split.mp h)]
      ring
    rw [odd 0 h,even 1 (by by_contra a;exact h (hu.split.mpr a))]
    ring

end
end CollatzVisits.Twins
