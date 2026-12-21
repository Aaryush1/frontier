import TwinBlocks
/-!
# The height observable on genuine pairs

The average final height of the pair walk equals the mean absolute
difference of odd counts, including any initial count difference.
This identity also holds for signed gaps on pairs of odd-slope lines.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

def delta (m n x y : ℕ) := |(odds n x:ℝ)-m-odds n y|

variable {s : S} {x y : ℕ}

lemma delta_left (h : linked s x y) (hx : Even x) (n : ℕ) :
    delta s.1 (n+1) x y = delta (left s).1 n (T x) (T y) := by
  obtain ⟨m,k⟩ := s
  have hp := linked_parity h
  by_cases hk : k%2 = 0
  · have hy := (hp.mpr hk).mpr hx
    simp [delta,odds_succ,hx,hy,left,hk]
  have hy : ¬ Even y := fun hy => hk (hp.mp (iff_of_true hy hx))
  simp only [delta,odds_succ,hx,hy,if_true,if_false,left,hk]
  push_cast
  congr 1
  ring

lemma delta_right_flip (h : linked s x y) (hx : ¬ Even x) (hf : flip s) (n : ℕ) :
    delta s.1 (n+1) x y = delta (right s).1 n (T y) (T x) := by
  obtain ⟨m,k⟩ := s
  obtain ⟨hm,hk⟩ : m = 0 ∧ k%2 ≠ 0 := hf
  subst m
  have hy : Even y := by
    by_contra b
    exact hk ((linked_parity h).mp (iff_of_false b hx))
  simp only [delta,odds_succ,hx,hy,if_true,if_false,right,hk]
  push_cast
  rw [← abs_neg]
  congr 1
  ring

lemma delta_right (h : linked s x y) (hx : ¬ Even x) (hf : ¬ flip s) (n : ℕ) :
    delta s.1 (n+1) x y = delta (right s).1 n (T x) (T y) := by
  obtain ⟨m,k⟩ := s
  have hp := linked_parity h
  by_cases hk : k%2 = 0
  · have hy : ¬ Even y := mt (hp.mpr hk).mp hx
    simp only [delta,odds_succ,hx,hy,if_false,if_true,right,hk]
    push_cast
    congr 1
    ring
  have hy : Even y := by
    by_contra b
    exact hk (hp.mp (iff_of_false b hx))
  cases m with
  | zero => exact False.elim (hf ⟨rfl,hk⟩)
  | succ m =>
    simp only [delta,odds_succ,hx,hy,if_false,if_true,right,hk,Nat.succ_ne_zero,
      Nat.succ_sub_one]
    push_cast
    congr 1
    ring

def heightSum (n : ℕ) (s : S) (u v : ℕ → ℕ) :=
  ∑ i ∈ range (2^n), delta s.1 n (u i) (v i)

lemma exact_height (n : ℕ) (s : S) (u v : ℕ → ℕ)
    (hu : line u) (hv : line v) (hs : ∀ i, linked s (u i) (v i)) :
    heightSum n s u v = 2^n * run n height s := by
  induction n generalizing s u v with
  | zero => simp [heightSum,delta,height]
  | succ n ih =>
    let bill (r : ℕ) := ∑ i ∈ range (2^n),
      delta s.1 (n+1) (sample u r i) (sample v r i)
    have even (r : ℕ) (hr : Even (u r)) : bill r = 2^n * run n height (left s) := by
      have he (i : ℕ) := (hu.parity r i).mpr hr
      rw [← ih _ _ _ (hu.step r) (hv.step r)
        (fun i => (move_left (hs (2*i+r)) (he i) n).1)]
      exact sum_congr rfl (fun i _ => delta_left (hs _) (he i) _)
    have odd (r : ℕ) (hr : ¬ Even (u r)) : bill r = 2^n * run n height (right s) := by
      have ho (i : ℕ) := mt (hu.parity r i).mp hr
      by_cases hf : flip s
      · rw [← ih _ _ _ (hv.step r) (hu.step r)
          (fun i => (move_right_flip (hs (2*i+r)) (ho i) hf n).1)]
        exact sum_congr rfl (fun i _ => delta_right_flip (hs _) (ho i) hf _)
      rw [← ih _ _ _ (hu.step r) (hv.step r)
        (fun i => (move_right (hs (2*i+r)) (ho i) hf n).1)]
      exact sum_congr rfl (fun i _ => delta_right (hs _) (ho i) hf _)
    have split : heightSum (n+1) s u v = bill 0 + bill 1 := by
      rw [heightSum,pow_succ',pair_split]
      rfl
    rw [split,pow_succ,run_succ]
    by_cases h : Even (u 0)
    · rw [even 0 h,odd 1 (hu.split.mp h)]
      ring
    rw [odd 0 h,even 1 (by by_contra a;exact h (hu.split.mpr a))]
    ring

end
end CollatzVisits.Twins
