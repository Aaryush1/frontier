import WindowAverage
/-!
# The odd-count marginal at each label

Over a complete dyadic block, the increments of each individual odd
count have the binomial law. No independence between labels is asserted.
-/
open Finset
namespace CollatzVisits.Windows
noncomputable section

def coins : ℕ → (ℕ → ℝ) → ℝ
  | 0, g => g 0
  | n+1, g => coins n g + coins n (fun i => g (i+1))

lemma odds_step (n i b : ℕ) (p : Label) :
    odds (n+1) (value (2*i+b) p) =
      odds n (value i (child b p)) + oddBit (value b p) := by
  have h : value (2*i+b) p = 2*(3^p.1*i) + value b p := by unfold value; ring
  have h1 : T (value (2*i+b) p) = value i (child b p) := by
    rw [h,double_step]
    simp only [value,child,pow_add]
    ring
  rw [odds_succ,h1]
  simp only [h,double_even,oddBit]

lemma coin_sum (n : ℕ) (p : Label) (g : ℕ → ℝ) :
    ∑ i ∈ range (2^n), g (odds n (value i p)) = coins n g := by
  induction n generalizing p g with
  | zero => simp [coins]
  | succ n ih =>
    rw [pow_succ' 2,Twins.pair_split]
    have hs (b : ℕ) : ∑ i ∈ range (2^n), g (odds (n+1) (value (2*i+b) p)) =
        coins n (fun j => g (j+oddBit (value b p))) := by
      simp_rw [odds_step]
      exact ih (child b p) (fun j => g (j+oddBit (value b p)))
    rw [hs,hs,coins]
    have he : Even (value 0 p) ↔ ¬ Even (value 1 p) := by
      have h : Twins.line (fun i => value i p) :=
        ⟨3^p.1,p.2,(show Odd (3:ℕ) by decide).pow,fun _ => rfl⟩
      exact h.split
    by_cases h : Even (value 0 p)
    · simp only [oddBit,h,if_true,he.mp h,if_false,add_zero]
    have h1 : Even (value 1 p) := by by_contra hg;exact h (he.mpr hg)
    simp only [oddBit,h,h1,if_false,if_true,add_zero]
    exact add_comm _ _

@[simp] lemma coin_zero (n : ℕ) : coins n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [coins,ih]

lemma coin_at (n r : ℕ) :
    coins n (fun j => if j = r then 1 else 0) = (n.choose r:ℝ) := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [coins]
    | succ r => simp [coins]
  | succ n ih =>
    cases r with
    | zero => simp [coins,ih]
    | succ r =>
      rw [coins]
      simp only [Nat.succ.injEq,ih,Nat.choose_succ_succ,Nat.cast_add]
      ring

end
end CollatzVisits.Windows
