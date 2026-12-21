import RampBits
import TwinLower
/-!
# Average square height across a gap class

Once the first a fixed bits of the gaps are consumed, each further
step contributes exactly one half to the average second moment.
The fresh gap bits need no independence from the previous step.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

def spread (n R m : ℕ) (f : ℕ → ℤ) :=
  ∑ j ∈ range (2^R), run n sqH (m,f j)

def premise (n : ℕ) := ∀ R m a : ℕ, n ≤ R → ∀ f : ℕ → ℤ, mix a f →
  2^R*((m:ℝ)^2+((n:ℝ)-a)/2) ≤ spread n R m f

lemma spread_next {n R a : ℕ} {f : ℕ → ℤ}
    (ih : premise n) (hn : n ≤ R) (hf : mix (a+1) f) (m : ℕ) :
    2^R*((m:ℝ)^2+((n:ℝ)-a)/2+(if f 0 % 2 = 0 then 0 else 1)) ≤
      spread (n+1) R m f := by
  have h1 := hf.half (show Odd (1:ℤ) by decide) 0
  simp only [one_mul,add_zero] at h1
  have h3 := hf.half (show Odd (3:ℤ) by decide) 1
  rw [spread]
  simp only [run_succ,left,right,hf.const,← sum_div,sum_add_distrib]
  by_cases hk : f 0 % 2 = 0
  · simp only [hk,if_true]
    have hz := hf.half (show Odd (3:ℤ) by decide) (1-3^m)
    simp only [← add_sub_assoc] at hz
    have hx := ih R m a hn _ h1
    have hy := ih R m a hn _ hz
    unfold spread at hx hy
    linarith
  simp only [hk,if_false]
  cases m with
  | zero =>
    simp only [if_true]
    have hz := hf.half (show Odd (-3:ℤ) by decide) 1
    simp only [neg_mul,neg_add_eq_sub] at hz
    have hx := ih R 1 a hn _ h3
    have hy := ih R 1 a hn _ hz
    unfold spread at hx hy
    push_cast at *
    linarith
  | succ m =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    have hz := hf.half (show Odd (1:ℤ) by decide) (-(3^m))
    simp only [one_mul,← sub_eq_add_neg] at hz
    have hx := ih R (m+1+1) a hn _ h3
    have hy := ih R m a hn _ hz
    unfold spread at hx hy
    push_cast at *
    linarith

lemma spread_mean (n : ℕ) : premise n := by
  induction n with
  | zero =>
    intro R m a _ f _
    simp only [spread,run_zero,sqH,height,sum_const,card_range,nsmul_eq_mul,Nat.cast_zero]
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) a]
  | succ n ih =>
    intro R m a hn f hf
    cases a with
    | zero =>
      obtain ⟨R,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show R ≠ 0 by omega)
      have h0 := spread_next ih (show n ≤ R by omega) (hf.skip 0) m
      have h1 := spread_next ih (show n ≤ R by omega) (hf.skip 1) m
      rw [spread,pow_succ' (2:ℕ) R,pair_split,pow_succ (2:ℝ) R]
      unfold spread at h0 h1
      simp only [mul_zero,zero_add] at h0 h1
      push_cast at *
      by_cases h : f 0 % 2 = 0
      · rw [if_pos h] at h0
        rw [if_neg (hf.swap.mp h)] at h1
        linarith
      rw [if_neg h] at h0
      rw [if_pos (by have := hf.swap;omega)] at h1
      linarith
    | succ a =>
      apply le_trans _ (spread_next ih (by omega) hf m)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      push_cast
      split <;> linarith

lemma sq_to_first (n : ℕ) (k : ℤ) :
    run n sqH (0,k) ≤ √(1+3*(n:ℝ)) * run n height (0,k) := by
  have hh := run_nonneg n height_nonneg (0,k)
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) hh)
  rw [mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ 1+3*n)]
  apply (second_sq n (0,k)).trans
  apply (mul_le_mul_of_nonneg_left (cube_height n _) hh).trans
  have he : floorH (0,k) = 1 := by simp [floorH,height]
  rw [he]
  exact le_of_eq (by ring)

end
end CollatzVisits.Twins
