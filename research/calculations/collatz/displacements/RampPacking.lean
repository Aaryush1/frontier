import RampCompare
/-!
# A packing bound for displacements with small mean height

For each starting value the parity words of an odd progression are
uniform. Weight a word by p to the power of its Hamming distance
from the reference word. The total weight has a simple binomial form.
-/
open Finset Real
namespace CollatzVisits.Twins
noncomputable section

lemma parity_partition (p : ℝ) (n x : ℕ) (u : ℕ → ℕ) (hu : line u) :
    ∑ j ∈ range (2^n), p^(mismatches n x (u j)) = (1+p)^n := by
  induction n generalizing x u with
  | zero => simp [mismatches]
  | succ n ih =>
    have step (r : ℕ) :
        ∑ j ∈ range (2^n), p^(mismatches (n+1) x (u (2*j+r))) =
          p^(disagreement x (u r)) * (1+p)^n := by
      have he (j : ℕ) : disagreement x (u (2*j+r)) = disagreement x (u r) := by
        change disagreement x (sample u r j) = _
        simp only [disagreement,hu.parity r j]
      rw [← ih (T x) _ (hu.step r),mul_sum]
      apply sum_congr rfl
      intro j _
      rw [mismatches,he,pow_add]
      rfl
    rw [pow_succ' (2:ℕ),pair_split,step,step,← add_mul,pow_succ']
    congr 1
    have h := hu.split
    unfold disagreement
    split_ifs <;> simp only [pow_zero,pow_one] <;> first | exact add_comm _ _ | grind

lemma clip_power {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (M n x y : ℕ) :
    (M:ℝ)^2 * p^(M^2) ≤ p^(M^2) * clipped M n x y + (M:ℝ)^2 * p^(mismatches n x y) := by
  by_cases h : M^2 ≤ mismatches n x y
  · have hh : (M:ℝ)^2 ≤ mismatches n x y := by exact_mod_cast h
    rw [clipped,min_eq_left hh,mul_comm _ ((M:ℝ)^2)]
    exact le_add_of_nonneg_right (by positivity)
  have hu := pow_le_pow_of_le_one hp hp' (le_of_not_ge h)
  apply (mul_le_mul_of_nonneg_left hu (sq_nonneg (M:ℝ))).trans
  apply le_add_of_nonneg_left
  unfold clipped
  positivity

lemma large_overlap {p : ℝ} {M n h : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 0 < M)
    (hs : 10*run n height (0,h) ≤ M) :
    2^n * p^(M^2) ≤ 2 * ∑ i ∈ range (2^n), p^(mismatches n i (i+h)) := by
  have he := sum_le_sum (s:=range (2^n)) (fun i _ => clip_power hp hp' M n i (i+h))
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_const,card_range,nsmul_eq_mul] at he
  push_cast at he
  have h1 := mul_le_mul_of_nonneg_left (capped_average M n h)
    (by positivity : 0 ≤ p^(M^2))
  have h2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℝ)^n * p^(M^2) * M)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (M:ℝ)^2)
  linarith

theorem packing {p : ℝ} {M : ℕ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hm : 0 < M)
    (n : ℕ) (u : ℕ → ℕ) (hu : line u) (A : Finset ℕ) (ha : A ⊆ range (2^n))
    (hs : ∀ j ∈ A, 10*run n height (0,u j) ≤ M) :
    (A.card:ℝ)*p^(M^2) ≤ 2*(1+p)^n := by
  have h := sum_le_sum (s:=A) (fun j hj => large_overlap hp hp' hm (hs j hj))
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at h
  have hh (i : ℕ) : ∑ j ∈ A, p^(mismatches n i (i+u j)) ≤ (1+p)^n := by
    have hv : line (fun j => i+u j) := by
      obtain ⟨b,c,hb,he⟩ := hu
      exact ⟨b,i+c,hb,fun j => by dsimp only;rw [he];ring⟩
    rw [← parity_partition p n i _ hv]
    exact sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity)
  have he := sum_le_sum (s:=range (2^n)) (fun i _ => hh i)
  rw [sum_const,nsmul_eq_mul,card_range] at he
  push_cast at he
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<2^n)
  linarith

end
end CollatzVisits.Twins
