import RampUniform
import TwinIntervals
/-!
# All deadlines and both physical clocks

The coefficient in the tail estimate tends to infinity with the gap,
uniformly over the sample location, the odd step, and both clocks.
A cap at the square root of the deadline covers very early times.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Twins
noncomputable section

variable {M J n a d h L : ℕ} {f : ℕ → ℕ}

lemma survive_early (ht : 2*n ≤ J) (h1 : 2^J ≤ h) (h2 : h ≤ 2^(J+1)) :
    chance n h = 1 := by
  apply le_antisymm ((alive _ _).trans (live_le_one _))
  rw [← run_const n 1 (0,h)]
  apply early_test ht h1 h2
  intro z hz
  have hne : z ≠ (0,0) := by
    rintro rfl
    simpa [extent] using hz.1
  exact (live_of_ne hne).ge

lemma chance_grows (hm : 0 < M) (hj : 2^(1100*M^2) ≤ J)
    (h1 : 2^J ≤ h) (h2 : h ≤ 2^(J+1)) (n : ℕ) :
    min (M:ℝ) √((n:ℝ)+1) ≤ 5*√((n:ℝ)+1)*chance (n+1) h := by
  by_cases ht : 2*(n+1) ≤ J
  · rw [survive_early ht h1 h2]
    exact (min_le_right _ _).trans (by linarith [sqrt_nonneg ((n:ℝ)+1)])
  let N := max (n+1) (4*(J+1))
  have hn : n+1 ≤ N := le_max_left _ _
  have hs : 4*(J+1) ≤ N := le_max_right _ _
  have hu : N ≤ 8*(n+1) := by unfold N; omega
  have hb : √(1+3*(N:ℝ)) ≤ 5*√((n:ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ n+1)]
    refine ⟨by positivity,?_⟩
    exact_mod_cast (show 1+3*N ≤ 5^2*(n+1) by omega)
  apply (min_le_left _ _).trans
  apply (tail_uniform hm hj h1 h2 hs).trans
  rw [mul_comm (run N _ _)]
  exact mul_le_mul hb (alive_anti hn _) (run_nonneg _ live_nonneg _) (by positivity)

lemma lower_from_chance (hf : f = T ∨ f = collatzStep) (hd : Odd d)
    (hL : 2 * (h + 2^(n+1)) ≤ L) :
    (L:ℝ) * chance (n+1) h ≤ 4 * failures f n a d h L := by
  let B := h + 2^(n+1)
  let R := L - B
  let r := Nat.log 2 R
  have hB : 2*B ≤ L := hL
  have hp : 2^(n+1) ≤ R := by unfold R B;omega
  have hr : n+1 ≤ r := Nat.le_log_of_pow_le (by decide) hp
  have hs : 2^r ≤ R := Nat.pow_log_le_self 2 (by have := lt_of_lt_of_le (by positivity) hp;omega)
  have hg : R < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) R
  rw [pow_succ] at hg
  have hl : (L:ℝ) ≤ 4*(2:ℝ)^r := by
    have hb : L ≤ 2*R := by unfold R;omega
    exact_mod_cast (show L ≤ 4*2^r by omega)
  have hm : 1 ≤ d := by obtain ⟨j,hj⟩ := hd;omega
  have hshift : h+2^(n+1) ≤ a + d*B :=
    (le_mul_of_one_le_left (Nat.zero_le B) hm).trans (Nat.le_add_left _ _)
  have hi : (apart (n+1) (a+d*B) d h (2^r):ℝ) ≤ failures f n a d h L := by
    exact Nat.cast_le.mpr ((bound_below hf hshift).trans
      (failures_shift (by unfold R at hs;omega)))
  rw [apart_blocks hd hr] at hi
  linarith [mul_le_mul_of_nonneg_right hl (chance_nonneg (n+1) h)]

theorem gap_grows (hf : f = T ∨ f = collatzStep) (hd : Odd d) (hm : 0 < M)
    (hj : 2^(1100*M^2) ≤ J) (h1 : 2^J ≤ h) (h2 : h ≤ 2^(J+1))
    (hL : 2 * (h + 2^(n+1)) ≤ L) :
    min (M:ℝ) √((n:ℝ)+1) * L ≤ 20 * √((n:ℝ)+1) * failures f n a d h L := by
  have ha := mul_le_mul_of_nonneg_right (chance_grows hm hj h1 h2 n)
    (Nat.cast_nonneg (α:=ℝ) L)
  have hb := mul_le_mul_of_nonneg_left (lower_from_chance (a:=a) hf hd hL)
    (sqrt_nonneg ((n:ℝ)+1))
  linarith

end
end CollatzVisits.Twins
