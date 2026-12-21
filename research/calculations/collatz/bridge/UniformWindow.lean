import WindowRate

/-!
# Uniform stability of natural prefix averages

The range of sample sizes may cover an unbounded number of octaves.
Both the starting scale and the threshold may vary with Q.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {M Q R X Y : ℕ} {C ε : ℝ} {f : ℕ → ℝ}

lemma Test.with_grid (hc : 1 ≤ C) (bound : WalkBound C)
    (p : Test M f) (hq : 4 ≤ Q) (hr : R ≤ Q) (hm : M ≤ 2^(Q^4))
    (he : 0 < ε) (he' : ε ≤ 1)
    (hg : ∀ k : ℕ, ∀ x : ℝ, 1 ≤ x → x ≤ 2^k →
      ∃ a b, fit R k a b ∧ ratio a b ≤ x ∧ x < (1+ε) * ratio a b)
    (hy : 2^(8*Q^4) ≤ Y) (hx : Y ≤ X) (hxy : X ≤ 2^(Q^3+1)*Y) :
    |average f 0 X - average f 0 Y| ≤ ε + (9*C+6)/√(Q:ℝ) := by
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have yp : (0:ℝ) < Y := by exact_mod_cast hY
  obtain ⟨a,b,fit',low,high⟩ := hg (Q^3+1) ((X:ℝ)/Y)
    ((one_le_div yp).mpr (by exact_mod_cast hx))
    ((div_le_iff₀ yp).mpr (by exact_mod_cast hxy))
  let L := Y / 3^b
  have ht : 0 < 3^b := by positivity
  have hL : 2^(3*Q^4) ≤ L := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    rw [mul_comm]
    exact (grid_fits fit' hq hr).trans hy
  have hLp : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hs : 3^b * L ≤ Y := Nat.mul_div_le Y _
  have hl' : Y ≤ 3^b * (L+1) := (Nat.lt_mul_div_succ Y ht).le
  apply (Test.grid_bound hc bound p (Q^4) hLp (hY.trans_le hx) hY he he' hs hl' low high).trans
  rw [add_div (9*C) 6,←add_assoc]
  exact add_le_add (add_le_add_right (rate_clock hc fit' hq hr) _) (rate_round hm hq hL)

theorem uniform_stability (ε : ℝ) (he : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ M : ℕ, M ≤ 2^(Q^4) →
    ∀ f : ℕ → ℝ, Test M f → ∀ X Y : ℕ, 2^(8*Q^4) ≤ Y → Y ≤ X → X ≤ 2^(Q^3+1)*Y →
    |average f 0 X - average f 0 Y| ≤ ε := by
  obtain ⟨C,hC,bound⟩ := walk_upper
  let δ := min (ε/2) 1
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨R,hg⟩ := grid δ hd
  obtain ⟨L,hL⟩ := exists_nat_gt (((9*C+6) / δ)^2)
  refine ⟨max 4 (max R L),fun Q hq M hm f p X Y hy hx hxy ↦ ?_⟩
  obtain ⟨h4,hR,hLQ⟩ := (show 4 ≤ Q ∧ R ≤ Q ∧ L ≤ Q by simpa using hq)
  apply (Test.with_grid hC bound p h4 hR hm hd (min_le_right _ _) hg hy hx hxy).trans
  have qp : 0 < Q := by omega
  have hq' : ((9*C+6)/δ)^2 ≤ Q := hL.le.trans (by exact_mod_cast hLQ)
  have hh : (9*C+6)/√(Q:ℝ) ≤ δ := by
    rw [div_le_iff₀ (by positivity),mul_comm δ]
    exact (div_le_iff₀ hd).mp (le_sqrt_of_sq_le hq')
  linarith [show δ ≤ ε/2 from min_le_left _ _]

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.uniform_stability
