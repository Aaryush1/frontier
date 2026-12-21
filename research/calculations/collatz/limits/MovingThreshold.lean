import PrefixLimit

/-!
# Changing the sample size with only a relative gap above the threshold

Here B is an arbitrary extra exponent. All estimates are uniform in B.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {B M Q R X Y : ℕ} {C ε : ℝ} {f : ℕ → ℝ}

lemma grid_base_fits {a b : ℕ} (B : ℕ) (h : fit R (Q^3+1) a b) (hq : 4 ≤ Q)
    (hr : R ≤ Q) : 3^b * 2^(B+3*Q^4) ≤ 2^(B+8*Q^4) := by
  rw [pow_add,pow_add,mul_left_comm]
  exact Nat.mul_le_mul_left _ (grid_fits h hq hr)

lemma round_base {L : ℕ} (hm : M ≤ 2^(B+Q^4)) (hq : 4 ≤ Q)
    (hl : 2^(B+3*Q^4) ≤ L) :
    ((2:ℝ)^(Q^4)*(M+2:ℝ)+3)/L ≤ 6/√(Q:ℝ) := by
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hl
  let N := 2^(Q^4)
  let S := 2^(3*Q^4)
  have e := rate_round (le_refl N) hq (le_refl S)
  have ho : (1:ℝ) ≤ 2^B := one_le_pow₀ (by norm_num)
  have hm' : (M:ℝ) ≤ 2^B*N := by rw [pow_add] at hm;exact_mod_cast hm
  have hl' : (2:ℝ)^B*S ≤ L := by rw [pow_add] at hl;exact_mod_cast hl
  have hs : 0 < S := by unfold S;positivity
  apply le_trans _ e
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hk : (2:ℝ)^(Q^4)*(M+2:ℝ)+3 ≤ (2^(Q^4)*((N:ℝ)+2)+3)*2^B := by
    linarith [mul_le_mul_of_nonneg_left hm' (by positivity : (0:ℝ) ≤ 2^(Q^4)),
      mul_le_mul_of_nonneg_left ho (by positivity : (0:ℝ) ≤ 2^(Q^4))]
  apply (mul_le_mul_of_nonneg_right hk (by positivity)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl' (by positivity)

lemma Test.grid_base (hc : 1 ≤ C) (bound : WalkBound C)
    (p : Test M f) (hq : 4 ≤ Q) (hr : R ≤ Q) (hm : M ≤ 2^(B+Q^4))
    (he : 0 < ε) (he' : ε ≤ 1)
    (hg : ∀ k : ℕ, ∀ x : ℝ, 1 ≤ x → x ≤ 2^k →
      ∃ a b, fit R k a b ∧ ratio a b ≤ x ∧ x < (1+ε) * ratio a b)
    (hy : 2^(B+8*Q^4) ≤ Y) (hx : Y ≤ X) (hxy : X ≤ 2^(Q^3+1)*Y) :
    |average f 0 X - average f 0 Y| ≤ ε + (9*C+6)/√(Q:ℝ) := by
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hy
  have yp : (0:ℝ) < Y := by exact_mod_cast hY
  obtain ⟨a,b,fit',low,high⟩ := hg (Q^3+1) ((X:ℝ)/Y)
    ((one_le_div yp).mpr (by exact_mod_cast hx))
    ((div_le_iff₀ yp).mpr (by exact_mod_cast hxy))
  let L := Y / 3^b
  have ht : 0 < 3^b := by positivity
  have hL : 2^(B+3*Q^4) ≤ L := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    rw [mul_comm]
    exact (grid_base_fits B fit' hq hr).trans hy
  have hLp : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hs : 3^b * L ≤ Y := Nat.mul_div_le Y _
  have hl' : Y ≤ 3^b * (L+1) := (Nat.lt_mul_div_succ Y ht).le
  apply (Test.grid_bound hc bound p (Q^4) hLp (hY.trans_le hx) hY he he' hs hl' low high).trans
  rw [add_div (9*C) 6,←add_assoc]
  exact add_le_add (add_le_add_right (rate_clock hc fit' hq hr) _) (round_base hm hq hL)

theorem relative_stability (ε : ℝ) (he : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ B M : ℕ, M ≤ 2^(B+Q^4) →
    ∀ f : ℕ → ℝ, Test M f → ∀ X Y : ℕ, 2^(B+8*Q^4) ≤ Y → Y ≤ X → X ≤ 2^(Q^3+1)*Y →
    |average f 0 X - average f 0 Y| ≤ ε := by
  obtain ⟨C,hC,bound⟩ := walk_upper
  let δ := min (ε/2) 1
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  obtain ⟨R,hg⟩ := grid δ hd
  obtain ⟨L,hL⟩ := exists_nat_gt (((9*C+6) / δ)^2)
  refine ⟨max 4 (max R L),fun Q hq B M hm f p X Y hy hx hxy ↦ ?_⟩
  obtain ⟨h4,hR,hLQ⟩ := (show 4 ≤ Q ∧ R ≤ Q ∧ L ≤ Q by simpa using hq)
  apply (Test.grid_base hC bound p h4 hR hm hd (min_le_right _ _) hg hy hx hxy).trans
  have qp : 0 < Q := by omega
  have hq' : ((9*C+6)/δ)^2 ≤ Q := hL.le.trans (by exact_mod_cast hLQ)
  have hh : (9*C+6)/√(Q:ℝ) ≤ δ := by
    rw [div_le_iff₀ (by positivity),mul_comm δ]
    exact (div_le_iff₀ hd).mp (le_sqrt_of_sq_le hq')
  linarith [show δ ≤ ε/2 from min_le_left _ _]

lemma average_base (ε : ℝ) (he : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ B M : ℕ, M ≤ 2^(B+Q^4) →
    ∀ f, Test M f → ∀ m X : ℕ, B+8*Q^4 ≤ m → 2^m ≤ X → X ≤ 2^(m+1) →
    |hmean f m (Q^3) - average f 0 X| ≤ 5*ε := by
  obtain ⟨q,hq⟩ := relative_stability ε he
  refine ⟨q+1,fun Q hQ B M hM f p m X hm hx hx' ↦ ?_⟩
  have qp : 0 < Q := by omega
  have h1 : 2^(B+8*Q^4) ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
  have hp : 0 < Q^3 := by positivity
  have h2 : X ≤ 2^(m+Q^3) := hx'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply harmonic_approx hp he.le
  intro i hi hi'
  have cap (n y : ℕ) (hn : n ≤ 2^(m+Q^3)) (hy : 2^m ≤ y) : n ≤ 2^(Q^3+1)*y := by
    rw [pow_add,mul_comm] at hn
    exact hn.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hy)
  rcases le_total X i with e|e
  · exact hq Q (by omega) B M hM f p i X (h1.trans hx) e (cap _ _ hi' hx)
  rw [abs_sub_comm]
  exact hq Q (by omega) B M hM f p X i (h1.trans hi) e (cap _ _ h2 hi)

end
end CollatzVisits.Transfer
