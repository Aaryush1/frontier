import AllWindows

/-!
# Summation by parts from prefix averages to moving harmonic means
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {a b i m w : ℕ} {ε z : ℝ} {f : ℕ → ℝ}

lemma prefix_identity (f : ℕ → ℝ) (i : ℕ) :
    average f 0 i * (i:ℝ) = block f 0 i := by
  by_cases h : i = 0
  · simp [h,block]
  exact div_mul_cancel₀ _ (by positivity)

lemma abel_term (f : ℕ → ℝ) (z : ℝ) (hi : 0 < i) :
    f i/i - z*(1/(i:ℝ)) =
      (average f 0 (i+1) - average f 0 i) + (average f 0 (i+1)-z)/i := by
  have h : average f 0 (i+1)*((i:ℝ)+1) = average f 0 i*i + f i := by
    rw [←Nat.cast_succ,prefix_identity,prefix_identity,block_add]
    simp [block]
  apply (mul_left_cancel₀ (by positivity : (i:ℝ) ≠ 0))
  field_simp
  linarith

lemma abel_sum (f : ℕ → ℝ) (z : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    H f a b - z * H ones a b = (average f 0 b - average f 0 a) +
      ∑ i ∈ Ico a b, (average f 0 (i+1)-z)/i := by
  unfold H ones
  rw [mul_sum,←sum_sub_distrib,←sum_Ico_sub (average f 0) hab,←sum_add_distrib]
  exact sum_congr rfl fun i hi ↦ abel_term _ _ (ha.trans_le (mem_Ico.mp hi).1)

lemma abel_error (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i ≤ b → |average f 0 i - z| ≤ ε) :
    |H f a b - z * H ones a b| ≤ 2*ε + ε * H ones a b := by
  have hs : |average f 0 b - average f 0 a| ≤ 2*ε := by
    rw [two_mul]
    exact (abs_sub_le _ z _).trans (add_le_add (h b hab le_rfl) ((abs_sub_comm z (average f 0 a)).trans_le (h a le_rfl hab)))
  rw [abel_sum f z ha hab]
  apply le_trans (abs_add_le _ _) (add_le_add hs _)
  unfold H ones
  rw [mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i hi
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  rw [abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ i),←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (h _ (by omega) hr) (by positivity)

lemma harmonic_approx (hw : 0 < w) (he : 0 ≤ ε)
    (h : ∀ i, 2^m ≤ i → i ≤ 2^(m+w) → |average f 0 i - z| ≤ ε) :
    |hmean f m w - z| ≤ 5*ε := by
  have h1 : 1/2 ≤ J ones m w :=
    le_trans (by gcongr;exact_mod_cast hw) (J_ones m w).1
  apply (hmean_control f m hw).mpr
  apply (abel_error (by positivity) (two_shift m w) h).trans
  change 2*ε + ε*J ones m w ≤ _
  linarith [mul_le_mul_of_nonneg_left h1 he]

lemma average_window (ε : ℝ) (he : 0 < ε) :
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ M : ℕ, M ≤ 2^(Q^4) →
    ∀ f, Test M f → ∀ m X : ℕ, 8*Q^4 ≤ m → 2^m ≤ X → X ≤ 2^(m+1) →
    |hmean f m (Q^3) - average f 0 X| ≤ 5*ε := by
  obtain ⟨q,hq⟩ := uniform_stability ε he
  refine ⟨q+1,fun Q hQ M hM f p m X hm hx hx' ↦ ?_⟩
  have qp : 0 < Q := by omega
  have h1 : 2^(8*Q^4) ≤ 2^m := Nat.pow_le_pow_right (by decide) hm
  have hp : 0 < Q^3 := by positivity
  have h2 : X ≤ 2^(m+Q^3) := hx'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply harmonic_approx hp he.le
  intro i hi hi'
  have cap (n y : ℕ) (hn : n ≤ 2^(m+Q^3)) (hy : 2^m ≤ y) : n ≤ 2^(Q^3+1)*y := by
    rw [pow_add,mul_comm] at hn
    exact hn.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hy)
  rcases le_total X i with e|e
  · exact hq Q (by omega) M hM f p i X (h1.trans hx) e (cap _ _ hi' hx)
  rw [abs_sub_comm]
  exact hq Q (by omega) M hM f p X i (h1.trans hi) e (cap _ _ h2 hi)

end
end CollatzVisits.Transfer
