import Perturb

/-!
# Deleting a fractional part of each row

If the proportion removed is u, renormalizing the remaining mass loses
at most −log(1−u) in entropy. The argument permits zero remaining weights.
-/
open Real Finset FranklEntropy
namespace FranklPoint
variable {α : Type*} (F : Finset α) (w : α → ℝ)

noncomputable def thin (x : α) : ℝ := (1-w x)/F.card/(1-av F w)

theorem thin_event (B : Finset α) :
    (∑ x ∈ B, thin F w x) =
      (B.card/(F.card : ℝ) - (∑ x ∈ B, w x)/F.card)/(1-av F w) := by
  simp only [thin, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

theorem thin_prob (hF : F.Nonempty) (hw : ∀ x ∈ F, w x ∈ Set.Icc (0:ℝ) 1)
    (hu : av F w < 1) : IsProbDist F (thin F w) := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  constructor
  · intro x hx
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (hw x hx).2) hm.le) (sub_nonneg.mpr hu.le)
  · rw [thin_event, div_self hm.ne']
    exact div_self (sub_pos.mpr hu).ne'

theorem thin_loss (hF : F.Nonempty) (hw : ∀ x ∈ F, w x ∈ Set.Icc (0:ℝ) 1)
    (hu : av F w < 1) :
    log F.card - entropy F (thin F w) ≤ av F w / (1-av F w) := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have hh := sub_pos.mpr hu
  have hp := thin_prob F w hF hw hu
  have hl (x) (hx : x ∈ F) :
      thin F w x * (log F.card + log (1-av F w)) ≤ entTerm (thin F w x) := by
    by_cases hz : thin F w x = 0
    · simp [hz,entTerm_zero]
    have hpos := lt_of_le_of_ne (hp.1 x hx) (Ne.symm hz)
    have he : thin F w x ≤ ((F.card:ℝ)*(1-av F w))⁻¹ := by
      unfold thin
      rw [div_div, ← one_div]
      exact div_le_div_of_nonneg_right (by linarith [(hw x hx).1]) (mul_pos hm hh).le
    have hg := log_le_log hpos he
    rw [log_inv, log_mul hm.ne' hh.ne'] at hg
    rw [entTerm_eq_of_pos hpos]
    linarith [mul_le_mul_of_nonneg_left hg hpos.le]
  have hs := sum_le_sum hl
  rw [← sum_mul, hp.2, one_mul] at hs
  have hg := log_le_sub_one_of_pos (inv_pos.mpr hh)
  rw [log_inv, ← one_div,
    show 1/(1-av F w)-1 = av F w/(1-av F w) by field_simp; ring] at hg
  unfold entropy
  linarith only [hs,hg]

theorem thin_lower (hF : F.Nonempty) (hw : ∀ x ∈ F, w x ∈ Set.Icc (0:ℝ) 1)
    (hu : av F w < 1) (B : Finset α) (hb : B ⊆ F) :
    (B.card/(F.card : ℝ) - av F w) / (1-av F w) ≤ ∑ x ∈ B, thin F w x := by
  rw [thin_event]
  exact div_le_div_of_nonneg_right (sub_le_sub_left
    (div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg hb (fun x hx _ => (hw x hx).1))
      (Nat.cast_pos.mpr (card_pos.mpr hF)).le) _) (sub_nonneg.mpr hu.le)

end FranklPoint
#print axioms FranklPoint.thin_loss
#print axioms FranklPoint.thin_lower
