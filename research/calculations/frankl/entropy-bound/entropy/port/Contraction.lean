import Clipping
import Hellinger
import Thin
import RationalLoss

/-!
# Clipping and renormalization contract the input entropy loss

The divergence of the renormalized input from uniform is bounded by
the variance of its density. Centering the clipped weights at their
unclipped mean and applying the rational estimate controls this variance
by a strict fraction of the divergence of the output.
-/
open Real Finset FranklEntropy
namespace FranklPoint
variable {α : Type*} (F : Finset α)

theorem variance_bound (P : α → ℝ) (hF : F.Nonempty) (hp : IsProbDist F P) :
    F.card * (log F.card - entropy F P) ≤ ∑ x ∈ F, (density F P x - 1)^2 := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have hs (x) (hx : x ∈ F) :
      F.card*(P x * log F.card - entTerm (P x)) ≤
      (density F P x - 1)^2 + (density F P x - 1) := by
    by_cases hz : P x = 0
    · simp [hz,entTerm_zero,density]
    have hx0 := lt_of_le_of_ne (hp.1 x hx) (Ne.symm hz)
    have hl := log_le_sub_one_of_pos (mul_pos hx0 hm)
    rw [log_mul hx0.ne' hm.ne'] at hl
    rw [entTerm_eq_of_pos hx0]
    unfold density
    linarith only [mul_le_mul_of_nonneg_left hl (mul_pos hx0 hm).le]
  have hh := sum_le_sum hs
  have he : ∑ x ∈ F, (density F P x - 1) = 0 := by
    unfold density
    rw [sum_sub_distrib,← sum_mul,hp.2,one_mul,sum_const,nsmul_eq_mul,mul_one,sub_self]
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, hp.2, one_mul, sum_add_distrib,he,add_zero] at hh
  exact hh

theorem thin_variance (w : α → ℝ) (hF : F.Nonempty)
    (hw : ∀ x ∈ F, w x ∈ Set.Icc (0:ℝ) 1) (hu : av F w < 1) (a : ℝ) :
    F.card * ((1-av F w)^2*(log F.card - entropy F (thin F w))) ≤
      ∑ x ∈ F, (w x-a)^2 := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have hu' := sub_pos.mpr hu
  have hh := mul_le_mul_of_nonneg_left (variance_bound F _ hF (thin_prob F w hF hw hu))
    (sq_nonneg (1-av F w))
  rw [mul_left_comm (F.card:ℝ)]
  rw [mul_sum] at hh
  apply hh.trans
  let u := av F w
  have hs (x) (_ : x ∈ F) :
      (1-u)^2*(density F (thin F w) x - 1)^2 ≤ (w x-a)^2 + 2*(u-a)*(u-w x) := by
    have he : (1-u)*(density F (thin F w) x - 1) = u-w x := by
      unfold density thin u
      field_simp
      ring
    rw [← mul_pow,he]
    linarith only [sq_nonneg (u-a)]
  have hz : ∑ x ∈ F, (u-w x) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold u av
    rw [mul_div_cancel₀ _ hm.ne', sub_self]
  have hv := sum_le_sum hs
  rw [sum_add_distrib, ← mul_sum, ← mul_sum,hz,mul_zero,add_zero,mul_sum] at hv
  exact hv

theorem clip_variance (Q : α → ℝ) (hF : F.Nonempty) (hq : IsProbDist F Q)
    (t : ℝ) (ht : 1 < t) (ha1 : log t ≤ 0.3585*(t-1)) :
    let a := log t/(t-1)
    (∑ x ∈ F, (clipTest F Q t x-a)^2) ≤
      F.card * (clipFactor a * (log F.card - entropy F Q)) := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  let a := log t/(t-1)
  have ha : 0 ≤ a := div_nonneg (log_pos ht).le (sub_nonneg.mpr ht.le)
  have ha' : a ≤ 0.3585 := (div_le_iff₀ (sub_pos.mpr ht)).mpr ha1
  have hs (x) (hx : x ∈ F) :
      (clipTest F Q t x-a)^2 ≤
        clipFactor a * (F.card * (Q x * log F.card - entTerm (Q x) - Q x) + 1) := by
    rw [show clipTest F Q t x = min 1 (a*density F Q x) by
      unfold clipTest a density; congr 1; ring]
    apply (clip_loss (mul_nonneg (hq.1 x hx) hm.le) ha ha').trans_eq
    by_cases hz : Q x = 0
    · simp [hz,entTerm_zero]
    rw [log_mul hz hm.ne', entTerm_eq_of_pos (lt_of_le_of_ne (hq.1 x hx) (Ne.symm hz))]
    ring
  have h := sum_le_sum hs
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← sum_mul, hq.2,
      one_mul, sum_const,nsmul_eq_mul,mul_one] at h
  apply h.trans_eq
  unfold entropy a
  ring

theorem clip_thin (Q : α → ℝ) (hF : F.Nonempty) (hq : IsProbDist F Q)
    (t : ℝ) (ht : 1 < t) (ha1 : log t ≤ 0.3585*(t-1)) :
    let a := log t/(t-1)
    let w := clipTest F Q t
    av F w ≤ a ∧ av F w < 1 ∧
    (1-av F w)^2 * (log F.card - entropy F (thin F w)) ≤
      clipFactor a * (log F.card - entropy F Q) := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  let a := log t/(t-1)
  let w := clipTest F Q t
  have ha' : a ≤ 0.3585 := (div_le_iff₀ (sub_pos.mpr ht)).mpr ha1
  have hspill := clip_event F Q t hF ht hq ∅ (empty_subset _)
  simp only [sum_empty, zero_div, mul_zero, sub_zero] at hspill
  have hu : av F w ≤ a := by
    rw [show a = log t/(t-1) from rfl, le_div_iff₀ (sub_pos.mpr ht),mul_comm]
    exact sub_nonneg.mp hspill
  have hu' : av F w < 1 := by linarith
  exact ⟨hu,hu',le_of_mul_le_mul_left ((thin_variance F w hF
    (clip_range F Q t ht hq) hu' a).trans (clip_variance F Q hF hq t ht ha1)) hm⟩

end FranklPoint
#print axioms FranklPoint.variance_bound
#print axioms FranklPoint.clip_thin
