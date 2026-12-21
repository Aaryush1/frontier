import Clipping
import Hellinger

/-!
# Reflecting a bounded density around its mean

Given w in [0,1], put weight (1 + E w − w(x))/m on row x. Its relative
entropy from uniform is controlled by the variance of w. For a clipped
multiple of an output density this variance contracts the entropy loss.
-/

open Real Finset FranklEntropy
namespace FranklPoint
variable {α : Type*} (F : Finset α) (w : α → ℝ)

noncomputable def reflectLaw (x : α) : ℝ := (1 + av F w - w x)/F.card

theorem reflect_event (B : Finset α) :
    (∑ x ∈ B, reflectLaw F w x) = B.card/(F.card:ℝ)*(1 + av F w) -
      (∑ x ∈ B, w x)/F.card := by
  simp only [reflectLaw, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

theorem reflect_prob (hF : F.Nonempty) (hw : ∀ x ∈ F, w x ∈ Set.Icc (0:ℝ) 1) :
    IsProbDist F (reflectLaw F w) := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have hu : 0 ≤ av F w := div_nonneg (sum_nonneg fun x hx => (hw _ hx).1) hm.le
  constructor
  · intro x hx
    exact div_nonneg (by linarith [(hw _ hx).2]) hm.le
  · rw [reflect_event,div_self hm.ne']
    unfold av
    ring

theorem reflect_deficit (hF : F.Nonempty) (hw : ∀ x ∈ F, w x ∈ Set.Icc (0:ℝ) 1) (a : ℝ) :
    F.card * (log F.card - entropy F (reflectLaw F w)) ≤ ∑ x ∈ F, (w x - a)^2 := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have hr := reflect_prob F w hF hw
  let u := av F w
  have he (x) (hx : x ∈ F) :
      F.card*(reflectLaw F w x * log F.card - entTerm (reflectLaw F w x)) ≤
        (u-w x) + (u-w x)^2 := by
    have hmul : reflectLaw F w x * F.card = 1+u-w x := div_mul_cancel₀ _ hm.ne'
    by_cases hz : reflectLaw F w x = 0
    · rw [hz,entTerm_zero,zero_mul,sub_zero,mul_zero]
      rw [hz,zero_mul] at hmul
      rw [show u-w x = -1 by linarith]
      norm_num
    have hp := lt_of_le_of_ne (hr.1 x hx) (Ne.symm hz)
    have hl := log_le_sub_one_of_pos (mul_pos hp hm)
    rw [log_mul hp.ne' hm.ne',hmul] at hl
    have hpos : 0 < 1+u-w x := hmul ▸ mul_pos hp hm
    have h := mul_le_mul_of_nonneg_left hl hpos.le
    rw [entTerm_eq_of_pos hp]
    have h1 := congrArg (fun z => z * log F.card) hmul
    have h2 := congrArg (fun z => z * log (reflectLaw F w x)) hmul
    linarith only [h,h1,h2]
  have h := sum_le_sum he
  rw [← mul_sum, sum_sub_distrib, ← sum_mul, hr.2, one_mul] at h
  have hz : ∑ x ∈ F, (u-w x) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    unfold u av
    rw [mul_div_cancel₀ _ hm.ne', sub_self]
  have hs (x) (_ : x ∈ F) :
      (u-w x) + (u-w x)^2 ≤ (w x-a)^2 + (1+2*(u-a))*(u-w x) := by
    linarith only [sq_nonneg (u-a)]
  have hl := sum_le_sum hs
  rw [sum_add_distrib (f := fun x => (w x-a)^2), ← mul_sum,hz,mul_zero,add_zero] at hl
  exact h.trans hl

private theorem clip_scalar (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) (ha1 : a ≤ 0.36) :
    (min 1 (a*x) - a)^2 ≤ 0.9216 * (√x-1)^2 := by
  let b := min 1 (a*x)
  have hb : 0 ≤ b := le_min zero_le_one (mul_nonneg ha hx)
  have hb1 : b ≤ 1 := min_le_left _ _
  have hb' : √b ≤ 1 := by nlinarith [sq_sqrt hb]
  have ha' : √a ≤ 0.6 := by nlinarith [sq_sqrt ha]
  have he : (√a * √x - √a)^2 = a*(√x-1)^2 := by
    rw [← mul_sub_one, mul_pow, sq_sqrt ha]
  have hd : (√b-√a)^2 ≤ a*(√x-1)^2 := by
    rw [← he]
    rcases le_total (a*x) 1 with h|h
    · rw [show b = a*x from min_eq_right h, sqrt_mul ha]
    · have hba : √a ≤ √b := sqrt_le_sqrt (le_min (by linarith) (by linarith))
      have hbu : √b ≤ √a * √x := by
        rw [← sqrt_mul ha]
        exact sqrt_le_sqrt (min_le_right _ _)
      exact pow_le_pow_left₀ (sub_nonneg.mpr hba) (sub_le_sub_right hbu _) 2
  have hh : (√b+√a)^2 ≤ 2.56 := by
    nlinarith [sqrt_nonneg b, sqrt_nonneg a]
  have hfact : b-a = (√b+√a)*(√b-√a) := by
    rw [← sq_sub_sq, sq_sqrt hb, sq_sqrt ha]
  change (b-a)^2 ≤ _
  rw [hfact,mul_pow]
  have hg := mul_le_mul hh hd (sq_nonneg _) (by norm_num)
  linarith only [hg, mul_le_mul_of_nonneg_right ha1 (sq_nonneg (√x-1))]

theorem clip_reflect (Q : α → ℝ) (hF : F.Nonempty) (hq : IsProbDist F Q)
    (t : ℝ) (ht : 1 < t) (ha1 : log t ≤ 0.36*(t-1)) :
    log F.card - entropy F (reflectLaw F (clipTest F Q t)) ≤
      0.9216 * (log F.card - entropy F Q) := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  let a := log t/(t-1)
  have ha : 0 ≤ a := div_nonneg (log_pos ht).le (sub_nonneg.mpr ht.le)
  have ha' : a ≤ 0.36 := (div_le_iff₀ (sub_pos.mpr ht)).mpr ha1
  have hs (x) (hx : x ∈ F) :
      (clipTest F Q t x-a)^2 ≤ 0.9216*(√(density F Q x)-1)^2 := by
    rw [show clipTest F Q t x = min 1 (a*density F Q x) by
      unfold clipTest a density; congr 1; ring]
    exact clip_scalar _ _ (mul_nonneg (hq.1 x hx) hm.le) ha ha'
  have h := (reflect_deficit F _ hF (clip_range F Q t ht hq) a).trans (sum_le_sum hs)
  rw [← mul_sum] at h
  apply le_of_mul_le_mul_left _ hm
  rw [mul_left_comm (F.card:ℝ) 0.9216]
  exact h.trans (mul_le_mul_of_nonneg_left (hellinger_sum F Q hF hq) (by norm_num))

end FranklPoint
#print axioms FranklPoint.clip_reflect
