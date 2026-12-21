import ClipFinite
import Thin

/-!
# A winner for a stronger perturbation of small average size

Suppose a weight w in [0,1] removes mean mass at most U. If all remaining
frequencies were small, their posterior distribution would be subject to
the first clipping bound, using the smaller marginal lower bound p₀.
The entropy deficiency of this thinning is at most U / (1−U).
-/

open Real Finset FranklEntropy YZCertificate4005
namespace FranklPoint

private theorem lift_compare {x y r : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 0.4005)
    (hy : y ∈ Set.Icc (0:ℝ) 0.4005) (hr : 0 ≤ r) (h : x-y ≤ 2*r) :
    liftProb x ≤ liftProb y + 4*r := by
  rcases hx with ⟨hx,hx'⟩
  rcases hy with ⟨hy,hy'⟩
  unfold liftProb
  rcases le_total x y with hxy|hyx
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (by linarith : 0 ≤ 12-5*(y+x))]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hyx) (add_nonneg hx hy)]

theorem clip_general {n : ℕ} (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) {d : ℝ} (hd1 : d ≤ 0.41) (hmax : ∀ i, elementFreq F i ≤ d)
    (P : Finset (Fin n) → ℝ) (hp : IsProbDist F P)
    (hno : ∀ i, (∑ x ∈ F.filter (i ∈ ·), P x) ≤ 0.4005)
    (x₀ : ℝ) (hx : x₀ ∈ Set.Icc (0:ℝ) 0.4005)
    (hbase : ∀ i, x₀ - (∑ x ∈ F.filter (i ∈ ·), P x) ≤ 2*(d-elementFreq F i))
    (t : ℝ) (ht : 1 < t) :
    log t * (liftProb x₀-d) - (t-1)*(d-0.4005)*(50/11) ≤
      (1-d)*(log F.card - entropy F P) := by
  have hF := card_pos.mp (card_pos_of_hasNonemptySet hne)
  have hm0 : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  obtain ⟨Q,ho⟩ := output_of_cover cert4005 F P hp
    (fun i => by linarith [hno i]) huc hF
  let w := clipTest F Q t
  have hw := clip_range F Q t ht ho.prob
  obtain ⟨k,hk⟩ := perturb_winner F huc hne (fun x => (hmax x).trans hd1) w hw
  let B := F.filter (k ∈ ·)
  let f := elementFreq F k
  let u := ∑ x ∈ B, Q x
  let q := (t-1)*av F w
  let H := spill F Q t
  have hq : 0 ≤ q := mul_nonneg (sub_nonneg.mpr ht.le)
    (div_nonneg (sum_nonneg fun x hx => (hw x hx).1) hm0.le)
  have hs : (∑ x ∈ B, w x)/F.card ≤ av F w * f + (f-0.4005)*(50/11) := by
    rw [perturb_sum] at hk
    unfold f B elementFreq
    linarith only [hk]
  have he : log t * u ≤ H + f*q + (t-1)*(f-0.4005)*(50/11) := by
    have hh : log t * u - (t-1)*((∑ x ∈ B, w x)/F.card) ≤ H :=
      clip_event F Q t hF ht ho.prob B (filter_subset _ _)
    unfold q
    linarith only [hh, mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ht.le)]
  have hf : f ≤ d := hmax k
  have hy : (∑ x ∈ B, P x) ∈ Set.Icc (0:ℝ) 0.4005 :=
    ⟨sum_nonneg (fun x hx => hp.1 x (mem_filter.mp hx).1), hno k⟩
  have hl : liftProb x₀ ≤ u + 4*(d-f) :=
    (lift_compare hx hy (sub_nonneg.mpr hf) (hbase k)).trans (add_le_add (ho.marginal k) (le_refl _))
  have hv : 4 * log t ≤ (t-1)*(50/11) := by
    linarith [log_le_sub_one_of_pos (lt_trans zero_lt_one ht)]
  have hH : H + q = log t := by unfold H spill q w; ring
  have hd := mul_le_mul_of_nonneg_left (clip_cost t F P Q hF ht ho)
    (by linarith : 0 ≤ 1-d)
  have heu := congrArg (fun z => d*z) hH
  change (1-d)*H ≤ _ at hd
  linarith only [he,hd,heu,mul_le_mul_of_nonneg_left hl (log_pos ht).le,
    mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hf),mul_le_mul_of_nonneg_right hf hq]

def thin_test (d U t : ℝ) : Prop :=
  (1-d)*(U/(1-U)) <
    log t * (liftProb ((0.4005-U)/(1-U))-d) - (t-1)*(d-0.4005)*(50/11)

theorem thin_winner {n : ℕ} (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) {d : ℝ} (hd : 0.4005 ≤ d) (hd1 : d ≤ 0.41)
    (hmax : ∀ i, elementFreq F i ≤ d)
    (w : Finset (Fin n) → ℝ) (hw : ∀ x ∈ F, w x ∈ Set.Icc (0:ℝ) 1)
    (U t : ℝ) (hu : av F w ≤ U) (hU : U ≤ 0.4005)
    (ht : 1 < t) (htest : thin_test d U t) :
    ∃ i : Fin n, 0.4005 < ∑ x ∈ F.filter (i ∈ ·), thin F w x := by
  have hF := card_pos.mp (card_pos_of_hasNonemptySet hne)
  have hu0 : 0 ≤ av F w := div_nonneg (sum_nonneg fun x hx => (hw _ hx).1) (by positivity)
  have hU0 := hu0.trans hu
  have hu1 : av F w < 1 := by linarith
  have hm : 0 < 1-U := by linarith
  have hm' : 0 < 1-av F w := by linarith
  have hx : (0.4005-U)/(1-U) ∈ Set.Icc (0:ℝ) 0.4005 :=
    ⟨div_nonneg (by linarith) hm.le,(div_le_iff₀ hm).mpr (by linarith)⟩
  have hb (i) : (0.4005-U)/(1-U) - (∑ x ∈ F.filter (i ∈ ·), thin F w x) ≤
      2*(d-elementFreq F i) := by
    have h := thin_lower F w hF hw hu1 _ (filter_subset (i ∈ ·) F)
    change (elementFreq F i-av F w)/(1-av F w) ≤ _ at h
    have h1 : (0.4005-U)/(1-U) ≤ (0.4005-av F w)/(1-av F w) :=
      (div_le_div_iff₀ hm hm').mpr (by linarith)
    have h2 : (0.4005-av F w)/(1-av F w) - (elementFreq F i-av F w)/(1-av F w) ≤
        2*(d-elementFreq F i) := by
      rw [← sub_div,div_le_iff₀ hm']
      linarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ 2*(1-av F w))
        (sub_nonneg.mpr (hmax i))]
    linarith only [h,h1,h2]
  by_contra! hno
  have hh := clip_general F huc hne hd1 hmax _ (thin_prob F w hF hw hu1) hno _ hx hb t ht
  have he : av F w/(1-av F w) ≤ U/(1-U) := (div_le_div_iff₀ hm' hm).mpr (by linarith)
  exact htest.not_ge (hh.trans (mul_le_mul_of_nonneg_left
    ((thin_loss F w hF hw hu1).trans he) (by linarith)))

end FranklPoint
#print axioms FranklPoint.clip_general
#print axioms FranklPoint.thin_winner
