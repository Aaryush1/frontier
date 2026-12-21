import Maximum
import Reflection
import DeleteFrequency

/-!
# Entropy maximization and reflection

Use a maximum-entropy input with all frequencies capped by the certified
constant. The reflection of its clipped posterior output has higher
entropy, so some tight marginal must increase. Reading that marginal in
the output gives a lower bound on the entropy loss of the original input.
-/
open Real Finset FranklEntropy YZCertificate4005
namespace FranklPoint

theorem optimal_bound {n : ℕ} (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) (h0 : ∅ ∈ F) {d M : ℝ} (hd : 4005/10000 ≤ d)
    (hd1 : d ≤ 1) (hM : (F.card : ℝ) ≤ M) (hmax : ∀ i, elementFreq F i ≤ d)
    (t : ℝ) (ht : 1 < t) (ha1 : log t ≤ 0.36*(t-1)) :
    log t * (liftProb 0.4005-d) - (t-1)*(d-0.4005) ≤
       (1-d)*loss M (4005/10000 / d) := by
  have hF : F.Nonempty := ⟨∅,h0⟩
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have hd0 : 0 < d := by linarith
  let a := 4005/10000 / d
  have ha : 0 < a := div_pos (by norm_num) hd0
  have ha' : a ≤ 1 := (div_le_one hd0).mpr hd
  have hp : feasible F (dilute F a) := by
    refine ⟨dilute_prob F a h0 ha ha',?_⟩
    intro i
    rw [dilute_mass]
    have he : a*d = 0.4005 := by unfold a; rw [div_mul_cancel₀ _ hd0.ne']; norm_num
    exact (mul_le_mul_of_nonneg_left (hmax i) ha.le).trans he.le
  obtain ⟨P,hP⟩ := exists_optimum F _ hp
  obtain ⟨j,hj⟩ := Frankl4005.frequency F huc hne
  let : Nonempty (Fin n) := ⟨j⟩
  have hlt : entropy F P < log F.card := by
    by_contra! h
    have huni := uniform_of_entropy F P hF hP.adm.1 h
    have he : (∑ x ∈ F.filter (j ∈ ·), P x) = elementFreq F j := by
      rw [sum_congr rfl (fun x hx => huni x (mem_filter.mp hx).1)]
      simp [sum_const,nsmul_eq_mul,elementFreq,div_eq_mul_inv]
    linarith only [he,hj,hP.adm.2 j]
  obtain ⟨Q,ho⟩ := output_of_cover cert4005 F P hP.adm.1
    (fun i => by linarith [hP.adm.2 i]) huc hF
  let w := clipTest F Q t
  have hw := clip_range F Q t ht ho.prob
  have hg : entropy F P < entropy F (reflectLaw F w) := by
    unfold w
    linarith only [clip_reflect F Q hF ho.prob t ht ha1,output_entropy F P Q ho,hlt]
  obtain ⟨k,hk,hk'⟩ := Optimum.active F P _ hP (reflect_prob F w hF hw) hg
  let B := F.filter (k ∈ ·)
  let H := spill F Q t
  have hs : (∑ x ∈ B, w x)/F.card ≤ d-0.4005 + d*av F w := by
    rw [reflect_event] at hk'
    have hu : 0 ≤ av F w := div_nonneg (sum_nonneg fun x hx => (hw _ hx).1) hm.le
    have hf := mul_le_mul_of_nonneg_right (hmax k) (by linarith : 0 ≤ 1+av F w)
    unfold B
    unfold elementFreq at hf
    linarith only [hk',hf]
  have hl := ho.marginal k
  rw [hk] at hl
  have hh : log t * (∑ x ∈ B, Q x) - (t-1)*((∑ x ∈ B, w x)/F.card) ≤ H :=
    clip_event F Q t hF ht ho.prob B (filter_subset _ _)
  have hdef : H ≤ loss M a := by
    have hloss := loss_mono hm hM ha ha'
    rw [← dilute_loss F a h0 ha ha'] at hloss
    exact (clip_cost t F P Q hF ht ho).trans ((sub_le_sub_left (hP.best _ hp) _).trans hloss)
  have hH : H + (t-1)*av F w = log t := by unfold H spill w; ring
  change log t * (liftProb 0.4005-d) - (t-1)*(d-0.4005) ≤ (1-d)*loss M a
  change liftProb 0.4005 ≤ ∑ x ∈ B, Q x at hl
  linarith only [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr ht.le), hh,
    mul_le_mul_of_nonneg_left hl (log_pos ht).le, congrArg (fun z => d*z) hH,
    mul_le_mul_of_nonneg_left hdef (sub_nonneg.mpr hd1)]

end FranklPoint
#print axioms FranklPoint.optimal_bound
