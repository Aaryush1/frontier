import ActiveMargin
import DeleteFrequency

/-!
# Entropy maximization, fractional deletion and an extra mass at zero

Maximize entropy under the frequency cap, delete clipped output mass
and spend the remaining entropy margin on a mixture with the empty row.
At an active column the clipped output mass is then small. Comparing the
output marginal lower bound with the maximal spill gives the claimed
family-size constraint.
-/
open Real Finset FranklEntropy YZCertificate4005
namespace FranklPoint

theorem margin_bound {n : ℕ} (F : Finset (Finset (Fin n))) (huc : IsUnionClosed F)
    (hne : HasNonemptySet F) (h0 : ∅ ∈ F) {d M : ℝ} (hd : 4005/10000 ≤ d)
    (hM : (F.card : ℝ) ≤ M) (hmax : ∀ i, elementFreq F i ≤ d)
    {t A σ L : ℝ} (ht : 1 < t) (hta : log t ≤ A*(t-1)) (hA : A ≤ 0.3585)
    (hs : 0 ≤ σ) (hL : log M ≤ L)
    (hcost : clipFactor A < (1-A)^2*(1-σ*L))
    (hcap : (t-1)*(1-A)*0.4005*σ ≤ 1-0.4005) :
    log t * (liftProb 0.4005-0.4005) - (t-1)*(d-0.4005) ≤
       (1-0.4005-(t-1)*(1-A)*0.4005*σ)*loss M (4005/10000 / d) := by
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
  let D := log F.card - entropy F P
  have hD : 0 < D := sub_pos.mpr hlt
  obtain ⟨hu,k,hk,hk'⟩ := Optimum.clip_active F P Q h0 hP hlt ho
    ht hta hA hs ((log_le_log hm hM).trans hL) hcost
  let B := F.filter (k ∈ ·)
  let H := spill F Q t
  have hu' : av F w < 1 := hu.trans_lt (by linarith)
  have he : (∑ x ∈ B, w x)/F.card ≤ d-0.4005 + 0.4005*av F w - (1-A)*0.4005*σ*D := by
    rw [thin_event] at hk'
    have hz := (lt_div_iff₀ (sub_pos.mpr hu')).mp hk'
    have hf := hmax k
    unfold elementFreq at hf
    have hd' := mul_le_mul_of_nonneg_right hu (mul_nonneg hs hD.le)
    unfold B D
    unfold D at hd'
    linarith only [hz,hf,hd']
  have hl := ho.marginal k
  rw [hk] at hl
  have hh : log t * (∑ x ∈ B, Q x) - (t-1)*((∑ x ∈ B, w x)/F.card) ≤ H :=
    clip_event F Q t hF ht ho.prob B (filter_subset _ _)
  have hdef : D ≤ loss M a := by
    have hloss := loss_mono hm hM ha ha'
    rw [← dilute_loss F a h0 ha ha'] at hloss
    exact (sub_le_sub_left (hP.best _ hp) _).trans hloss
  have hcost' : H ≤ D := clip_cost t F P Q hF ht ho
  have hH : H + (t-1)*av F w = log t := by unfold H spill w; ring
  change log t * (liftProb 0.4005-0.4005) - (t-1)*(d-0.4005) ≤
    (1-0.4005-(t-1)*(1-A)*0.4005*σ)*loss M a
  change liftProb 0.4005 ≤ ∑ x ∈ B, Q x at hl
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht.le), hh,
    mul_le_mul_of_nonneg_left hl (log_pos ht).le, hH, hcost',
    mul_le_mul_of_nonneg_left hdef (sub_nonneg.mpr hcap)]

end FranklPoint
#print axioms FranklPoint.margin_bound
