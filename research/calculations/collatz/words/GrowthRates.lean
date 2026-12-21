import IntegerGrowth
import ModerateRing

/-!
# Limits and arithmetic of three normalized logarithms
-/
noncomputable section
namespace Vocabulary
open Filter Topology Finset

variable {N : ℕ → ℕ} {f : ℕ → ℚ}

lemma growth_mul (N : ℕ → ℕ) (v : Fin 3) (f g : ℕ → ℚ) (n : ℕ)
    (hf : f n ≠ 0) (hg : g n ≠ 0) :
    growth N v (fun n => f n * g n) n = growth N v f n + growth N v g n := by
  unfold growth
  rw [mag_mul,Real.logb_mul (mag_pos v hf).ne' (mag_pos v hg).ne',add_div]

lemma speed_tendsto (hN : Tendsto N horizon atTop) (v : Fin 3) (f : ℕ → ℚ)
    (hm : Moderate N (↑f)) :
    Tendsto (growth N v f) horizon (𝓝 (speed N v (↑f))) := by
  apply tendsto_nhds_limUnder
  by_cases hx : (↑f : BoundaryField) = 0
  · have hz : f =ᶠ[horizon] (fun _ => (0:ℚ)) := Germ.coe_eq.mp hx
    refine ⟨0,(tendsto_const_nhds (x:=(0:ℝ))).congr' ?_⟩
    filter_upwards [hz] with n hn
    simp [growth,hn,localMag]
  obtain ⟨D,C,R,hD,y,hb,he⟩ := hm
  have he' : (fun n => f n * ((D:ℚ) * 6^(C*N n))) =ᶠ[horizon] (fun n => (y n:ℚ)) :=
    Germ.coe_eq.mp he
  refine ⟨_,((tendsto_integer hN v hb).sub (tendsto_common hN v D C hD)).congr' ?_⟩
  filter_upwards [he',germ_nz hx] with n hn hnf
  let d (n : ℕ) := (D:ℚ) * 6^(C*N n)
  have h := growth_mul N v f d n hnf (by unfold d; positivity)
  change growth N v (fun n => (y n:ℚ)) n - growth N v d n = growth N v f n
  apply sub_eq_iff_eq_add.mpr
  rw [← h]
  exact congrArg (fun q : ℚ => Real.logb 2 (localMag v q) / (N n:ℝ)) hn.symm

lemma speed_mul (hN : Tendsto N horizon atTop) (v : Fin 3) (x y : BoundaryField)
    (hm : Moderate N x) (hm' : Moderate N y) (hx : x ≠ 0) (hy : y ≠ 0) :
    speed N v (x*y) = speed N v x + speed N v y := by
  induction x, y using Germ.inductionOn₂ with
  | _ f g =>
    apply speed_eq (f:=fun n => f n * g n)
    apply ((speed_tendsto hN v f hm).add (speed_tendsto hN v g hm')).congr'
    filter_upwards [germ_nz hx,germ_nz hy] with n hf hg
    exact (growth_mul N v f g n hf hg).symm

lemma speed_total (hN : Tendsto N horizon atTop) (x : BoundaryField)
    (hm : Moderate N x) (hx : x ≠ 0) : 0 ≤ ∑ v, speed N v x := by
  obtain ⟨D,C,R,hD,y,hb,he⟩ := id hm
  have ht := integer_total hN hb
  rw [← he] at ht
  simp only [speed_mul hN _ x _ hm (common_moderate hN D C) hx (common_ne_zero hD),
    sum_add_distrib,common_balance hN D C hD,add_zero] at ht
  exact ht

lemma speed_upper (hN : Tendsto N horizon atTop) (v : Fin 3) (f : ℕ → ℚ)
    (hm : Moderate N (↑f)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in horizon, localMag v (f n) ≤ (2:ℝ)^((speed N v (↑f)+δ)*(N n:ℝ)) := by
  have ht := (speed_tendsto hN v f hm).eventually (gt_mem_nhds
    (lt_add_of_pos_right _ hδ))
  filter_upwards [ht,hN.eventually (eventually_gt_atTop 0)] with n hn hp
  by_cases hf : f n = 0
  · simp [localMag,hf]; positivity
  rw [← Real.logb_le_logb (by norm_num : (1:ℝ)<2) (mag_pos v hf) (by positivity),
    Real.logb_rpow (by norm_num) (by norm_num)]
  exact (div_lt_iff₀ (by positivity : (0:ℝ)<N n)).mp hn |>.le

end Vocabulary
