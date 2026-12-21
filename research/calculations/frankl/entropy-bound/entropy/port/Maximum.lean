import FranklEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Constrained entropy maximization on a finite family

An alternative distribution of strictly higher entropy must violate the
frequency constraint at a point where the maximizing law is already on
the boundary. Otherwise a small mixture would improve the maximum.
-/
open Real Finset FranklEntropy
namespace FranklPoint
variable {α : Type*} [DecidableEq α] (F : Finset (Finset α))

def feasible (P : Finset α → ℝ) : Prop :=
  IsProbDist F P ∧ ∀ i, (∑ x ∈ F.filter (i ∈ ·), P x) ≤ 0.4005

structure Optimum (P : Finset α → ℝ) : Prop where
  adm : feasible F P
  best : ∀ R, feasible F R → entropy F R ≤ entropy F P

private lemma entTerm_real (x : ℝ) : entTerm x = negMulLog x := by
  by_cases h : x = 0
  · simp [h,entTerm_zero]
  · simp [entTerm,h,negMulLog_eq_neg]

theorem exists_optimum (P : Finset α → ℝ) (hp : feasible F P) :
    ∃ Q, Optimum F Q := by
  let S : Set (Finset α → ℝ) :=
    Set.univ.pi (fun _ => Set.Icc (0:ℝ) 1) ∩
      {w | (∑ x ∈ F, w x) = 1} ∩
      ⋂ i : α, {w | (∑ x ∈ F.filter (i ∈ ·), w x) ≤ 0.4005}
  have hs : IsCompact S := by
    have h1 : IsCompact (Set.univ.pi (fun _ : Finset α => Set.Icc (0:ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    refine (h1.inter_right ?_).inter_right (isClosed_iInter fun i => ?_)
    · exact isClosed_eq (continuous_finsetSum _ (fun x _ => continuous_apply x)) continuous_const
    · exact isClosed_le (continuous_finsetSum _ (fun x _ => continuous_apply x)) continuous_const
  let restrict (w : Finset α → ℝ) (x : Finset α) := if x ∈ F then w x else 0
  have he (w : Finset α → ℝ) (x) (hx : x ∈ F) : restrict w x = w x := if_pos hx
  have hr (w : Finset α → ℝ) (hw : feasible F w) : restrict w ∈ S := by
    refine ⟨⟨?_, ?_⟩, Set.mem_iInter.mpr fun i => ?_⟩
    · intro x _
      by_cases hx : x ∈ F
      · rw [he w x hx]
        exact ⟨hw.1.1 x hx,(single_le_sum hw.1.1 hx).trans hw.1.2.le⟩
      · simp [restrict,hx]
    · change (∑ x ∈ F, restrict w x) = 1
      rw [sum_congr rfl (he w),hw.1.2]
    · change (∑ x ∈ F.filter (i ∈ ·), restrict w x) ≤ 0.4005
      rw [sum_congr rfl (fun x hx => he w x (mem_filter.mp hx).1)]
      exact hw.2 i
  have hc : Continuous (entropy F) := by
    unfold entropy
    simp_rw [entTerm_real]
    exact continuous_finsetSum _ (fun x _ => continuous_negMulLog.comp (continuous_apply x))
  obtain ⟨Q,hQ,hmax⟩ := hs.exists_isMaxOn ⟨_,hr P hp⟩ hc.continuousOn
  refine ⟨Q,⟨⟨fun x _ => (hQ.1.1 x (Set.mem_univ _)).1, hQ.1.2⟩,
    fun i => Set.mem_iInter.mp hQ.2 i⟩,?_⟩
  intro R hR
  rw [← entropy_congr (he R)]
  exact hmax (hr R hR)

omit [DecidableEq α] in
private theorem mix_gain (P Q : Finset α → ℝ) (hp : IsProbDist F P) (hq : IsProbDist F Q)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hgain : entropy F P < entropy F Q) :
    entropy F P < entropy F (fun x => (1-t)*P x + t*Q x) := by
  have h (x) (hx : x ∈ F) :
      (1-t)*entTerm (P x) + t*entTerm (Q x) ≤ entTerm ((1-t)*P x + t*Q x) := by
    simp only [entTerm_real]
    exact concaveOn_negMulLog.2 (hp.1 x hx) (hq.1 x hx)
      (sub_nonneg.mpr ht1) ht.le (by ring)
  have hh := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hh
  unfold entropy at *
  linarith only [hh,mul_lt_mul_of_pos_left hgain ht]

theorem Optimum.active [Fintype α] [Nonempty α] (P Q : Finset α → ℝ)
    (hP : Optimum F P) (hQ : IsProbDist F Q) (hg : entropy F P < entropy F Q) :
    ∃ i : α, (∑ x ∈ F.filter (i ∈ ·), P x) = 0.4005 ∧
      0.4005 < ∑ x ∈ F.filter (i ∈ ·), Q x := by
  let p (i : α) := ∑ x ∈ F.filter (i ∈ ·), P x
  let q (i : α) := ∑ x ∈ F.filter (i ∈ ·), Q x
  let gap (i : α) := if p i < 0.4005 then 0.4005-p i else 1
  have hgap (i : α) : 0 < gap i := by unfold gap; split <;> linarith
  obtain ⟨k,_,hk⟩ := exists_min_image (univ : Finset α) gap univ_nonempty
  let t := min 1 (gap k)
  have ht : 0 < t := lt_min zero_lt_one (hgap k)
  have ht1 : t ≤ 1 := min_le_left _ _
  have hp := hP.adm.1
  by_contra! h
  apply (mix_gain F P Q hp hQ t ht ht1 hg).not_ge
  apply hP.best
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x hx
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hp.1 x hx)) (mul_nonneg ht.le (hQ.1 x hx))
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hQ.2]
    ring
  · intro i
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    change (1-t)*p i + t*q i ≤ 0.4005
    have hpi : p i ≤ 0.4005 := hP.adm.2 i
    rcases lt_or_eq_of_le hpi with hlt|he
    · have hu : t ≤ gap i := (min_le_right _ _).trans (hk i (mem_univ _))
      rw [show gap i = 0.4005-p i by simp [gap,hlt]] at hu
      have hp0 : 0 ≤ p i := sum_nonneg fun x hx => hp.1 x (mem_filter.mp hx).1
      have hq1 : q i ≤ 1 :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun x hx _ => hQ.1 x hx)).trans hQ.2.le
      linarith only [hu,mul_le_mul_of_nonneg_left hq1 ht.le,mul_nonneg ht.le hp0]
    · have hq : q i ≤ 0.4005 := h i he
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left hq ht.le]

end FranklPoint
#print axioms FranklPoint.exists_optimum
#print axioms FranklPoint.Optimum.active
