import Contraction

/-!
# Using the entropy margin to increase the winning frequency

If a candidate distribution has entropy more than (1+b) times the
optimum, it still beats the optimum after adding b units of mass on
the empty row and renormalizing. Hence it has a marginal exceeding
(1+b) times the cap at an active constraint of the optimum.
-/

open Real Finset FranklEntropy
namespace FranklPoint
variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    (F : Finset (Finset α)) (P R : Finset α → ℝ)

theorem Optimum.active_ratio (h0 : ∅ ∈ F) (hP : Optimum F P)
    (hR : IsProbDist F R) (b : ℝ) (hb : 0 ≤ b)
    (hg : (1+b)*entropy F P < entropy F R) :
    ∃ i : α, (∑ x ∈ F.filter (i ∈ ·), P x) = 0.4005 ∧
      (1+b)*0.4005 < ∑ x ∈ F.filter (i ∈ ·), R x := by
  let a := (1+b)⁻¹
  have hu : 0 < 1+b := by linarith
  have ha : 0 < a := inv_pos.mpr hu
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let D (x : Finset α) : ℝ := if x = ∅ then 1 else 0
  let T (x : Finset α) := a*R x + (1-a)*D x
  have hd : IsProbDist F D := by
    refine ⟨?_,by simp [D,h0]⟩
    intro x _
    unfold D
    split <;> norm_num
  have ht : IsProbDist F T := by
    constructor
    · intro x hx
      exact add_nonneg (mul_nonneg ha.le (hR.1 x hx))
        (mul_nonneg (sub_nonneg.mpr ha1) (hd.1 x hx))
    unfold T
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hR.2, hd.2]
    ring
  have he (x : ℝ) : entTerm x = negMulLog x := by
    by_cases h : x = 0
    · simp [h,entTerm_zero]
    · simp [entTerm,h,negMulLog_eq_neg]
  have hi (x) (hx : x ∈ F) : a*entTerm (R x) ≤ entTerm (T x) := by
    have hz : negMulLog (D x) = 0 := by unfold D; split <;> simp
    have hh := concaveOn_negMulLog.2 (hR.1 x hx) (hd.1 x hx)
      ha.le (sub_nonneg.mpr ha1) (by ring)
    rw [hz,smul_zero,add_zero] at hh
    rw [he,he]
    exact hh
  have hl := sum_le_sum hi
  rw [← mul_sum] at hl
  have hg' : entropy F P < entropy F T :=
    ((lt_inv_mul_iff₀ hu).mpr hg).trans_le hl
  obtain ⟨i,hp,hq⟩ := Optimum.active F P _ hP ht hg'
  have he' (x) (hx : x ∈ F.filter (i ∈ ·)) : T x = a*R x := by
    have hh : x ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i,(mem_filter.mp hx).2⟩
    simp [T,D,hh]
  rw [sum_congr rfl he', ← mul_sum] at hq
  exact ⟨i,hp,(lt_inv_mul_iff₀ hu).mp hq⟩

theorem Optimum.clip_active (Q : Finset α → ℝ) (h0 : ∅ ∈ F) (hP : Optimum F P)
    (hlt : entropy F P < log F.card) (ho : Output F P Q)
    {t A σ L : ℝ} (ht : 1 < t) (ha : log t ≤ A*(t-1)) (hA : A ≤ 0.3585)
    (hs : 0 ≤ σ) (hL : log F.card ≤ L)
    (hcost : clipFactor A < (1-A)^2*(1-σ*L)) :
    let w := clipTest F Q t
    av F w ≤ A ∧ ∃ i : α, (∑ x ∈ F.filter (i ∈ ·), P x) = 0.4005 ∧
      (1+σ*(log F.card-entropy F P))*0.4005 < ∑ x ∈ F.filter (i ∈ ·), thin F w x := by
  have hF : F.Nonempty := ⟨∅,h0⟩
  let w := clipTest F Q t
  let D := log F.card - entropy F P
  let a := log t/(t-1)
  have hd : 0 < D := sub_pos.mpr hlt
  have ha0 : 0 ≤ a := div_nonneg (log_pos ht).le (sub_nonneg.mpr ht.le)
  have ha' : a ≤ A := (div_le_iff₀ (sub_pos.mpr ht)).mpr ha
  have hf : clipFactor a ≤ clipFactor A := by
    unfold clipFactor
    nlinarith
  have hf0 : 0 ≤ clipFactor a := by unfold clipFactor; positivity
  have hpos : 0 < 1-σ*L := by
    by_contra! h
    exact ((hf0.trans hf).trans_lt hcost).not_ge
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)
  obtain ⟨hu,hu',hc⟩ := clip_thin F Q hF ho.prob t ht
    (ha.trans (mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr ht.le)))
  have huA : av F w ≤ A := hu.trans ha'
  have hg : log F.card - entropy F (thin F w) < (1-σ*L)*D := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (1-av F w))
    have hk : (1-A)^2 ≤ (1-av F w)^2 :=
      pow_le_pow_left₀ (by linarith) (sub_le_sub_left huA 1) 2
    calc
      _ ≤ clipFactor a * (log F.card - entropy F Q) := hc
      _ ≤ clipFactor a * D := mul_le_mul_of_nonneg_left
        (sub_le_sub_left (output_entropy F P Q ho) _) hf0
      _ < (1-A)^2*(1-σ*L)*D := mul_lt_mul_of_pos_right (hf.trans_lt hcost) hd
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hk (mul_pos hpos hd).le
  refine ⟨huA, Optimum.active_ratio F P _ h0 hP
    (thin_prob F w hF (clip_range F Q t ht ho.prob) hu') (σ*D)
    (mul_nonneg hs hd.le) ?_⟩
  have hl := mul_le_mul_of_nonneg_left (hlt.le.trans hL) (mul_nonneg hs hd.le)
  unfold D at hg hl ⊢
  linarith only [hg,hl]

end FranklPoint
#print axioms FranklPoint.Optimum.active_ratio
#print axioms FranklPoint.Optimum.clip_active
