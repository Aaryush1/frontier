import MarginBound

/-!
# Finite rational certificates for the entropy margin estimate

Use a parameter t = 2^i 3^j 5^h and two tangent bounds for log x.
For each numerical conclusion all final comparisons are rational.
-/
open Real Finset FranklEntropy
namespace FranklPoint

theorem log_scale_margin (i j h : ℕ) :
    scaleLo i j h ≤ log (scale i j h) ∧ log (scale i j h) ≤ scaleHi i j h := by
  unfold scale scaleLo scaleHi
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow]
  constructor
  · exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity))
      (mul_le_mul_of_nonneg_left (by linarith [log_three_gt_d9]) (by positivity)))
      (mul_le_mul_of_nonneg_left (by linarith [log_five_gt_d9]) (by positivity))
  · exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (by positivity))
      (mul_le_mul_of_nonneg_left (by linarith [log_three_lt_d9]) (by positivity)))
      (mul_le_mul_of_nonneg_left (by linarith [log_five_lt_d9]) (by positivity))


private theorem log_upper {x : ℝ} (hx : 0 < x) (k : ℕ) :
    log x ≤ k*0.69314719 + x/2^k - 1 := by
  have hk : 0 < (2:ℝ)^k := by positivity
  have hg := log_le_sub_one_of_pos (div_pos hx hk)
  rw [log_div hx.ne' hk.ne',log_pow] at hg
  have hb : log 2 ≤ 0.69314719 := by linarith [log_two_lt_d9]
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) k)]

def margin_test (d M : ℝ) (i j h k n : ℕ) : Prop :=
  let t := scale i j h
  let A := scaleHi i j h / (t-1)
  let L := n * 0.69314719 + M / 2^n - 1
  let σ := 0.999*(1-clipFactor A/(1-A)^2)/L
  let a := 4005/10000 / d
  let U := k * 0.69314719 + peak M a / 2^k - 1
  let b := (t-1)*(1-A)*0.4005*σ
  1 < t ∧ A ≤ 0.3585 ∧ 0 ≤ σ ∧ clipFactor A < (1-A)^2*(1-σ*L) ∧ b ≤ 1-0.4005 ∧
  (1-0.4005-b)*((a-a/M)*(a-1) + (1-a+a/M)*U) <
    scaleLo i j h * (liftProb 0.4005-0.4005) - (t-1)*(d-0.4005)

theorem margin_frequency {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (huc : IsUnionClosed F) (hne : HasNonemptySet F) {d M : ℝ} (hd : 4005/10000 ≤ d)
    (hM : ((insert ∅ F).card : ℝ) ≤ M) (i j h k n : ℕ) (htest : margin_test d M i j h k n) :
    ∃ x, d < elementFreq F x := by
  let t := scale i j h
  let A := scaleHi i j h / (t-1)
  let L := n * 0.69314719 + M / 2^n - 1
  let σ := 0.999*(1-clipFactor A/(1-A)^2)/L
  let a := 4005/10000 / d
  obtain ⟨ht,hA,hs,hcost,hcap,hfinal⟩ := htest
  obtain ⟨hlo,hhi⟩ := log_scale_margin i j h
  have ha : log t ≤ A*(t-1) := by
    rw [show A*(t-1) = scaleHi i j h from div_mul_cancel₀ _ (sub_pos.mpr ht).ne']
    exact hhi
  have hM' : 1 ≤ M := le_trans (by
    exact_mod_cast card_pos.mpr (show (insert ∅ F).Nonempty from ⟨∅,mem_insert_self _ _⟩)) hM
  have hm : 0 < M := by linarith
  have hd0 : 0 < d := by linarith
  have ha0 : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := (div_le_one hd0).mpr hd
  have hv := mul_le_mul_of_nonneg_left
    (loss_upper hM' ha0 ha1 (log_upper (peak_pos hm ha0 ha1) k)) (sub_nonneg.mpr hcap)
  have hl := sub_le_sub_right (mul_le_mul_of_nonneg_right hlo
    (by norm_num [liftProb] : 0 ≤ liftProb 0.4005-0.4005)) ((t-1)*(d-0.4005))
  apply lift_frequency F huc hne hM
  intro m G hu hn h0 hg
  by_contra! hno
  exact ((hv.trans_lt hfinal).trans_le hl).not_ge
    (margin_bound G hu hn h0 hd hg hno ht ha hA hs (log_upper hm n) hcost hcap)

end FranklPoint
#print axioms FranklPoint.margin_frequency
