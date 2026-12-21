import MarginBound

/-!
# Uniform frequency correction at the full limiting coefficient

Write L = log m. Choosing the clipping parameter
t = 1 + ((1−c)/c)L + 2 log(2 L) allows the extra empty-row mixture
to cancel the entire unknown entropy deficit. The surplus between
log t and log L covers the second term in t−1 already for L ≥ 100.
-/

open Real Finset FranklEntropy
namespace FranklPoint

noncomputable def marginSpeed :=
  0.4005*(liftProb 0.4005-0.4005)/(1-0.4005)

private theorem log_control {L : ℝ} (hl : 100 ≤ L) :
    let r := (1-0.4005)/0.4005
    let X := r*L + 2*log (2*L)
    0 < X ∧ 7*log (2*L) < X ∧ 1+X ≤ 2*L ∧
    X*(marginSpeed * log L / L) < log (1+X)*(liftProb 0.4005-0.4005) := by
  have hL : 0 < L := by linarith
  have h2 : 0 < 2*L := by positivity
  have hh := log_pos (by linarith : 1 < L)
  have hh' := log_pos (by linarith : 1 < 2*L)
  have hroot := sqrt_pos.mpr hL
  have hs : 10 ≤ √L := by nlinarith [sq_sqrt hL.le]
  have hv := log_le_sub_one_of_pos (div_pos hroot (by norm_num : (0:ℝ) < 10))
  rw [log_div hroot.ne' (by norm_num),log_ten_eq,log_sqrt hL.le] at hv
  have hu : log L ≤ 0.47*√L := by linarith [log_two_lt_d9,log_five_lt_d9]
  have hu' : log (2*L) ≤ 0.54*√L := by
    rw [log_mul (by norm_num) hL.ne']
    linarith [log_two_lt_d9]
  have hrate : log (2*L)*log L ≤ 0.2538*L := by
    have h := mul_le_mul hu' hu hh.le (by positivity)
    linarith only [h,sq_sqrt hL.le]
  have hroot' : √L ≤ L/10 := by nlinarith [sq_sqrt hL.le]
  let r : ℝ := (1-0.4005)/0.4005
  let X := r*L + 2*log (2*L)
  refine ⟨?_,?_,?_,?_⟩
  · linarith
  · linarith
  · linarith
  have hm : (2*3/5:ℝ)^2 * L ≤ 1+X := by unfold X r; linarith
  have hl' := log_le_log (by positivity) hm
  rw [log_mul (by positivity) hL.ne',log_pow,log_div (by norm_num) (by norm_num),
    log_mul (by norm_num) (by norm_num)] at hl'
  have hgap : log L+0.36 ≤ log (1+X) := by
    norm_num at hl'
    linarith [log_two_gt_d9,log_three_gt_d9,log_five_lt_d9]
  change X*(marginSpeed * log L / L) < _
  rw [← mul_div_assoc, div_lt_iff₀ hL]
  have hmul := mul_le_mul_of_nonneg_right hgap hL.le
  unfold X r at hmul ⊢
  unfold marginSpeed liftProb
  linarith only [hmul,hrate,hL]

private theorem margin_condition {M : ℝ} (hm : 100 ≤ log M) :
    let L := log M
    let d := 0.4005 + marginSpeed * log L / L
    4005/10000 ≤ d ∧ ∃ t A σ : ℝ, 1 < t ∧ log t ≤ A*(t-1) ∧ A ≤ 0.3585 ∧
      0 ≤ σ ∧ clipFactor A < (1-A)^2*(1-σ*L) ∧
      (t-1)*(1-A)*0.4005*σ = 1-0.4005 ∧
      (t-1)*(d-0.4005) < log t*(liftProb 0.4005-0.4005) := by
  let L := log M
  let r : ℝ := (1-0.4005)/0.4005
  let X := r*L + 2*log (2*L)
  let A := log (2*L)/X
  let σ := (1-0.4005)/(X*(1-A)*0.4005)
  have hL : 100 ≤ L := hm
  have hL0 : 0 < L := by linarith
  obtain ⟨hX,hX',hu,hgap⟩ := log_control hL
  change 0 < X at hX
  have ha : 0 < A := div_pos (log_pos (by linarith)) hX
  have ha' : 7*A < 1 := by
    unfold A
    rw [← mul_div_assoc, div_lt_iff₀ hX,one_mul]
    exact hX'
  have hap : 0 < 1-A := by linarith
  have he : (1-A)*σ*L = 1-2*A := by
    have h : (1-A)*σ*L = r*L/X := by unfold σ r; field_simp
    rw [h]
    unfold A
    field_simp
    unfold X
    ring_nf
  have hd0 : 0 < marginSpeed * log L / L := by
    exact div_pos (mul_pos (by norm_num [marginSpeed,liftProb]) (log_pos (by linarith))) hL0
  refine ⟨?_,1+X,A,σ,?_,?_,by linarith,?_,?_,?_,?_⟩
  · change 4005/10000 ≤ 0.4005 + marginSpeed * log L / L
    linarith
  · linarith
  · rw [add_sub_cancel_left,show A*X = log (2*L) from div_mul_cancel₀ _ hX.ne']
    exact log_le_log (by positivity) hu
  · exact div_nonneg (by norm_num) (by positivity)
  · have hfac : (1-A)^2*(1-σ*L) = A*(1-A) := by
      linarith only [congrArg (fun z => (1-A)*z) he]
    change clipFactor A < (1-A)^2*(1-σ*L)
    rw [hfac]
    unfold clipFactor
    linarith only [mul_pos ha (sub_pos.mpr ha')]
  · rw [add_sub_cancel_left]
    exact mul_div_cancel₀ _ (by positivity)
  · rw [add_sub_cancel_left,add_sub_cancel_left]
    exact hgap

theorem margin_rate {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (huc : IsUnionClosed F) (hne : HasNonemptySet F)
    (hm : 100 ≤ log (insert ∅ F).card) :
    ∃ i, 0.4005 + marginSpeed * log (log (insert ∅ F).card) / log (insert ∅ F).card <
      elementFreq F i := by
  obtain ⟨hd,t,A,σ,ht,ha,hA,hs,hcost,hcap,hgap⟩ := margin_condition hm
  apply lift_frequency F huc hne le_rfl
  intro n G hu hn h0 hg
  by_contra! hno
  have hh := margin_bound G hu hn h0 hd hg hno ht ha hA hs le_rfl hcost hcap.le
  rw [hcap, sub_self,zero_mul] at hh
  exact hgap.not_ge (sub_nonpos.mp hh)

end FranklPoint
#print axioms FranklPoint.margin_rate
