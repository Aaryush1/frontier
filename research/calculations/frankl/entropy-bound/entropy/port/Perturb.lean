import FranklEntropy

/-!
# Small perturbations of the uniform row law

If a test function takes values in [0,1], subtract 0.22 times its
centered value from the density. The entropy cost is at most 0.22²/4
and no event loses more than 0.22/4 in probability.
-/
open Real Finset FranklEntropy
namespace FranklPoint
variable {α : Type*} (F : Finset α) (w : α → ℝ)

noncomputable def av := (∑ x ∈ F, w x)/(F.card : ℝ)
noncomputable def pulse (x : α) : ℝ := 1 + 0.22 * (av F w - w x)
noncomputable def perturb (x : α) : ℝ := pulse F w x / F.card

theorem perturb_pos (hF : F.Nonempty) (hw : ∀ x ∈ F, w x ∈ Set.Icc (0:ℝ) 1) :
    ∀ x ∈ F, 0 < perturb F w x := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have hu : 0 ≤ av F w := div_nonneg (sum_nonneg fun x hx => (hw _ hx).1) hm.le
  intro x hx
  exact div_pos (by unfold pulse; linarith [(hw _ hx).2]) hm

theorem perturb_sum (B : Finset α) :
    (∑ x ∈ B, perturb F w x) = B.card / (F.card : ℝ) +
      0.22 * (av F w * (B.card / (F.card : ℝ)) - (∑ x ∈ B, w x)/F.card) := by
  simp only [perturb, pulse, ← sum_div, sum_add_distrib, ← mul_sum,
    sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

theorem perturb_prob (hF : F.Nonempty) (hw : ∀ x ∈ F, w x ∈ Set.Icc (0:ℝ) 1) :
    IsProbDist F (perturb F w) := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  refine ⟨fun x hx => (perturb_pos F w hF hw _ hx).le, ?_⟩
  rw [perturb_sum, div_self hm.ne']
  unfold av
  ring

theorem perturb_event (hF : F.Nonempty) (hw : ∀ x ∈ F, w x ∈ Set.Icc (0:ℝ) 1)
    (B : Finset α) (hB : B ⊆ F) :
    B.card / (F.card : ℝ) - 0.055 ≤ ∑ x ∈ B, perturb F w x := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have h1 : (∑ x ∈ B, w x)/F.card ≤ av F w := by
    exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hB
      (fun x hx _ => (hw _ hx).1)) hm.le
  have h2 : (∑ x ∈ B, w x)/F.card ≤ B.card/(F.card : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hm.le
    simpa using sum_le_sum (s := B) (g := fun _ => (1:ℝ)) (fun x hx => (hw x (hB hx)).2)
  let f := B.card/(F.card : ℝ)
  have hf : 0 ≤ f := by unfold f; positivity
  have hf1 : f ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast card_le_card hB)
  rw [perturb_sum]
  change f - 0.055 ≤ f + 0.22 * (av F w * f - (∑ x ∈ B, w x)/F.card)
  change _ ≤ f at h2
  linarith only [mul_le_mul_of_nonneg_left h1 hf,
    mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hf1), sq_nonneg (f-1/2)]

theorem perturb_entropy (hF : F.Nonempty) (hw : ∀ x ∈ F, w x ∈ Set.Icc (0:ℝ) 1) :
    log F.card - entropy F (perturb F w) ≤ 0.0121 := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have h1 := perturb_prob F w hF hw
  let u := av F w
  let a := 1 + 0.22*u
  let b := a - 0.22
  have ht (x : α) (hx : x ∈ F) :
      perturb F w x * log F.card - entTerm (perturb F w x) ≤
        perturb F w x * (a+b-1) - a*b/F.card := by
    have hp := perturb_pos F w hF hw x hx
    have he : perturb F w x * F.card = pulse F w x := div_mul_cancel₀ _ hm.ne'
    have hl := log_le_sub_one_of_pos (mul_pos hp hm)
    rw [log_mul hp.ne' hm.ne'] at hl
    have hu : pulse F w x ≤ a := by unfold pulse a u; linarith [(hw x hx).1]
    have hd : b ≤ pulse F w x := by unfold pulse b a u; linarith [(hw x hx).2]
    have hs : perturb F w x * (perturb F w x * F.card - 1) ≤
        perturb F w x * (a+b-1) - a*b/F.card := by
      apply le_of_mul_le_mul_right _ hm
      rw [sub_mul, div_mul_cancel₀ _ hm.ne', mul_right_comm, mul_right_comm _ (a+b-1), he]
      linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hd)]
    rw [entTerm_eq_of_pos hp]
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left hl hp.le]) hs
  have hh := sum_le_sum ht
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, h1.2, one_mul, one_mul,
    sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hm.ne'] at hh
  unfold entropy
  unfold b a at hh
  linarith only [hh, sq_nonneg (u-1/2)]

end FranklPoint
#print axioms FranklPoint.perturb_entropy
#print axioms FranklPoint.perturb_event
