import Output

/-!
# Entropy loss controls the square-root density

The entropy of the mean output is at least the input entropy. For any
law on F, relative entropy from uniform controls the squared distance
between square roots, including at zero weights.
-/
open Real Finset FranklEntropy
namespace FranklPoint

theorem output_entropy {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (P Q : Finset α → ℝ) (ho : Output F P Q) :
    entropy F P ≤ entropy F Q := by
  have hF : F.Nonempty := by
    by_contra! he
    have hh := ho.prob.2
    simp [he] at hh
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  by_contra! h
  let δ := (entropy F P - entropy F Q) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr h)
  let g (x) := Q x + δ/F.card
  have hg (x) (hx : x ∈ F) : 0 < g x :=
    add_pos_of_nonneg_of_pos (ho.prob.1 x hx) (div_pos hδ hm)
  have hs : (∑ x ∈ F, g x) = 1 + δ := by
    unfold g
    rw [sum_add_distrib,ho.prob.2,sum_const,nsmul_eq_mul,mul_div_cancel₀ _ hm.ne']
  have hl (x) (hx : x ∈ F) : -entTerm (Q x) ≤ Q x * log (g x) := by
    by_cases hz : Q x = 0
    · simp [hz,entTerm_zero]
    have hp := lt_of_le_of_ne (ho.prob.1 x hx) (Ne.symm hz)
    rw [entTerm_eq_of_pos hp,neg_mul,neg_neg]
    exact mul_le_mul_of_nonneg_left (log_le_log hp (le_add_of_nonneg_right (div_pos hδ hm).le)) hp.le
  have he := sum_le_sum hl
  rw [sum_neg_distrib] at he
  have hh := ho.cost g hg
  rw [hs] at hh
  have ht := log_le_sub_one_of_pos (by linarith : 0 < 1+δ)
  unfold δ entropy at *
  linarith only [h,he,hh,ht]

variable {α : Type*} (F : Finset α) (P : α → ℝ)

noncomputable def density (x : α) := P x * (F.card : ℝ)

private theorem scalar_hellinger (x : ℝ) (hx : 0 ≤ x) :
    (√x-1)^2 ≤ x*log x-x+1 := by
  by_cases hz : x = 0
  · simp [hz]
  have hx0 := lt_of_le_of_ne hx (Ne.symm hz)
  have hs := sqrt_pos.mpr hx0
  have hl := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv,log_sqrt hx] at hl
  have h := mul_le_mul_of_nonneg_left hl hx
  have he : x * (√x)⁻¹ = √x := by
    field_simp
    exact (sq_sqrt hx).symm
  rw [mul_sub, he] at h
  linarith [sq_sqrt hx]

theorem hellinger_sum (hF : F.Nonempty) (hp : IsProbDist F P) :
    (∑ x ∈ F, (√(density F P x)-1)^2) ≤
      F.card * (log F.card - entropy F P) := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have hh (x) (hx : x ∈ F) :
      (√(density F P x)-1)^2 ≤
        F.card * (P x * log F.card - entTerm (P x) - P x) + 1 := by
    apply (scalar_hellinger _ (mul_nonneg (hp.1 x hx) hm.le)).trans_eq
    by_cases hz : P x = 0
    · simp [hz,entTerm_zero]
    rw [log_mul hz hm.ne', entTerm_eq_of_pos (lt_of_le_of_ne (hp.1 x hx) (Ne.symm hz))]
    ring
  have h := sum_le_sum hh
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_sub_distrib, ← sum_mul, hp.2,
      one_mul, sum_const,nsmul_eq_mul,mul_one] at h
  unfold entropy
  linarith only [h]

theorem uniform_of_entropy (hF : F.Nonempty) (hp : IsProbDist F P)
    (h : log F.card ≤ entropy F P) :
    ∀ x ∈ F, P x = (F.card:ℝ)⁻¹ := by
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  intro x hx
  have he := (single_le_sum (f := fun y => (√(density F P y)-1)^2)
    (fun _ _ => sq_nonneg _) hx).trans (hellinger_sum F P hF hp)
  have h0 : √(density F P x)-1 = 0 := by
    apply sq_eq_zero_iff.mp
    exact le_antisymm (he.trans (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr h)))
      (sq_nonneg _)
  have ht := sq_sqrt (show 0 ≤ density F P x from mul_nonneg (hp.1 x hx) hm.le)
  rw [sub_eq_zero.mp h0,one_pow] at ht
  unfold density at ht
  field_simp
  exact ht.symm

end FranklPoint
#print axioms FranklPoint.output_entropy
#print axioms FranklPoint.hellinger_sum
#print axioms FranklPoint.uniform_of_entropy
