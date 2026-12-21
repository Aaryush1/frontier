import FranklEntropy

/-!
# Dilution of the uniform distribution by the empty set

These entropy estimates require neither union closure nor a finite ground type.
-/
open Real Finset FranklEntropy
namespace FranklPoint
variable {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (a : ℝ)

noncomputable def dilute (x : Finset α) : ℝ :=
  a / F.card + if x = ∅ then 1-a else 0

theorem dilute_pos (h0 : ∅ ∈ F) (ha : 0 < a) (ha1 : a ≤ 1) (x : Finset α) :
    0 < dilute F a x := by
  have hm : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr (show F.Nonempty from ⟨∅, h0⟩)
  unfold dilute
  split <;> linarith [div_pos ha hm]

theorem dilute_prob (h0 : ∅ ∈ F) (ha : 0 < a) (ha1 : a ≤ 1) :
    IsProbDist F (dilute F a) := by
  have hm : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr (show F.Nonempty from ⟨∅, h0⟩)
  refine ⟨fun x _ => (dilute_pos F a h0 ha ha1 x).le, ?_⟩
  simp only [dilute, sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', h0, if_true]
  field_simp
  ring

theorem dilute_mass (i : α) :
    (∑ x ∈ F.filter (i ∈ ·), dilute F a x) = a * elementFreq F i := by
  have h : ∀ x ∈ F.filter (i ∈ ·), dilute F a x = a / F.card := by
    intro x hx
    have hx' : x ≠ ∅ := nonempty_iff_ne_empty.mp ⟨i, (mem_filter.mp hx).2⟩
    simp [dilute, hx']
  rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
  unfold elementFreq
  ring

theorem dilute_basic (h0 : ∅ ∈ F) (ha : 0 < a) (ha1 : a ≤ 1) :
    a * log F.card ≤ entropy F (dilute F a) := by
  have hF : F.Nonempty := ⟨∅, h0⟩
  have hp := dilute_prob F a h0 ha ha1
  have hg := gibbs_variational F _ (dilute F a) (isProbDist_uniform F hF)
    hp.1 (by rw [hp.2]; norm_num) (fun x _ _ => dilute_pos F a h0 ha ha1 x)
  rw [entropy_uniform F hF, hp.2, log_one] at hg
  have hs : ∀ x ∈ F, a * (-((F.card:ℝ)⁻¹ * log (dilute F a x))) ≤ entTerm (dilute F a x) := by
    intro x hx
    have hx0 := dilute_pos F a h0 ha ha1 x
    have hx1 : dilute F a x ≤ 1 := le_trans (single_le_sum hp.1 hx) hp.2.le
    have hle : a * (F.card:ℝ)⁻¹ ≤ dilute F a x := by
      unfold dilute
      rw [div_eq_mul_inv]
      split <;> linarith
    rw [entTerm_eq_of_pos hx0]
    linarith [mul_le_mul_of_nonpos_right hle (log_nonpos hx0.le hx1)]
  have he := sum_le_sum hs
  rw [← mul_sum, sum_neg_distrib] at he
  unfold entropy
  linarith [mul_le_mul_of_nonneg_left hg ha.le]

theorem dilute_exact (h0 : ∅ ∈ F) (ha : 0 < a) (ha1 : a ≤ 1) :
    entropy F (dilute F a) =
      (a-a/F.card) * (log F.card-log a) - dilute F a ∅ * log (dilute F a ∅) := by
  have hF : F.Nonempty := ⟨∅, h0⟩
  have hm : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have he : ∀ x ∈ F.erase ∅, entTerm (dilute F a x) = a/F.card * (log F.card-log a) := by
    intro x hx
    rw [entTerm_eq_of_pos (dilute_pos F a h0 ha ha1 x)]
    simp only [dilute, (mem_erase.mp hx).1, if_false, add_zero, log_div ha.ne' hm.ne']
    ring
  unfold entropy
  rw [← sum_erase_add _ _ h0, sum_congr rfl he, sum_const, nsmul_eq_mul, card_erase_of_mem h0,
    Nat.cast_sub (card_pos.mpr hF), Nat.cast_one, entTerm_eq_of_pos (dilute_pos F a h0 ha ha1 ∅)]
  field_simp
  ring

end FranklPoint
#print axioms FranklPoint.dilute_exact
