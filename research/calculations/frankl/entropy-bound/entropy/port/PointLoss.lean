import Dilution

/-!
# Exact entropy loss under dilution

The relative entropy between the diluted and uniform distributions increases
with family size and decreases with the mass assigned to the uniform component.
Only the elementary tangent inequality for the logarithm is required.
-/
open Real Finset FranklEntropy
namespace FranklPoint

def peak (m a : ℝ) := a + m*(1-a)
noncomputable def loss (m a : ℝ) :=
  (a-a/m)*log a + (1-a+a/m)*log (peak m a)

theorem peak_pos {m a : ℝ} (hm : 0 < m) (ha : 0 < a) (ha1 : a ≤ 1) : 0 < peak m a := by
  unfold peak
  exact add_pos_of_pos_of_nonneg ha (mul_nonneg hm.le (by linarith))

private theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x*(log y - log x) ≤ y-x := by
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne', mul_sub x (y / x), mul_div_cancel₀ _ hx.ne', mul_one] at hl
  exact hl

private theorem peak_tangent {m a b : ℝ} (hm : 0 < m) (hp : 0 < peak m a) (hq : 0 < peak m b) :
    (1-a+a/m)*(log (peak m b) - log (peak m a)) ≤ (1-b+b/m)-(1-a+a/m) := by
  apply le_of_mul_le_mul_left _ hm
  rw [← mul_assoc, mul_sub m (1-b+b/m), show m*(1-a+a/m) = peak m a by unfold peak; field_simp; ring,
      show m*(1-b+b/m) = peak m b by unfold peak; field_simp; ring]
  exact log_tangent hp hq

theorem loss_antitone {m a b : ℝ} (hm : 1 ≤ m) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    loss m b ≤ loss m a := by
  have hm0 : 0 < m := by linarith
  have hb0 := ha.trans_le hab
  have hp := peak_pos hm0 ha (hab.trans hb)
  have hq := peak_pos hm0 hb0 hb
  have h1 := peak_tangent hm0 hp hq
  have hu : 0 ≤ 1-1/m := sub_nonneg.mpr ((div_le_one hm0).mpr hm)
  have h2 := mul_le_mul_of_nonneg_left (log_tangent ha hb0) hu
  have hl : log b ≤ log (peak m b) :=
    log_le_log hb0 (le_add_of_nonneg_right (mul_nonneg hm0.le (sub_nonneg.mpr hb)))
  have h3 := mul_le_mul_of_nonneg_left hl (mul_nonneg (sub_nonneg.mpr hab) hu)
  unfold loss
  simp only [div_eq_mul_inv] at h1 h2 h3 ⊢
  linarith only [h1,h2,h3]

theorem loss_mono {m M a : ℝ} (hm : 0 < m) (hM : m ≤ M) (ha : 0 < a) (ha1 : a ≤ 1) :
    loss m a ≤ loss M a := by
  have hM0 := hm.trans_le hM
  have hp := peak_pos hm ha ha1
  have hq := peak_pos hM0 ha ha1
  have hu : 0 ≤ 1/m-1/M := sub_nonneg.mpr (one_div_le_one_div_of_le hm hM)
  have h1 := mul_le_mul_of_nonneg_left (log_tangent ha hp) hu
  have h2 := div_le_div_of_nonneg_right (log_tangent hq hp) hM0.le
  have hh : (1/m-1/M)*(peak m a-a) + (peak m a-peak M a)/M = 0 := by
    unfold peak
    field_simp
    ring
  have he : peak M a / M = 1-a+a/M := by
    unfold peak
    field_simp
    ring
  rw [mul_comm (peak M a), mul_div_assoc, he] at h2
  unfold loss
  simp only [div_eq_mul_inv] at h1 h2 hh ⊢
  linarith only [h1,h2,hh]

theorem loss_upper {m a L : ℝ} (hm : 1 ≤ m) (ha : 0 < a) (ha1 : a ≤ 1)
    (hl : log (peak m a) ≤ L) : loss m a ≤ (a-a/m)*(a-1) + (1-a+a/m)*L := by
  have hm0 : 0 < m := by linarith
  have hu : 0 ≤ a-a/m :=
    sub_nonneg.mpr ((div_le_iff₀ hm0).mpr (le_mul_of_one_le_right ha.le hm))
  exact add_le_add (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ha) hu)
    (mul_le_mul_of_nonneg_left hl (add_nonneg (sub_nonneg.mpr ha1) (div_pos ha hm0).le))

theorem dilute_loss {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (a : ℝ) (h0 : ∅ ∈ F) (ha : 0 < a) (ha1 : a ≤ 1) :
    log F.card - entropy F (dilute F a) = loss F.card a := by
  have hm : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr (show F.Nonempty from ⟨∅, h0⟩)
  have hp := peak_pos hm ha ha1
  have he : dilute F a ∅ = peak F.card a / F.card := by
    simp only [dilute, if_true, peak]
    field_simp
  rw [dilute_exact F a h0 ha ha1, he, log_div hp.ne' hm.ne']
  unfold loss peak
  field_simp
  ring

end FranklPoint
#print axioms FranklPoint.dilute_loss
#print axioms FranklPoint.loss_mono
#print axioms FranklPoint.loss_antitone
