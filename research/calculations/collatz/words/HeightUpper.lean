import HeightNormal
import PolynomialBound

/-!
# Uniform height loss for the original sum

The offset monomial contributes the same weight difference on both
sides of the polynomial bound and cancels.
-/

namespace Vocabulary.LargeHeight

theorem upper_bound {q H L : ℕ} (h : LargeHeight q H L) (g : Scale BoundaryField)
    (hmem : ∀ x, Moderate h.N x → x ∈ g.ring) {T : ℝ}
    (hb : ∀ v i, integral (h.c i) ≠ 0 → g.rate v (integral (h.c i)) ≤ allowance H v)
    (ht : ∀ i, g.rate 0 (movingPower (h.a i) (h.b i)) -
      g.rate 1 (movingPower (h.a i) (h.b i)) ≤ T) :
    g.rate 0 h.total - g.rate 1 h.total ≤ T + (q+1:ℝ)^2 * H := by
  obtain ⟨s,φ,w,e,δ,inst,u,F,U,hδ,hn,hu,hrate,hshape,heval⟩ := h.normalized g hmem hb ht
  have hX := h.total_mem g hmem
  have hp := polynomial_bound U (Nat.cast_nonneg H) hu hn hrate hshape heval
    (mul_ne_zero (U.nz e) h.total_ne)
  rw [g.mul _ _ (U.mem e) _ hX (U.nz e) h.total_ne,
    g.mul _ _ (U.mem e) _ hX (U.nz e) h.total_ne,U.rates,U.rates] at hp
  have hcard : (Fintype.card δ + 1:ℝ) ≤ (q+1:ℝ) := by
    exact_mod_cast Nat.add_le_add_right hδ 1
  have hs : (Fintype.card δ + 1:ℝ)^2 * H ≤ (q+1:ℝ)^2 * H :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      hcard _) (by positivity)
  linarith only [hp,hs]

end Vocabulary.LargeHeight
