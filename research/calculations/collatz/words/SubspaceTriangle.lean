import TriangleLower
import TriangleRates

/-!
# A three-basis inequality for rational germs of exponential growth

The three ordered bases span the same rational subspace of the germ field.
We charge each basis only at its own place. The sum of the resulting
upper exponential rates is nonnegative.
-/

namespace Vocabulary
open Filter Triangle

theorem subspace_triangle {ι : Type} [Fintype ι]
    (N : ℕ → ℕ) (hN : Tendsto N (hyperfilter ℕ : Filter ℕ) atTop)
    (x : Fin 3 → ι → ℕ → ℤ) (B : Fin 3 → ι → ℝ) (R : ℕ)
    (hR : ∀ v i, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), (x v i n).natAbs ≤ 2^(R*N n))
    (hli : ∀ v, LinearIndependent ℚ
      (fun i => (↑(fun n => (x v i n:ℚ)) : Filter.Germ (hyperfilter ℕ : Filter ℕ) ℚ)))
    (hsp : ∀ v, Submodule.span ℚ (Set.range
        (fun i => (↑(fun n => (x v i n:ℚ)) : Filter.Germ (hyperfilter ℕ : Filter ℕ) ℚ))) =
      Submodule.span ℚ (Set.range
        (fun i => (↑(fun n => (x 0 i n:ℚ)) : Filter.Germ (hyperfilter ℕ : Filter ℕ) ℚ))))
    (hr : ∀ v i, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      localMag v (x v i n : ℚ) ≤ (2:ℝ)^((B v i+δ)*(N n : ℝ))) :
    0 ≤ ∑ v, ∑ i, B v i := by
  rcases isEmpty_or_nonempty ι with h|h
  · simp
  have hi : LinearIndependent ℚ (col (x 0)) := hli 0
  obtain ⟨L,hL,he⟩ := simultaneous x hli hsp
  apply rates_nonneg (K:=3*(Fintype.card ι : ℝ)) (by positivity) R N hN
  intro ε hε
  obtain ⟨c,hc,hs⟩ := subspace_lower _ hi L hL hε
  refine ⟨c,hc,?_⟩
  have hb : ∀ᶠ n in U, ∀ i, (x 0 i n).natAbs ≤ 2^(R*N n) :=
    eventually_all.mpr (hR 0)
  filter_upwards [hs,he,hb,row_ne_zero hi,prod_rates B x N hr hε] with n hs' he' hb' hn hu
  have hcap := height_cap hn hb'
  have hv := Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one
    (Height.one_le_mulHeight _)) hcap (neg_nonpos.mpr hε.le)
  simp_rw [he'] at hs'
  exact (mul_le_mul_of_nonneg_left hv hc.le).trans (hs'.trans hu)

end Vocabulary
