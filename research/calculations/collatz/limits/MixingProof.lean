import SyracuseLaw
import HarmonicWindows
import TaoCollatz.Sec6.MixingFromDecay

/-!
# Unconditional harmonic comparison using Tao's fine-scale mixing theorem

The external input to this file is the formalization by Trevor Morris of
Proposition 1.14 in Tao (2019). Only decay of order 1/s is used.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open TaoCollatz

lemma lift_constant (s n : ℕ) (h : s ≤ n) (z : R3 n) (k : ℕ) :
    syracLift s n h (z + ((3^s*k : ℕ) : R3 n)) = syracLift s n h z := by
  have e : ((3^s*k:ℕ) : R3 s) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (dvd_mul_right _ _)
  unfold syracLift
  rw [map_add,map_natCast,e,add_zero]

theorem mixing_mu : ∃ C : ℝ, 0 ≤ C ∧ Mixing mu C := by
  obtain ⟨C,hc,h⟩ := fine_scale_mixing 1 (by norm_num)
  refine ⟨C,hc.le,fun n s hsn hs ↦ ⟨syracLift s n hsn,lift_constant s n hsn,?_⟩⟩
  have he := h n s hsn hs
  rw [osc_syracZ_eq_l1_lift,Real.rpow_neg (by positivity),Real.rpow_one,←div_eq_mul_inv] at he
  exact he

theorem harmonic_windows : ∃ D : ℝ, 1 ≤ D ∧ WindowBound D := by
  obtain ⟨C,hc,hm⟩ := mixing_mu
  exact window_constant coherent_mu hm hc

end
end CollatzVisits.Transfer

#print axioms TaoCollatz.fine_scale_mixing
#print axioms CollatzVisits.Transfer.mixing_mu
#print axioms CollatzVisits.Transfer.harmonic_windows
