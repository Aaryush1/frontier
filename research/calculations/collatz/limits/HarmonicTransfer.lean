import PhaseVariation
import ChangeBase

/-!
# Transfer to the scale obtained by stopping after t odd departures
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {M Q m t a : ℕ} {f : ℕ → ℝ} {K C : ℝ} {p : Law}

def shifted (f : ℕ → ℝ) (t m w : ℕ) :=
  H f (3^t * 2^m) (3^t * 2^(m+w))

lemma sum_three (f : ℕ → ℝ) (t : ℕ) :
    ∑ z : R3 t, f z.val = ∑ i ∈ range (3^t), f i := by
  exact sum_bij' (fun z _ ↦ z.val) (fun i _ ↦ (i : R3 t))
    (fun z _ ↦ mem_range.mpr z.val_lt) (fun _ _ ↦ mem_univ _)
    (fun z _ ↦ ZMod.natCast_zmod_val z)
    (fun i hi ↦ ZMod.val_natCast_of_lt (mem_range.mp hi)) (fun _ _ ↦ rfl)

lemma Test.ungroup (hf : Test M f) (t m w : ℕ) :
    |(∑ v, sums f w t v m) - 3^t * shifted f t m w| ≤ (3:ℝ)^t * (1/(2:ℝ)^m) := by
  unfold sums phase J shifted
  rw [sum_three (fun a ↦ H (fun i ↦ f (3^t*i+a)) (2^m) (2^(m+w))) t]
  have h := H_digits (f:=f) (fun i ↦ ⟨hf.lo i,hf.hi i⟩)
    (3^t) (Nat.two_pow_pos m) (two_shift m w)
  push_cast at h
  exact h

lemma Test.flatten (hf : Test M f) (hc : 0 ≤ C) (c : Coherent p)
    (mix : Mixing p C) (hk : 1 ≤ K) (g : GapBound K)
    (hq : 0 < Q) (hm : M ≤ 2^(a+Q^4)) (hl : a+4*Q^4 ≤ m) (t : ℕ) :
    |landing p t (fun v ↦ sums f (Q^3) t v m) - shifted f t m (Q^3)| ≤
    2 * (C/↑(Q^2:ℕ)) * ↑(Q^3:ℕ) + ↑(Q^3:ℕ)*(3*K/Q) + 1/(2:ℝ)^m := by
  have hv := hf.variation hk g hq hm hl t (Q^3)
  have h0 (v : R3 t) : |sums f (Q^3) t v m| ≤ (↑(Q^3:ℕ) : ℝ) := by
    have h := J_size (f:=fun i ↦ f (phase v i)) (fun _ ↦ ⟨hf.lo _,hf.hi _⟩) m (Q^3)
    rw [abs_of_nonneg (show 0 ≤ sums f (Q^3) t v m from h.1)]
    exact h.2
  have h1 := c.smooth_at mix hc hv (by positivity) h0 (by positivity)
  have h2 := hf.ungroup t m (Q^3)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 3^t)
  rw [←abs_of_pos (by positivity : (0:ℝ) < 3^t),←abs_mul,mul_sub,abs_of_pos
    (by positivity : (0:ℝ) < 3^t),mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

theorem Test.harmonic_transfer (hf : Test M f) (hc : 0 ≤ C) (c : Coherent p)
    (mix : Mixing p C) (hk : 1 ≤ K) (g : GapBound K)
    (hq : 0 < Q) (hM : M ≤ 2^(a+Q^4)) (hm : a+8*Q^4 ≤ m) (ht : t ≤ Q^4) :
    |J f m (Q^3) - shifted f t (m-2*t) (Q^3)| ≤ (6+2*C+3*K)*(Q:ℝ)^2 := by
  have h := hf.after_base c hq hM hm ht
  have h1 := hf.flatten hc c mix hk g hq hM (show a+4*Q^4 ≤ m-2*t by omega) t
  refine ((abs_sub_le _ _ _).trans (add_le_add h h1)).trans ?_
  push_cast
  have h2 : 1/(2:ℝ)^(m-2*t) ≤ 1 := (div_le_one (by positivity)).mpr
    (one_le_pow₀ (by norm_num))
  have h3 : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have h4 : (Q:ℝ) ≤ (Q:ℝ)^2 := by nlinarith
  have e : 2*(C/(Q:ℝ)^2)*Q^3 + (Q:ℝ)^3*(3*K/Q) = 2*C*Q + 3*K*Q^2 := by
    field_simp
  rw [e]
  linarith [mul_le_mul_of_nonneg_left h4 hc]

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.Test.harmonic_transfer
