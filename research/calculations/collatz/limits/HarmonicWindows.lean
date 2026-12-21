import DyadicRounding

/-!
# Comparing dyadic windows throughout a fixed range of logarithmic scales
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {M Q a m k : ℕ} {f : ℕ → ℝ} {K C : ℝ} {p : Law}

def WindowBound (D : ℝ) : Prop :=
  ∀ (Q M a : ℕ), 2 ≤ Q → M ≤ 2^(a+Q^4) → ∀ f, Test M f →
    ∀ m k, a+8*Q^4 ≤ k → k ≤ m → m ≤ k+160*Q^4 →
    |J f m (Q^3) - J f k (Q^3)| ≤ D * (Q:ℝ)^2

lemma Test.window_short (hf : Test M f) (hc : 0 ≤ C) (c : Coherent p)
    (mix : Mixing p C) (hk : 1 ≤ K) (g : GapBound K)
    (hq : 2 ≤ Q) (hM : M ≤ 2^(a+Q^4)) (hm : a+8*Q^4 ≤ k) (hkm : k ≤ m)
    (hd : m ≤ k+Q^4/4) :
    |J f m (Q^3) - J f k (Q^3)| ≤ (7+2*C+3*K)*(Q:ℝ)^2 := by
  obtain ⟨t,ht,ht₁,ht₂⟩ := choose_odds (m-k)
  have h₁ := hf.harmonic_transfer hc c mix hk g (by omega : 0 < Q)
    hM (show a+8*Q^4 ≤ m by omega) (show t ≤ Q^4 by omega)
  obtain ⟨lo,hi⟩ := scaled_dyadic hkm (show 2*t ≤ m by omega) ht₁ ht₂
  have h₂ := hf.round_shift (Q^3) lo hi
  have q : (2:ℝ) ≤ Q := by exact_mod_cast hq
  apply ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)).trans
  nlinarith

lemma increments {v : ℕ → ℝ} {B b s r : ℕ} {δ : ℝ}
    (h : ∀ i j, B ≤ i → i ≤ j → j ≤ i+s → |v j - v i| ≤ δ)
    (hb : B ≤ b) (k : ℕ) (h₁ : b ≤ r) (h₂ : r ≤ b+k*s) :
    |v r - v b| ≤ k*δ := by
  induction k generalizing r with
  | zero =>
    have hr : r = b := by simpa using h₂.antisymm (by simpa using h₁)
    simp [hr]
  | succ k ih =>
    let j := min r (b+k*s)
    rw [Nat.succ_mul] at h₂
    have l : b ≤ j := le_min h₁ (Nat.le_add_right _ _)
    have hl : r ≤ j+s := by unfold j;omega
    have d := h j r (hb.trans l) (min_le_left _ _) hl
    have d' := ih l (min_le_right _ _)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add d d')

theorem window_constant (c : Coherent p) (mix : Mixing p C) (hc : 0 ≤ C) :
    ∃ D : ℝ, 1 ≤ D ∧ WindowBound D := by
  obtain ⟨K,hk,g⟩ := gap_exists
  refine ⟨1280*(7+2*C+3*K),by linarith,fun Q M a hq hM f hf m k hb hkm hm ↦ ?_⟩
  have le : 16 ≤ Q^4 := by exact Nat.pow_le_pow_left hq 4
  have l : m ≤ k + 1280*(Q^4/4) := by omega
  have h := increments (v:=fun j ↦ J f j (Q^3))
    (δ:=(7+2*C+3*K)*(Q:ℝ)^2)
    (fun i j hi hij h ↦ hf.window_short hc c mix hk g hq hM hi hij h)
    hb 1280 hkm l
  rw [mul_assoc]
  exact_mod_cast h

end
end CollatzVisits.Transfer
