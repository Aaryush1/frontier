import ResidueBlocks

/-!
# Smoothing a landing distribution using variations inside each ternary block
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {j n D : ℕ} {C w δ ε : ℝ} {f : R3 j → ℝ} {p : Law}

lemma landing_sum {α : Type} [Fintype α] (p : Law) (j : ℕ) (g : α → R3 j → ℝ) :
    ∑ a, landing p j (g a) = landing p j (fun z ↦ ∑ a, g a z) := by
  cases j with
  | zero => rfl
  | succ k =>
    simp only [landing,expectation,mul_sum]
    rw [sum_comm]

lemma Coherent.close (c : Coherent p) {a : ℝ} (h : ∀ v, |f v - a| ≤ δ) :
    |landing p j f - a| ≤ δ := by
  cases j with
  | zero => exact h 0
  | succ k =>
    have h₁ := c.mono (j:=k) (g:=fun _ ↦ a-δ) (h:=fun z ↦ f (grow z))
      (fun z ↦ by linarith [(abs_le.mp (h (grow z))).1])
    have h₂ := c.mono (j:=k) (h:=fun _ ↦ a+δ) (g:=fun z ↦ f (grow z))
      (fun z ↦ by linarith [(abs_le.mp (h (grow z))).2])
    rw [c.const] at h₁ h₂
    rw [landing]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma sum_difference {g : R3 j → ℝ} {a : ℝ} (h : ∀ z, |g z - a| ≤ ε) :
    |∑ z, g z - 3^j * a| ≤ 3^j * ε := by
  have e (x : ℝ) : ∑ _ : R3 j, x = 3^j*x := by
    rw [sum_const,card_univ,nsmul_eq_mul,card_three]
  rw [←e a,←e ε,←sum_sub_distrib]
  exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun z _ ↦ h z))

lemma Coherent.smooth (c : Coherent p) (hv : LocalVariation D δ f)
    (hd : D ∣ 3^j)
    (hshift : ∀ a : R3 j, |landing p j (fun v ↦ f (nearby D v a)) - landing p j f| ≤ ε) :
    |3^j * landing p j f - ∑ v, f v| ≤ 3^j * (ε + δ) := by
  have h1 := sum_difference hshift
  rw [landing_sum p j (fun a v ↦ f (nearby D v a)),abs_sub_comm] at h1
  have h2 := c.close (hv.total hd)
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

lemma Coherent.small_level (c : Coherent p) (hv : LocalVariation D δ f)
    (hd : 3^j ≤ D) :
    |3^j * landing p j f - ∑ v, f v| ≤ 3^j * δ := by
  rw [abs_sub_comm]
  apply sum_difference
  intro z
  rw [abs_sub_comm]
  apply c.close
  intro v
  have hv₁ := v.val_lt
  have hv₂ := z.val_lt
  exact hv v z (by omega) (by omega)

theorem Coherent.smooth_at (c : Coherent p) (hm : Mixing p C) (hc : 0 ≤ C)
    (hv : LocalVariation (3^(n+1)) δ f)
    (hw : 0 ≤ w) (hf : ∀ z, |f z| ≤ w) (hn : 0 < n) :
    |3^j * landing p j f - ∑ v, f v| ≤ 3^j * (2 * (C/n) * w + δ) := by
  rcases le_total j (n+1) with h|h
  · apply (c.small_level hv (Nat.pow_le_pow_right (by decide) h)).trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  exact c.smooth hv (pow_dvd_pow _ h)
    (fun a ↦ hm.landing_shift hn (by omega) f hw hf (a.val / 3^(n+1)))

end
end CollatzVisits.Transfer
