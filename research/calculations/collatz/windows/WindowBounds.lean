import WindowSample
/-!
# Eliminate both ends of an incomplete sample

The upper estimate pads the sample to a full number of dyadic blocks.
For the lower bound discard an initial segment and an incomplete final
block. These bounds do not depend on either location or odd step.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Windows
noncomputable section

variable {G : ℕ → ℝ} {f : ℕ → ℕ} {d H : ℕ}

lemma fit (P L : ℕ) (hp : 0 < P) :
    P*(L/P) ≤ L ∧ L < P*(L/P+1) :=
  ⟨Nat.mul_div_le L P,by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div L P
    have := Nat.mod_lt L hp
    omega⟩

lemma sample_upper (hg : statistic G) (hf : f = T ∨ f = collatzStep) (hd : Odd d)
    (hh : 0 < H) (n a L : ℕ) :
    sample G f n a d H L ≤ ((L:ℝ) + 2^(n/2)) * batch (n/2) (seen G) (window H) := by
  obtain ⟨ha,hb⟩ := fit (2^(n/2)) L (by positivity)
  apply (sample_mono hg hh hb.le).trans
  apply (upper_block hg hf hd le_rfl _).trans
  apply mul_le_mul_of_nonneg_right _ (batch_nonneg hg hh _)
  rw [Nat.mul_succ]
  exact_mod_cast Nat.add_le_add_right ha _

lemma sample_lower (hg : statistic G) (hf : f = T ∨ f = collatzStep) (hd : Odd d)
    (hh : 0 < H) (n a L : ℕ) :
    ((L-H-2^(n+2):ℕ):ℝ) * batch (n+1) (seen G) (window H) ≤ sample G f n a d H L := by
  let B := H + 2^(n+1)
  rw [pow_succ 2 (n+1)]
  by_cases hb : B ≤ L
  · obtain ⟨hx,hy⟩ := fit (2^(n+1)) (L-B) (by positivity)
    rw [Nat.mul_succ] at hy
    have ha : H + 2^(n+1) ≤ a+d*B := by
      have h1 : 1 ≤ d := by obtain ⟨i,hi⟩ := hd; omega
      exact (le_mul_of_one_le_left (Nat.zero_le B) h1).trans (Nat.le_add_left _ _)
    have h := lower_block hg hf hd ha le_rfl ((L-B)/2^(n+1))
    apply le_trans _ (h.trans (sample_shift hg hh (by omega)))
    apply mul_le_mul_of_nonneg_right _ (batch_nonneg hg hh _)
    exact Nat.cast_le.mpr (by unfold B at *;omega)
  have he : L-H-2^(n+1)*2 = 0 := by unfold B at hb;omega
  rw [he,Nat.cast_zero,zero_mul]
  exact sum_nonneg (fun _ _ => stat_nonneg hg hh _ _)

end
end CollatzVisits.Windows
