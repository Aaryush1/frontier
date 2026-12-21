import WindowOutcomes
/-!
# How far does the constant stretch extend to the right?

A break is an offset i for which the H consecutive inputs starting at
a+d*i do not all have the same n-th iterate. On complete dyadic samples,
the upper tail for stretches of length ≥2^m is Gaussian in m/√(n+1).
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Windows
noncomputable section

def breaks (f : ℕ → ℕ) (n a d H L : ℕ) :=
  ((range L).filter (fun i => 1 < actual f n (a+d*i) H)).card

lemma break_iff (f : ℕ → ℕ) (n x H : ℕ) :
    1 < actual f n x H ↔ ∃ j < H, f^[n] (x+j) ≠ f^[n] x := by
  rw [actual,one_lt_card]
  constructor
  · rintro ⟨u,hu,v,hv,hne⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    by_cases h : f^[n] (x+i) = f^[n] x
    · exact ⟨j,mem_range.mp hj,fun hj' => hne (h.trans hj'.symm)⟩
    exact ⟨i,mem_range.mp hi,h⟩
  rintro ⟨j,hj,hne⟩
  exact ⟨_,mem_image_of_mem _ (mem_range.mpr hj),
    _,mem_image_of_mem _ (mem_range.mpr (show 0 < H by omega)),by simpa using hne⟩

lemma breaks_sum (f : ℕ → ℕ) (n a d H L : ℕ) :
    (breaks f n a d H L:ℝ) = sample multiple f n a d H L := by
  simp only [breaks,sample,multiple,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

variable {f : ℕ → ℕ} {n a d H m r : ℕ}

lemma exact_lower (hf : f = T ∨ f = collatzStep) (hd : Odd d) (hr : n+1 ≤ r)
    (hx : H + 2^(n+1) ≤ a) :
    2^r * batch (n+1) (seen multiple) (window H) ≤ (breaks f n a d H (2^r):ℝ) := by
  rw [breaks_sum]
  simpa using lower_block multiple_stat hf hd hx hr 1

theorem stretch (hf : f = T ∨ f = collatzStep) (hd : Odd d) (hr : n+1 ≤ r)
    (hh : 2^m ≤ H) (hx : H + 2^(n+1) ≤ a) :
    ((2:ℝ)^r - breaks f n a d H (2^r)) ≤
      2^r * exp (-(m:ℝ)^2 / (2*((n:ℝ)+1))) := by
  have h : 1 - exp (-(m:ℝ)^2 / (2*((n:ℝ)+1))) ≤
      batch (n+1) (seen multiple) (window H) := by
    by_cases hlt : m < n+1
    · have hpos : 0 < n+1-m := by omega
      have he := early hh hpos
      rw [Nat.add_sub_of_le hlt.le] at he
      apply le_trans _ he
      apply sub_le_sub_left
      apply exp_le_exp.mpr
      rw [neg_div,neg_div,neg_le_neg_iff]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.mul_le_mul_left 2 (Nat.sub_le (n+1) m)
    rw [onset hh (by omega) (by omega)]
    exact sub_le_self _ (exp_pos _).le
  linarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^r),
    exact_lower hf hd hr hx]

theorem shortfall : ∃ C : ℝ, 1 ≤ C ∧
    ∀ f : ℕ → ℕ, f = T ∨ f = collatzStep → ∀ n a d H L m : ℕ,
    Odd d → 0 < m → 0 < H → H ≤ 2^m → 2^(n/2) ≤ L →
    √((n:ℝ)+1) * breaks f n a d H L ≤ C*m*L := by
  obtain ⟨D,hd,hD⟩ := actual_upper
  refine ⟨2*D,by linarith,fun f hf n a d H L m hp hm hh hu hl => ?_⟩
  rw [breaks_sum]
  apply (hD f hf n a d H L m hp hm hh hu).1.trans
  have h1 : (2:ℝ)^(n/2) ≤ L := by exact_mod_cast hl
  have h2 : 0 ≤ D*m := mul_nonneg (by linarith) (by positivity)
  linarith [mul_le_mul_of_nonneg_left h1 h2]

end
end CollatzVisits.Windows
