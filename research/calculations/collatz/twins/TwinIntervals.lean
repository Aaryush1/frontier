import TwinDensity
/-!
# Sharp tails for simultaneous collisions at a fixed gap

The location of the first progression and its odd common difference are
arbitrary. The upper estimate costs only the square root of the gap's bit
length, and does not require the inputs to start near zero.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Twins
noncomputable section

variable {f : ℕ → ℕ} {n a d h L : ℕ}

lemma failures_mono {R : ℕ} (hL : L ≤ R) :
    failures f n a d h L ≤ failures f n a d h R :=
  card_le_card (filter_subset_filter _ (range_mono hL))

lemma failures_shift {R B : ℕ} (hL : B + L ≤ R) :
    failures f n (a + d*B) d h L ≤ failures f n a d h R := by
  apply card_le_card_of_injOn (fun i => B+i)
  · intro i hi
    obtain ⟨hl,he⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp;have := mem_range.mp hl;omega),?_⟩
    simpa only [mul_add,add_assoc] using he
  intro i _ j _ he
  exact Nat.add_left_cancel he

theorem synchronous_upper : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (f : ℕ → ℕ), f = T ∨ f = collatzStep →
    ∀ (n a d h L J : ℕ), Odd d → 2^(n/2) ≤ L → h ≤ 2^J →
      √((n:ℝ)+1) * failures f n a d h L ≤ C * √((J:ℝ)+1) * L := by
  obtain ⟨C,hC,hb⟩ := upper_block
  refine ⟨2*C,by linarith,fun f hf n a d h L J hd hL hh => ?_⟩
  have hpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  let r := Nat.log 2 L
  have hr : n/2 ≤ r := Nat.le_log_of_pow_le (by decide) hL
  have hu : L ≤ 2^(r+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have hi : (2:ℝ)^(r+1) ≤ L*2 := by
    rw [pow_succ]
    exact_mod_cast Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 hpos.ne')
  have hc : 0 ≤ C * √((J:ℝ)+1) := mul_nonneg (by linarith) (sqrt_nonneg _)
  have he : (failures f n a d h L:ℝ) ≤ failures f n a d h (2^(r+1)) :=
    Nat.cast_le.mpr (failures_mono hu)
  apply (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans
  apply (hb f hf n a d h (r+1) J hd (by omega) hh).trans
  linarith [mul_le_mul_of_nonneg_left hi hc]

theorem synchronous_lower (hf : f = T ∨ f = collatzStep) (hd : Odd d)
    (hh : 0 < h) (hL : 2 * (h + 2^(n+1)) ≤ L) :
    (L:ℝ) ≤ 8 * √((n:ℝ)+1) * failures f n a d h L := by
  let B := h + 2^(n+1)
  let R := L - B
  let r := Nat.log 2 R
  have hB : 2*B ≤ L := hL
  have hp : 2^(n+1) ≤ R := by unfold R B; omega
  have hr : n+1 ≤ r := Nat.le_log_of_pow_le (by decide) hp
  have hs : 2^r ≤ R := Nat.pow_log_le_self 2 (by have := lt_of_lt_of_le (by positivity) hp; omega)
  have hg : R < 2^(r+1) := Nat.lt_pow_succ_log_self (by decide) R
  rw [pow_succ] at hg
  have hl : (L:ℝ) ≤ 4*(2:ℝ)^r := by
    have hb : L ≤ 2*R := by unfold R;omega
    exact_mod_cast (show L ≤ 4*2^r by omega)
  have hm : 1 ≤ d := by obtain ⟨j,hj⟩ := hd;omega
  have hshift : h+2^(n+1) ≤ a + d*B := by
    have hb : B ≤ d*B := le_mul_of_one_le_left (Nat.zero_le _) hm
    exact le_trans hb (Nat.le_add_left _ _)
  have hi : (failures f n (a+d*B) d h (2^r):ℝ) ≤ failures f n a d h L := by
    exact Nat.cast_le.mpr (failures_shift (by unfold R at hs;omega))
  linarith [lower_block hf hd hh hshift hr,mul_le_mul_of_nonneg_left hi (sqrt_nonneg ((n:ℝ)+1))]

lemma failures_anti {t : ℕ} (ht : t ≤ n) :
    failures f n a d h L ≤ failures f t a d h L := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,fun h => he (preserve h ht)⟩

end
end CollatzVisits.Twins
