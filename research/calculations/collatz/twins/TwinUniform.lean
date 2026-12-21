import TwinIntervals
/-!
# Uniform density one for simultaneous mergers

For a fixed displacement h and arbitrarily small ε, a single finite
deadline suffices on all long arithmetic progressions with odd step.
The starting location, common difference and clock can all vary.
-/
open Finset Real CollatzConjecture
open scoped Classical
namespace CollatzVisits.Twins
noncomputable section

def separate (f : ℕ → ℕ) (a d h L : ℕ) :=
  ((range L).filter (fun i => ∀ n : ℕ, f^[n] (a+d*i) ≠ f^[n] (a+d*i+h))).card

lemma separate_le (f : ℕ → ℕ) (n a d h L : ℕ) :
    separate f a d h L ≤ failures f n a d h L := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,hp⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,hp n⟩

lemma large_scale {a ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, a < √((n:ℝ)+1)*ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((a/ε)^2)
  refine ⟨n, (div_lt_iff₀ hε).mp ?_⟩
  have hh : 0 ≤ (n:ℝ)+1 := by positivity
  nlinarith [sq_sqrt hh,sqrt_nonneg ((n:ℝ)+1)]

theorem common_deadline (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (f : ℕ → ℕ), f = T ∨ f = collatzStep →
    ∀ (a d L : ℕ), Odd d → 2^(n/2) ≤ L →
      (failures f n a d h L:ℝ) < ε*L := by
  obtain ⟨C,_,hc⟩ := synchronous_upper
  let J := Nat.log 2 h + 1
  have hp : h ≤ 2^J := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) h).le
  obtain ⟨n,hn⟩ := large_scale (a:= C*√((J:ℝ)+1)) hε
  refine ⟨n,fun f hf a d L hd hL => ?_⟩
  have hl : (0:ℝ) < L := by exact_mod_cast (lt_of_lt_of_le (by positivity) hL)
  apply lt_of_mul_lt_mul_left _ (sqrt_nonneg ((n:ℝ)+1))
  linarith [hc f hf n a d h L J hd hL hp,mul_lt_mul_of_pos_right hn hl]

theorem zero_density (h : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (f : ℕ → ℕ), f = T ∨ f = collatzStep →
    ∀ (a d L : ℕ), Odd d → L₀ ≤ L → (separate f a d h L:ℝ) < ε*L := by
  obtain ⟨n,hn⟩ := common_deadline h hε
  exact ⟨2^(n/2),fun f hf a d L hd hL =>
    lt_of_le_of_lt (Nat.cast_le.mpr (separate_le f n a d h L)) (hn f hf a d L hd hL)⟩

end
end CollatzVisits.Twins
