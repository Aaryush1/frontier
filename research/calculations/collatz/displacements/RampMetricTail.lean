import RampPhysical
import RampProper
import RampScale
/-!
# The intrinsic coefficient on the two clocks

The translation length tau(h) gives the correct order of the
coefficient uniformly in the gap, once enough turns have elapsed.
-/
open Real CollatzConjecture
namespace CollatzVisits.Twins
noncomputable section

variable {n J a d h L : ℕ} {f : ℕ → ℕ}

lemma upper_from_chance (hf : f = T ∨ f = collatzStep) (hd : Odd d)
    (hL : 2^(n/2) ≤ L) :
    (failures f n a d h L:ℝ) ≤ 2 * L * chance (n/2) h := by
  have hpos : 0 < L := lt_of_lt_of_le (by positivity) hL
  let r := Nat.log 2 L
  have hr : n/2 ≤ r := Nat.le_log_of_pow_le (by decide) hL
  have hu : L ≤ 2^(r+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le
  have hi : (2:ℝ)^(r+1) ≤ 2 * L := by
    rw [pow_succ']
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hpos.ne')
  have he : (failures f n a d h L:ℝ) ≤ apart (n/2) a d h (2^(r+1)) :=
    Nat.cast_le.mpr ((failures_mono hu).trans (bound_above hf))
  rw [apart_blocks hd (show n/2 ≤ r+1 by omega)] at he
  exact he.trans (mul_le_mul_of_nonneg_right hi (chance_nonneg _ _))

theorem metric_upper : ∃ D : ℝ, 1 ≤ D ∧ ∀ f : ℕ → ℕ, f = T ∨ f = collatzStep →
    ∀ n a d h L J : ℕ, Odd d → h ≤ 2^J → 400*J ≤ n → 2^(n/2) ≤ L →
    √((n:ℝ)+1) * failures f n a d h L ≤ D * tau h * L := by
  obtain ⟨C,hc,ht⟩ := limit_controls
  refine ⟨4*C,by linarith,fun f hf n a d h L J hd hh hn hl => ?_⟩
  have hs : small J (0,h) := by simpa [small] using hh
  have he : √(((n/2:ℕ):ℝ)+1)*chance (n/2) h ≤ C*tau h :=
    ht J (n/2) _ hs (by omega)
  have hu : √((n:ℝ)+1) ≤ 2 * √(((n/2:ℕ):ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ ((n/2:ℕ):ℝ)+1)]
    exact ⟨by positivity,by exact_mod_cast (show n+1 ≤ 2^2*(n/2+1) by omega)⟩
  have hb : √((n:ℝ)+1)*chance (n/2) h ≤ 2*C*tau h := by
    linarith [mul_le_mul_of_nonneg_right hu (chance_nonneg (n/2) h)]
  apply (mul_le_mul_of_nonneg_left (upper_from_chance hf hd hl) (sqrt_nonneg _)).trans
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) L)]

theorem metric_lower : ∃ D : ℝ, 1 ≤ D ∧ ∀ f : ℕ → ℕ, f = T ∨ f = collatzStep →
    ∀ n a d h L J : ℕ, Odd d → h ≤ 2^J → 100*J ≤ n → 2*(h+2^(n+1)) ≤ L →
    tau h * L ≤ D * √((n:ℝ)+1) * failures f n a d h L := by
  obtain ⟨C,hc,ht⟩ := survival_controls
  refine ⟨8*C,by linarith,fun f hf n a d h L J hd hh hn hl => ?_⟩
  have hs : small J (0,h) := by simpa [small] using hh
  have he : tau h ≤ C*√(((n+1:ℕ):ℝ)+1)*chance (n+1) h :=
    ht J (n+1) _ hs (by omega) (by simp)
  have hu : √(((n+1:ℕ):ℝ)+1) ≤ 2 * √((n:ℝ)+1) := by
    rw [sqrt_le_iff,mul_pow,sq_sqrt (by positivity : (0:ℝ) ≤ n+1)]
    push_cast
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
  have hcp : 0 ≤ C := by linarith
  have hb : tau h ≤ 2*C*√((n:ℝ)+1)*chance (n+1) h := by
    linarith [mul_le_mul_of_nonneg_right hu (mul_nonneg hcp (chance_nonneg (n+1) h))]
  apply (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg L)).trans
  linarith [mul_le_mul_of_nonneg_left (lower_from_chance (a:=a) hf hd hl)
    (mul_nonneg hcp (sqrt_nonneg ((n:ℝ)+1)))]

end
end CollatzVisits.Twins
