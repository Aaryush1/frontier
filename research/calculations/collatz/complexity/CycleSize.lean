import LogLaw
import Collatz.ThirdParty.EvanOman.TwoLogBound
/-!
# A polynomial bound for the least element of a positive shortcut cycle

We use the effective lower bound for a nonzero linear form in log 2 and
log 3 due to EvanOman, in the isolated version by Masahiko Hyuga. See
THIRD_PARTY_NOTICES.md for attribution and provenance.
-/
namespace CollatzPieces
open CollatzVisits Real Finset
set_option exponentiation.threshold 1600

/-- A positive period starting at a least point. Primitivity is not required. -/
structure Return (x t : ℕ) : Prop where
  pos : 0 < x
  length : 0 < t
  back : T^[t] x = x
  least : ∀ i : ℕ, x ≤ T^[i] x

variable {x t : ℕ}

lemma Return.not_even (h : Return x t) : ¬ Even x := by
  intro hx
  have h1 : x ≤ T x := h.least 1
  have h2 := peel_even hx
  have := h.pos
  omega

lemma Return.odds_pos (h : Return x t) : 0 < odds t x := by
  cases t with
  | zero => exact False.elim (Nat.lt_irrefl _ h.length)
  | succ t =>
    rw [odds_succ,if_neg h.not_even]
    omega

lemma odds_le (t x : ℕ) : odds t x ≤ t := by
  unfold odds
  calc
    _ ≤ ∑ _ ∈ range t, (1:ℕ) := sum_le_sum fun _ _ => by split <;> simp
    _ = t := by simp

lemma Return.error (h : Return x t) :
    |(t:ℝ)*log 2 - odds t x * log 3| ≤ t / (x:ℝ) := by
  have hh := shortcutDynamics.logarithm h.pos t
  rw [h.back] at hh
  change log (x:ℝ) = log (x:ℝ) - t * log 2 + odds t x * log 3 +
    ∑ i ∈ range t, fee (T^[i] x) at hh
  have e : (t:ℝ)*log 2 - odds t x * log 3 = ∑ i ∈ range t, fee (T^[i] x) := by
    linarith
  rw [e,abs_of_nonneg (sum_nonneg fun _ _ => fee_nonneg _)]
  calc
    _ ≤ ∑ _ ∈ range t, (x:ℝ)⁻¹ := by
      apply sum_le_sum
      intro i _
      apply (fee_le _).trans
      have hx : (0:ℝ) < x := by exact_mod_cast h.pos
      have hu : (x:ℝ) ≤ T^[i] x := by exact_mod_cast h.least i
      have hm := one_div_le_one_div_of_le hx hu
      rw [one_div,one_div] at hm
      have := inv_pos.mpr hx
      split <;> linarith
    _ = t / (x:ℝ) := by simp [div_eq_mul_inv]

/-- Uniformity in the numerator allows arbitrary period sizes. -/
theorem Return.polynomial (h : Return x t) : x ≤ 10^1300 * t^601 := by
  have hlow := Collatz.ThirdParty.EvanOman.two_log_power_bound t (odds t x) h.odds_pos
  have hk : 0 < (odds t x : ℝ) := by exact_mod_cast h.odds_pos
  have hx : (0:ℝ) < x := by exact_mod_cast h.pos
  have hh := (div_le_div_iff₀ (by positivity) hx).mp (hlow.trans h.error)
  rw [one_mul] at hh
  have hi : x ≤ t * (10^1300 * (odds t x)^600) := by exact_mod_cast hh
  calc
    x ≤ t * (10^1300 * (odds t x)^600) := hi
    _ ≤ t * (10^1300 * t^600) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (odds_le t x) _))
    _ = _ := by rw [pow_succ t 600, mul_comm t, mul_assoc]

/-- An explicit bit budget for the minimum, with no external convergence table. -/
theorem Return.bits (h : Return x t) :
    x ≤ 2^(5801*(Nat.log 2 t + 1)) := by
  have hb : t ≤ 2^(Nat.log 2 t + 1) := (Nat.lt_pow_succ_log_self (by decide) t).le
  calc
    _ ≤ 10^1300 * t^601 := h.polynomial
    _ ≤ (2^4)^1300 * (2^(Nat.log 2 t+1))^601 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left hb _)
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

end CollatzPieces
