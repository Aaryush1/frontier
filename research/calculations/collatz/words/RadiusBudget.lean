import ExplicitPrefix
import ScalePrefix
import OrdinaryPrefix
import RoundPrefix

/-!
# Explicit polynomial horizons in both conventions of time

The total observation length is at most a constant times the seventh
power of the target factor-count slope. Thresholds remain ineffective.
-/

namespace CollatzAlphabet.Novel
open CollatzVisits CollatzConjecture

private lemma polynomial (x : ℕ) :
    2*radius (2*x)+8 =
      2038431744*x^7 + 38050725888*x^6 + 304409346048*x^5 +
      1352962326528*x^4 + 3608028917760*x^3 + 5773126107136*x^2 +
      5131982864320*x + 1955187159340 := by
  unfold radius budget cutoff marksRadius
  ring

theorem radius_bound (d : ℕ) :
    2*radius (2*2^d)+8 ≤ 2^(step d) := by
  have hb (x : ℕ) (hx : 1 ≤ x) : 2*radius (2*x)+8 ≤ 2^45*x^7 := by
    have h₀ := Nat.pow_le_pow_right hx (by decide : 0 ≤ 7)
    have h₁ := Nat.pow_le_pow_right hx (by decide : 1 ≤ 7)
    have h₂ := Nat.pow_le_pow_right hx (by decide : 2 ≤ 7)
    have h₃ := Nat.pow_le_pow_right hx (by decide : 3 ≤ 7)
    have h₄ := Nat.pow_le_pow_right hx (by decide : 4 ≤ 7)
    have h₅ := Nat.pow_le_pow_right hx (by decide : 5 ≤ 7)
    have h₆ := Nat.pow_le_pow_right hx (by decide : 6 ≤ 7)
    rw [pow_zero] at h₀
    rw [pow_one] at h₁
    rw [polynomial]
    omega
  rw [step,Nat.add_comm (7*d) 45,pow_add,Nat.mul_comm 7,pow_mul]
  exact hb _ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le d))

theorem shortcut_rich : RichPrefixes T bits := by
  intro d
  obtain ⟨n₀,h⟩ := explicit_four (2*2^d)
  let R := radius (2*2^d)
  have hB : 2*R+8 ≤ 2^(step d) := radius_bound d
  refine ⟨R,n₀,by omega,?_⟩
  intro n hn x hx hi
  rw [show 2^d*(8*n)=2*2^d*(4*n) by ring]
  exact (h n hn x hx hi).trans_le (prefixCount_mono _ le_rfl (by omega))

theorem ordinary_rich : RichPrefixes collatzStep ordinaryBits := by
  intro d
  obtain ⟨n₀,h⟩ := explicit_four (2*2^d)
  let R := radius (2*2^d)
  refine ⟨2*R,n₀,radius_bound d,?_⟩
  intro n hn x hx hi
  have hr : 2*(R*n) ≤ 2*R*n := by rw [Nat.mul_assoc]
  rw [show 2^d*(8*n)=2*2^d*(4*n) by ring]
  exact (h n hn x hx (aligned_prefix_inj hr hi)).trans_le
    (decode_prefix_count (by omega) hr)

end CollatzAlphabet.Novel
