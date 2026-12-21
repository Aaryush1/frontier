import FiniteThreshold

/-!
# Finite length versus initial bit length

For the powers P=2^a and R=3^b, b ≤ a, the squared comparison
saves at least 2^a per unit of s². The resulting bound is explicit.
-/

namespace AffineGap.Window

variable (X : AffineGap.Window)

lemma power_margin {a b : ℕ} (hP : X.P = 2^a) (hQ : X.R = 3^b) (hb : b ≤ a) :
    2^a * X.R^52 ≤ X.P^84 := by
  rw [hP,hQ]
  calc
    _ ≤ 2^a * ((3:ℕ)^a)^52 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hb) _)
    _ = (2 * (3:ℕ)^52)^a := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm a]
    _ ≤ ((2:ℕ)^84)^a := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [←pow_mul,←pow_mul,mul_comm]

theorem finite_power {L s a b : ℕ} (hL : X.Valid L) (hsize : 10*s+1 ≤ L) (hs : 0 < s)
    (hP : X.P = 2^a) (hQ : X.R = 3^b) (hb : b ≤ a) :
    2^(a*s*s) ≤ X.size 0 ^ 2 * X.extra^(2*s) := by
  have h := Nat.pow_le_pow_left (X.finite_bound hL hsize hs) 2
  have hg := Nat.pow_le_pow_left (X.power_margin hP hQ hb) (s*s)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (pow_pos X.rpos 52) (s*s))
  calc
    _ = (2^a * X.R^52)^(s*s) := by rw [mul_pow,mul_assoc,pow_mul (2:ℕ) a]
    _ ≤ (X.P^84)^(s*s) := hg
    _ = ((X.P^42)^(s*s))^2 := by rw [←pow_mul,←pow_mul,←pow_mul]; ring
    _ ≤ _ := h
    _ = _ := by rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul]; ring

theorem finite_bits {L s a b C D : ℕ} (hL : X.Valid L) (hsize : 10*s+1 ≤ L) (hs : 0 < s)
    (hP : X.P = 2^a) (hQ : X.R = 3^b) (hb : b ≤ a)
    (hC : X.extra ≤ 2^C) (hD : X.size 0 ≤ 2^D) :
    a*s*s ≤ 2*D + 2*C*s := by
  have he := (X.finite_power hL hsize hs hP hQ hb).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_left hD 2) (Nat.pow_le_pow_left hC (2*s)))
  rw [←pow_mul,←pow_mul,←pow_add] at he
  apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
  convert he using 2
  ring

theorem square_bound {L s a b C D : ℕ} (hL : X.Valid L) (hsize : 10*s+1 ≤ L) (hs : 0 < s)
    (hP : X.P = 2^a) (hQ : X.R = 3^b) (hb : b ≤ a)
    (hC : X.extra ≤ 2^C) (hD : X.size 0 ≤ 2^D) (hl : 4*C ≤ a*s) :
    a*s*s ≤ 4*D := by
  have he := X.finite_bits hL hsize hs hP hQ hb hC hD
  nlinarith [Nat.mul_le_mul_right s hl]

end AffineGap.Window
