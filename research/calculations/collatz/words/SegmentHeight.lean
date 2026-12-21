import Segments
import EffectiveGap

/-!
# Uniform height bounds for parity tiles

The constants depend on the two tile lengths. No enumeration of
words or orbits is used.
-/

namespace AffineGap.Segments

variable {s p L : ℕ} (G : Segments s p L)

private lemma three_le {a n : ℕ} (h : a ≤ n) : (3:ℕ)^a ≤ 2^(2*n) := by
  rw [pow_mul]
  exact (Nat.pow_le_pow_right (by decide : 0 < 3) h).trans
    (Nat.pow_le_pow_left (by decide) n)

private lemma gap_le {a b n : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    ((3:ℤ)^b - 2^a).natAbs ≤ 2 * (2:ℕ)^(2*n) := by
  refine (Int.natAbs_sub_le _ _).trans ?_
  simp only [Int.natAbs_pow,show (3:ℤ).natAbs = 3 by rfl,show (2:ℤ).natAbs = 2 by rfl]
  rw [two_mul]
  exact Nat.add_le_add (three_le hb) (Nat.pow_le_pow_right (by decide) (by omega))

private lemma axis_le {B : ℕ} (hB : G.Y 0 ≤ 2^B) :
    (G.axis (G.Y 0)).natAbs ≤ 3 * (2:ℕ)^(2*p) * 2^B := by
  unfold axis
  refine (Int.natAbs_add_le _ _).trans ?_
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  have hc := G.cp.trans (three_le le_rfl)
  have h' := hc.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^B))
  refine (Nat.add_le_add (Nat.mul_le_mul (gap_le G.ap (G.hb.trans G.ap)) hB) h').trans_eq ?_
  ring

private lemma shift_le :
    G.shift.natAbs ≤ 4 * (2:ℕ)^(2*s) * 2^(2*p) := by
  unfold shift
  refine (Int.natAbs_sub_le _ _).trans ?_
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  have h₁ := Nat.mul_le_mul (gap_le G.us G.vs) (G.cp.trans (three_le le_rfl))
  have h₂ := Nat.mul_le_mul (gap_le G.ap (G.hb.trans G.ap)) (G.hs.trans (three_le le_rfl))
  refine (Nat.add_le_add h₁ h₂).trans_eq ?_
  ring

lemma size_le (hn : G.shift ≠ 0 ∨ G.value 0 ≠ 0) {B : ℕ} (hB : G.Y 0 ≤ 2^B) :
    (G.window hn).size 0 ≤ 2^(B + 2*s + 2*p + 3) := by
  change (G.value 0).natAbs + (G.shift.natAbs + 1) ≤ _
  rw [value,Int.natAbs_mul,Int.natAbs_pow,show (3:ℤ).natAbs = 3 by rfl]
  have h₁ := Nat.mul_le_mul (three_le G.vs) (G.axis_le hB)
  have h₂ := G.shift_le.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2:ℕ)^B))
  have h₃ : 0 < (2:ℕ)^(2*s)*2^(2*p)*2^B := by positivity
  refine (Nat.add_le_add h₁ (Nat.add_le_add h₂ h₃)).trans_eq ?_
  ring

lemma extra_le (hn : G.shift ≠ 0 ∨ G.value 0 ≠ 0) :
    (G.window hn).extra ≤ 2^(24*s + 16*p + 12) := by
  change ((3:ℤ)^G.v).natAbs^4 * 2^4 * (((3:ℤ)^G.v).natAbs+1)^8 *
    ((3:ℕ)^G.a)^8 ≤ _
  rw [Int.natAbs_pow,show (3:ℤ).natAbs = 3 by rfl]
  have h₁ := three_le G.vs
  have h₂ : (3:ℕ)^G.v + 1 ≤ 2*2^(2*s) := by
    have hh : 0 < (2:ℕ)^(2*s) := by positivity
    omega
  have h₃ := three_le G.ap
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left h₁ 4)) (Nat.pow_le_pow_left h₂ 8))
    (Nat.pow_le_pow_left h₃ 8)).trans_eq ?_
  ring

/-- The uniform quadratic inequality for nontrivial affine segments. -/
theorem bits {B r : ℕ} (hn : G.shift ≠ 0 ∨ G.value 0 ≠ 0)
    (hB : G.Y 0 ≤ 2^B) (hr : 0 < r) (hL : 10*r+1 ≤ L) :
    p*r*r ≤ 4*(B + 2*s + 2*p + 3) + 4*(24*s + 16*p + 12)*r := by
  have h := (G.window hn).finite_bits (a:=G.a) (b:=G.a) (G.valid hn) hL hr
    rfl rfl le_rfl (G.extra_le hn) (G.size_le hn hB)
  nlinarith [Nat.mul_le_mul_right r (Nat.mul_le_mul_right r G.lap)]

end AffineGap.Segments
