import TwinWalk
/-!
# Cost of the turns where the odd-count difference stays fixed

With m positive, use the common 2-adic order of k and 3^m-1. As long
as k is even neither child can raise this order and at least one must
lower it. The cost is set to zero at m = 0, where a different drift acts.
-/
open Finset
namespace CollatzVisits.Twins
noncomputable section

lemma power_odd (m : ℕ) : (3:ℤ)^m % 2 = 1 :=
  Int.odd_iff.mp ((show Odd (3:ℤ) by decide).pow)

def delay (m : ℕ) : ℕ := padicValNat 2 (3^m - 1)

def hold (m : ℕ) (k : ℤ) : ℕ :=
  if m = 0 then 0 else padicValNat 2 ((3^m - 1).gcd k.natAbs)

@[simp] lemma hold_zero (k : ℤ) : hold 0 k = 0 := by simp [hold]

lemma positive_modulus {m : ℕ} (hm : 0 < m) : 0 < 3^m - 1 :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hm.ne')

lemma hold_iff {m : ℕ} (hm : 0 < m) (j : ℕ) (k : ℤ) :
    j ≤ hold m k ↔ (2:ℤ)^j ∣ 3^m - 1 ∧ (2:ℤ)^j ∣ k := by
  rw [hold, if_neg hm.ne', ← padicValNat_dvd_iff_le
    (Nat.gcd_pos_of_pos_left k.natAbs (positive_modulus hm)).ne', Nat.dvd_gcd_iff,
    ← Int.natCast_dvd_natCast, ← Int.natCast_dvd,
    Int.natCast_sub (by exact one_le_pow₀ (by decide : (1:ℕ) ≤ 3))]
  push_cast
  rfl

lemma hold_le (m : ℕ) (k : ℤ) : hold m k ≤ delay m := by
  by_cases hm : m = 0
  · simp [hm]
  rw [hold,if_neg hm,delay,← padicValNat_dvd_iff_le (positive_modulus
    (Nat.pos_of_ne_zero hm)).ne']
  exact dvd_trans pow_padicValNat_dvd (Nat.gcd_dvd_left _ _)

lemma hold_active {k : ℤ} (hk : k % 2 ≠ 0) (m : ℕ) : hold m k = 0 := by
  cases m with
  | zero => simp
  | succ m =>
    by_contra h
    have a := ((hold_iff (Nat.succ_pos m) 1 k).mp (Nat.pos_of_ne_zero h)).2
    rw [pow_one] at a
    omega

private lemma halve_dvd {r : ℕ} {z : ℤ} (hz : z % 2 = 0)
    (h : (2:ℤ)^r ∣ z / 2) : (2:ℤ)^(r+1) ∣ z := by
  rw [pow_succ]
  simpa only [Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hz)] using
    mul_dvd_mul h (dvd_refl (2:ℤ))

lemma holds_contract {m : ℕ} (hm : 0 < m) {k : ℤ} (hk : k % 2 = 0) :
    hold m (k/2) + hold m ((3*k+1-3^m)/2) + 1 ≤ 2 * hold m k := by
  let w := hold m k
  let u := hold m (k/2)
  let v := hold m ((3*k+1-3^m)/2)
  have hq := power_odd m
  have hd : (2:ℤ)^w ∣ k := ((hold_iff hm w k).mp le_rfl).2
  have stop : ¬ ((2:ℤ)^(w+1) ∣ 3^m-1 ∧ (2:ℤ)^(w+1) ∣ k) :=
    mt (hold_iff hm (w+1) k).mpr (Nat.not_succ_le_self w)
  have a (h : w ≤ u) := halve_dvd hk ((hold_iff hm w (k/2)).mp h).2
  have b (h : w ≤ v) : (2:ℤ)^(w+1) ∣ 3*k + 1 - 3^m :=
    halve_dvd (by omega) ((hold_iff hm w ((3*k+1-3^m)/2)).mp h).2
  have d : (2:ℤ)^(w+1) ∣ 2*k := by rw [pow_succ']; exact mul_dvd_mul dvd_rfl hd
  have hu : ¬ w+1 ≤ u := fun h =>
    stop ⟨((hold_iff hm (w+1) _).mp h).1, a (by omega)⟩
  have hv : ¬ w+1 ≤ v := by
    intro h
    have hb := ((hold_iff hm (w+1) ((3*k+1-3^m)/2)).mp h).1
    refine stop ⟨hb, ?_⟩
    have hh := dvd_sub (dvd_add (b (by omega)) hb) d
    rwa [show 3*k + 1 - 3^m + (3^m-1) - 2*k = k by ring] at hh
  have huv : ¬ (w ≤ u ∧ w ≤ v) := by
    intro h
    refine stop ⟨?_, a h.1⟩
    have hh := dvd_sub (dvd_add (a h.1) d) (b h.2)
    rwa [show k + 2*k - (3*k+1-3^m) = 3^m-1 by ring] at hh
  change u + v + 1 ≤ 2*w
  omega

end
end CollatzVisits.Twins
