import Mathlib

/-!
# Two finite difference recurrences

An integer sequence d is assumed to satisfy
  V Q^i (d(i) − A) = U P^i d(i+1).
The two difference tables compute the same linear form with different
denominators. The identity uses no limit or formal power series.
-/

namespace AffineGap

structure Window where
  P : ℕ
  Q : ℕ
  R : ℕ
  U : ℤ
  V : ℤ
  A : ℤ
  d : ℕ → ℤ
  pos : 0 < P
  qpos : 0 < Q
  diff : P ≠ Q
  leP : P ≤ R
  leQ : Q ≤ R
  cop : P.Coprime Q
  hu : U ≠ 0
  hv : V ≠ 0
  nontriv : A ≠ 0 ∨ d 0 ≠ 0

/-- The recurrence is needed only through the specified index. -/
def Window.Valid (X : Window) (L : ℕ) : Prop :=
  ∀ i ≤ L, X.V * (X.Q:ℤ)^i * (X.d i - X.A) = X.U * (X.P:ℤ)^i * X.d (i+1)

structure Data extends Window where
  step : ∀ i : ℕ, V * (Q:ℤ)^i * (d i - A) = U * (P:ℤ)^i * d (i+1)


namespace Window

variable (X : Window)

def F : ℕ → ℕ → ℤ
  | 0, m => X.d (m+1)
  | n+1, m => (X.Q:ℤ)^n * F n (m+1) - (X.P:ℤ)^n * F n m

def B : ℕ → ℕ → ℤ
  | 0, i => X.d i
  | n+1, i => (X.P:ℤ)^(n+1) * B n (i+1) - (X.Q:ℤ)^(n+1) * B n i

lemma difference {L : ℕ} (hL : X.Valid L) (n i : ℕ) (hn : i+n+1 ≤ L) :
    X.V * (X.Q:ℤ)^(i+n+1) * (X.B n (i+1) - X.B n i) =
      X.U * (X.P:ℤ)^i * X.B (n+1) (i+1) := by
  induction n generalizing i with
  | zero =>
    simp only [B,add_zero]
    have h := hL (i+1) (by omega)
    rw [pow_succ,pow_succ] at h
    rw [pow_succ]
    linear_combination h - (X.Q:ℤ) * hL i (by omega)
  | succ n ih =>
    have h₁ := ih (i+1) (by omega)
    have h₀ := ih i (by omega)
    rw [show i+1+n+1 = i+(n+1)+1 by omega,pow_succ (X.P:ℤ) i] at h₁
    rw [B,B,B]
    rw [show i+(n+1)+1 = (i+n+1)+1 by omega,pow_succ (X.Q:ℤ) (i+n+1)] at h₁ ⊢
    linear_combination (X.P:ℤ)^(n+1) * h₁ - (X.Q:ℤ)^(n+1+1) * h₀

lemma same_form {L : ℕ} (hL : X.Valid L) (n m : ℕ) (hn : m+2*n ≤ L) :
    X.V^n * (X.Q:ℤ)^(n*(m+n+1)) * X.F n m =
      X.U^n * (X.P:ℤ)^(n*(m+n)) * X.B n (m+n+1) := by
  induction n generalizing m with
  | zero => simp [F,B]
  | succ n ih =>
    let i := m+n+1
    have h₀ := ih m (by omega)
    have h₁ := ih (m+1) (by omega)
    rw [show m+1+n = i by unfold i; omega] at h₁
    have hd := X.difference hL n i (by unfold i;omega)
    rw [F,show m+(n+1) = i from (Nat.add_assoc m n 1).symm]
    calc
      _ = X.V * (X.Q:ℤ)^(i+n+1) *
          (X.V^n * (X.Q:ℤ)^(n*(i+1)) * X.F n (m+1) -
          (X.P:ℤ)^n * (X.V^n * (X.Q:ℤ)^(n*(m+n+1)) * X.F n m)) := by
        unfold i
        ring
      _ = X.U^n * (X.P:ℤ)^(n*i) * (X.V * (X.Q:ℤ)^(i+n+1) *
          (X.B n (i+1) - X.B n i)) := by
        rw [h₁,h₀,show n*i = n*(m+n)+n by unfold i; ring]
        unfold i
        ring
      _ = _ := by rw [hd]; ring

end Window
end AffineGap


/- # A nonzero integral form with a large prescribed divisor -/

namespace AffineGap.Window

variable (X : AffineGap.Window)

lemma rpos : 0 < X.R := X.pos.trans_le X.leP

private lemma zero_back {L : ℕ} (hL : X.Valid L) (i : ℕ) (hi : i ≤ L)
    (ha : X.A = 0) (hd : X.d i = 0) : X.d 0 = 0 := by
  have hq := X.qpos
  induction i with
  | zero => exact hd
  | succ i ih =>
    apply ih (by omega)
    have hh := hL i (by omega)
    rw [hd,mul_zero,ha,sub_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero X.hv (by positivity))

private lemma powers_differ (n : ℕ) : (X.P:ℤ)^(n+1) ≠ (X.Q:ℤ)^(n+1) := by
  rcases lt_or_gt_of_ne X.diff with h|h
  · exact_mod_cast (Nat.pow_lt_pow_left h (Nat.succ_ne_zero n)).ne
  exact_mod_cast (Nat.pow_lt_pow_left h (Nat.succ_ne_zero n)).ne' 

lemma no_adjacent_zero {L : ℕ} (hL : X.Valid L) (n i : ℕ) (hn : i+n ≤ L) (h₀ : X.B n i = 0) (h₁ : X.B n (i+1) = 0) : False := by
  have hq := X.qpos
  induction n with
  | zero =>
    have hs := hL i (by omega)
    change X.d i = 0 at h₀
    change X.d (i+1) = 0 at h₁
    rw [h₀,h₁,mul_zero,zero_sub] at hs
    have ha := neg_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
      (mul_ne_zero X.hv (by positivity)))
    exact (X.nontriv.resolve_left (not_not.mpr ha)) (X.zero_back hL i (by omega) ha h₀)
  | succ n ih =>
    have hd := X.difference hL n i (by omega)
    rw [h₁,mul_zero] at hd
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left
      (mul_ne_zero X.hv (by positivity)))
    rw [B,he,←sub_mul] at h₀
    have hh := (mul_eq_zero.mp h₀).resolve_left (sub_ne_zero.mpr (X.powers_differ n))
    exact ih (by omega) hh (he.trans hh)

lemma form_bound {L : ℕ} (hL : X.Valid L) {n m : ℕ} (hn : m+2*n ≤ L) (h : X.B n (m+n+1) ≠ 0) :
    X.P^(n*(m+n)) ≤ X.V.natAbs^n * (X.F n m).natAbs := by
  have hp := X.pos
  have he := congrArg Int.natAbs (X.same_form hL n m hn)
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at he
  rw [mul_right_comm _ (X.Q^_) _,mul_comm (X.U.natAbs^n) (X.P^_), mul_assoc (X.P^_)] at he
  have hd : X.P^(n*(m+n)) ∣ X.V.natAbs^n * (X.F n m).natAbs :=
    ((X.cop.pow_left (n*(m+n))).pow_right (n*(m+n+1))).dvd_of_dvd_mul_right ⟨_,he⟩
  have hpos : 0 < X.P^(n*(m+n)) * (X.U.natAbs^n * (X.B n (m+n+1)).natAbs) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (pow_pos (Int.natAbs_pos.mpr X.hu) _)
      (Int.natAbs_pos.mpr h))
  rw [←he] at hpos
  exact Nat.le_of_dvd (Nat.pos_of_mul_pos_right hpos) hd

end AffineGap.Window
