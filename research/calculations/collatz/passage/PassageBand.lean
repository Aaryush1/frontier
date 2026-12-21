import PassageGood
/-!
# Locating the moderate-drop regime and comparing two parity histories
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

/-- s is the approximate logarithm of the drop in base four. -/
structure Band (N M s : ℕ) : Prop where
  base : 16 ≤ s
  low : 2^(2*s) * (M+1) ≤ N
  high : N ≤ 2^(2*s+2) * (M+1)
  room : 2^(64*s) ≤ N

variable {N M s C L q t u v r : ℕ}

lemma drift (hq : 2*q ≤ t+L) (h : 2^t ≤ 2^C * 3^q) : t ≤ 6*(C+L) := by
  have he : 4^t ≤ 2^(2*(C+L)) * 3^t := by
    calc
      4^t = (2^t)^2 := by rw [←pow_mul,mul_comm t 2,pow_mul];norm_num
      _ ≤ (2^C * 3^q)^2 := Nat.pow_le_pow_left h 2
      _ = 2^(2*C)*3^(2*q) := by rw [mul_pow,←pow_mul,←pow_mul,mul_comm C,mul_comm q]
      _ ≤ 2^(2*C)*3^(t+L) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hq)
      _ = 2^(2*C)*3^L*3^t := by rw [add_comm t L,pow_add,mul_assoc]
      _ ≤ 2^(2*C)*4^L*3^t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
      _ = _ := by rw [mul_add, pow_add 2, pow_mul 2 2 L];norm_num
  have h₁ : 2^t * (3^t)^3 ≤ (4^t)^3 := by
    rw [←pow_mul,←pow_mul,mul_comm t 3,pow_mul,pow_mul 4,←mul_pow]
    exact Nat.pow_le_pow_left (by decide) t
  have h₂ := h₁.trans (Nat.pow_le_pow_left he 3)
  rw [mul_pow,←pow_mul 2,show 2*(C+L)*3=6*(C+L) by omega] at h₂
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.le_of_mul_le_mul_right h₂ (by positivity))

lemma gain (hq : u+2*r ≤ v+2*q+L) (h : 2^v * 3^q ≤ 2^C * 2^u * 3^r) :
    v ≤ u+6*(C+L) := by
  by_cases hu : u ≤ v
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hu
    have he : 2^j ≤ 2^C * 3^(r-q) := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^u*3^q)
      have hr : 3^r ≤ 3^(r-q)*3^q := by
        rw [←pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_add] at h
      linarith [Nat.mul_le_mul_left (2^C*2^u) hr]
    have := drift (by omega : 2*(r-q) ≤ j+L) he
    omega
  omega

lemma Band.npos (h : Band N M s) : 0 < N := lt_of_lt_of_le (by positivity) h.room

lemma Band.fits (h : Band N M s) (ht : t ≤ 64*s) : 2^t ≤ N :=
  (Nat.pow_le_pow_right (by decide) ht).trans h.room

lemma Band.cross {x : ℕ} (h : Band N M s) (hx : x < N)
    (hk : L ≤ s) (hg : Good (24*s) L x) : T^[24*s] x ≤ M := by
  by_contra! hmiss
  have h₂ := h.fits (by omega : 24*s ≤ 64*s)
  have hs : x + 2^(24*s) ≤ 2^(2*s+3)*(M+1) := by
    rw [show 2*s+3=2*s+2+1 by omega,pow_succ',mul_assoc]
    have := h.high
    omega
  have he : 2^(24*s) ≤ 2^(2*s+3) * 3^(odds (24*s) x) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < M+1)
    have hi := (Nat.mul_le_mul_left (2^(24*s)) hmiss).trans (upper (24*s) x)
    linarith [hi.trans (Nat.mul_le_mul_left _ hs)]
  have := drift (hg _ le_rfl).2 he
  have := h.base
  omega

end
end CollatzVisits.Passage
