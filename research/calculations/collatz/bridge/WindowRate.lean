import RoundScale

/-!
# Natural prefix stability on a logarithmic interval
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter

variable {R Q a b : ℕ} {C : ℝ}

lemma rate_clock (hc : 1 ≤ C) (h : fit R (Q^3+1) a b) (hq : 4 ≤ Q) (hr : R ≤ Q) :
    scaled C a b (Q^4) ≤ 9*C/√(Q:ℝ) := by
  have h0 : 0 ≤ C := by linarith
  obtain ⟨ha,hb,hx⟩ := h
  have hq' : (4:ℝ) ≤ Q := by exact_mod_cast hq
  have hr' : (R:ℝ) ≤ Q := by exact_mod_cast hr
  have h3 : Q ≤ Q^3 := Nat.le_self_pow (by decide) _
  have hi : (a:ℝ) ≤ 16*Q^3 := by exact_mod_cast (show a ≤ 16*Q^3 by omega)
  have hj : (2:ℝ)*b+1 ≤ 16*Q^3 := by exact_mod_cast (show 2*b+1 ≤ 16*Q^3 by omega)
  have e := sq_sqrt (Nat.cast_nonneg (α:=ℝ) Q)
  have large := one_le_sqrt.mpr (show (1:ℝ) ≤ Q by linarith)
  have sq : (4*(Q:ℝ)*√(Q:ℝ))^2 = 16*Q^3 := by rw [mul_pow,e];ring
  have ai := (sqrt_le_iff.mpr ⟨by positivity,hi.trans_eq sq.symm⟩)
  have bj := (sqrt_le_iff.mpr ⟨by positivity,hj.trans_eq sq.symm⟩)
  have htop : √(a:ℝ) + |(a:ℝ) - 2*b| + √(2*(b:ℝ)+1) ≤ 9*Q*√(Q:ℝ) := by
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) Q) large]
  have bot : (Q:ℝ)^2 ≤ √((↑(Q^4:ℕ):ℝ)+1) := by
    rw [Nat.cast_pow]
    exact le_sqrt_of_sq_le (by nlinarith)
  have qp : 0 < Q := by omega
  unfold scaled
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ C * (9*Q*√(Q:ℝ)) * √(Q:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htop h0) (by positivity)
    _ = 9*C*(Q:ℝ)^2 := by rw [mul_assoc C,mul_assoc,←_root_.sq,e];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bot (by positivity)

lemma grid_fits (h : fit R (Q^3+1) a b) (hq : 4 ≤ Q) (hr : R ≤ Q) :
    3^b * 2^(3*Q^4) ≤ 2^(8*Q^4) := by
  have h3 : Q ≤ Q^3 := Nat.le_self_pow (by decide) _
  have h4 : 4 * Q^3 ≤ Q^4 := by rw [pow_succ' Q 3];exact Nat.mul_le_mul_right _ hq
  have h5 := h.2.1
  have hh : 2*b + 3*Q^4 ≤ 8*Q^4 := by omega
  have h1 : 3^b ≤ 2^(2*b) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have h2 := Nat.mul_le_mul_right (2^(3*Q^4)) h1
  rw [←pow_add] at h2
  exact h2.trans (Nat.pow_le_pow_right (by decide) hh)

lemma rate_round {M L : ℕ} (hm : M ≤ 2^(Q^4)) (hq : 4 ≤ Q)
    (hl : 2^(3*Q^4) ≤ L) :
    ((2:ℝ)^(Q^4)*(M+2:ℝ)+3)/L ≤ 6/√(Q:ℝ) := by
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hl
  have qp : 0 < Q := by omega
  let B : ℝ := 2^(Q^4)
  have hb : 1 ≤ B := one_le_pow₀ (by norm_num)
  have mb : (M:ℝ) ≤ B := by unfold B; exact_mod_cast hm
  have lb : B^3 ≤ (L:ℝ) := by
    unfold B
    rw [←pow_mul,mul_comm (Q^4)]
    exact_mod_cast hl
  have qb : (Q:ℝ) ≤ B := by
    have h : Q ≤ Q^4 := Nat.le_self_pow (by decide) _
    unfold B
    exact_mod_cast h.trans (Nat.lt_two_pow_self (n:=Q^4)).le
  have hsb : √(Q:ℝ) ≤ B := by
    apply sqrt_le_iff.mpr
    exact ⟨by linarith,by nlinarith⟩
  have h1 : B * (M + 2:ℝ) + 3 ≤ 6 * B^2 := by nlinarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul h1 hsb (sqrt_nonneg _) (by positivity)
  linarith

end
end CollatzVisits.Transfer
