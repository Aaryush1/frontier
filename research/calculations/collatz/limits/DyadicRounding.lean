import HarmonicTransfer

/-!
# Rounding a geometric shift to a dyadic endpoint
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {A B a b M m k t : ℕ} {f : ℕ → ℝ}

lemma Test.move_H (p : Test M f) (ha : 0 < a) (hab : a ≤ b) (hAB : A ≤ B)
    (hl : a ≤ A) (hl' : A ≤ 2*a) (hr : b ≤ B) (hr' : B ≤ 2*b) :
    |H f a b - H f A B| ≤ 1 := by
  have h := (H_add f hab hr).trans (H_add f hl hAB).symm
  have ha' := H_short (f:=f) (fun i ↦ ⟨p.lo i,p.hi i⟩) ha hl'
  have hb' := H_short (f:=f) (fun i ↦ ⟨p.lo i,p.hi i⟩) (ha.trans_le hab) hr'
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma choose_odds (r : ℕ) :
    ∃ t : ℕ, t ≤ 3*r ∧ 2^(2*t) ≤ 2^r*3^t ∧ 2^r*3^t ≤ 2*2^(2*t) := by
  obtain ⟨t,ht,hu⟩ := exists_nat_pow_near
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=r)) (by norm_num : (1:ℝ) < 4/3)
  have e : t ≤ 3*r := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 4/3)).mp
    rw [pow_mul]
    exact ht.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) r)
  have eu : (2:ℝ)^r ≤ 2 * (4/3)^t := by
    rw [pow_succ'] at hu
    exact hu.le.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  rw [div_pow,div_le_iff₀ (by positivity)] at ht
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)] at eu
  refine ⟨t,e,?_⟩
  rw [pow_mul]
  norm_num
  exact_mod_cast And.intro ht eu

lemma scaled_dyadic (hkm : k ≤ m) (ht : 2*t ≤ m)
    (h₁ : 2^(2*t) ≤ 2^(m-k)*3^t) (h₂ : 2^(m-k)*3^t ≤ 2*2^(2*t)) :
    2^k ≤ 3^t*2^(m-2*t) ∧ 3^t*2^(m-2*t) ≤ 2*2^k := by
  have e : (2^(m-k)*3^t)*2^k = (3^t*2^(m-2*t))*2^(2*t) := by
    rw [mul_comm (2^(m-k)),mul_assoc,mul_assoc,←pow_add,←pow_add,
      Nat.sub_add_cancel hkm,Nat.sub_add_cancel ht]
  have p : 0 < 2^(2*t) := by positivity
  constructor
  · apply Nat.le_of_mul_le_mul_right _ p
    rw [←e,mul_comm (2^k)]
    exact Nat.mul_le_mul_right _ h₁
  apply Nat.le_of_mul_le_mul_right _ p
  rw [←e,mul_assoc (2:ℕ) (2^k),mul_comm (2^k),←mul_assoc]
  exact Nat.mul_le_mul_right _ h₂

lemma Test.round_shift (p : Test M f) (w : ℕ)
    (hl : 2^k ≤ 3^t*2^(m-2*t)) (hr : 3^t*2^(m-2*t) ≤ 2*2^k) :
    |shifted f t (m-2*t) w - J f k w| ≤ 1 := by
  rw [abs_sub_comm]
  apply p.move_H (by positivity) (two_shift k w) (Nat.mul_le_mul_left _ (two_shift _ _)) hl hr
  · rw [pow_add,pow_add,←mul_assoc]
    exact Nat.mul_le_mul_right _ hl
  rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
  exact Nat.mul_le_mul_right _ hr

end
end CollatzVisits.Transfer
