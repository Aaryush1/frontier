import PassageSeparate
/-!
# Lower bounds for the width of the first-entry histogram inside a window
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

variable {N M s m B : ℕ}

lemma absorb_loss (hs : 1024 ≤ s) :
    260*(s:ℝ)*exp (-(s:ℝ)/48) ≤ 1 := by
  have hl : (1024:ℝ) ≤ s := by exact_mod_cast hs
  have he : (s:ℝ)/960+1 ≤ exp ((s:ℝ)/960) := add_one_le_exp _
  have h₂ : 2 ≤ exp ((s:ℝ)/960) := by linarith
  have hp := pow_le_pow_left₀ (by norm_num) h₂ 19
  have hu := mul_le_mul hp he (by positivity) (by positivity)
  rw [←pow_succ,←exp_nat_mul,
    show ((19+1:ℕ):ℝ)*((s:ℝ)/960) = (s:ℝ)/48 by push_cast;ring] at hu
  rw [neg_div,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith

lemma retain_error (hs : 1024 ≤ s) {d : ℕ} (hd : 0 < d) (hu : d ≤ s) :
    20*exp (-(s:ℝ)/48) ≤ retain d (50*s) := by
  apply le_trans _ (le_max_left _ _)
  have hp : 0 < s := by omega
  have h : √((d:ℝ)^2+3*↑(50*s:ℕ)) ≤ 13*s := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    push_cast
    have hl : (1:ℝ) ≤ s := by exact_mod_cast hp
    have hd' : (d:ℝ) ≤ s := by exact_mod_cast hu
    nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  linarith [absorb_loss hs,show (1:ℝ) ≤ d by exact_mod_cast hd]

theorem width_lower (h : Band N M s) (hs : 1024 ≤ s) (hm : m ≤ s) (hb : B < m) :
    (N:ℝ) * ↑(m-B:ℕ) ≤
      2 * √((↑(m-B:ℕ):ℝ)^2+150*s) * (spread N M (2^m) B).card := by
  have h₁ := window_separation h hm hb.le
  have h₂ := mul_le_mul_of_nonneg_left
    (retain_error hs (Nat.sub_pos_of_lt hb) (by omega)) (Nat.cast_nonneg (α:=ℝ) N)
  have h₃ : (N:ℝ)*retain (m-B) (50*s) ≤ 2*(spread N M (2^m) B).card := by linarith
  have h₄ := (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg (α:=ℝ) N)).trans h₃
  have hd : 0 < m-B := by omega
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)] at h₄
  rw [Nat.cast_mul,Nat.cast_ofNat,←mul_assoc (3:ℝ),show (3:ℝ)*50=150 by norm_num] at h₄
  linarith

theorem width_exponential (h : Band N M s) (hm : m ≤ s) (hb : B ≤ m) :
    (N:ℝ) * (1-exp (-(↑(m-B:ℕ):ℝ)^2/(100*s))) ≤
      (spread N M (2^m) B).card + 10*N*exp (-(s:ℝ)/48) := by
  have he := window_separation h hm hb
  have hl := (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg (α:=ℝ) N)).trans he
  rwa [Nat.cast_mul,Nat.cast_ofNat,←mul_assoc (2:ℝ),show (2:ℝ)*50=100 by norm_num] at hl

end
end CollatzVisits.Passage
