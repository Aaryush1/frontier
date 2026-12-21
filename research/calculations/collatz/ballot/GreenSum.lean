import ShiftPrice

/-!
# The expected affine correction along nonnegative parity paths

At a time i, weight a path by 2^i/3^(Q_i). The bound factors into two
summable terms, one for each side of the marked time.
-/
open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

def charged (i t : ℕ) (f : Test) :=
  ∑ y ∈ range (2^t), loss (position i y) * payoff 0 t f y

lemma screened (t x : ℕ) (f : Test) :
    payoff 0 t f x = payoff 0 t (screen (gate 0) f) x := by
  by_cases h : live 0 t x
  · have hh : gate 0 (position t x) := by simpa [gate] using h _ le_rfl
    rw [payoff,payoff,if_pos h,if_pos h,screen,if_pos hh]
  simp [payoff,h]

lemma position_lift {i t : ℕ} (h : i ≤ t) (y : ℕ) :
    position i (2^t+y) = position i y := by
  have ht : odds i (2^t+y) = odds i y := by
    obtain ⟨u,hu⟩ := Nat.pow_dvd_pow 2 h
    rw [hu,(lift_block _ _ _).1]
  rw [position,position,ht]

lemma charged_step {i t : ℕ} (hi : i ≤ t) {f : Test} (hf : ∀ x, 0 ≤ f x) :
    charged i (t+1) f ≤ charged i t (mix p (screen (gate 0) f)) := by
  rw [charged,charged,pow_succ,mul_two,sum_range_add,←sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [position_lift hi,←mul_add,screened (t+1) y f,screened (t+1) (2^t+y) f]
  exact mul_le_mul_of_nonneg_left (pair_bound (f:=screen (gate 0) f)
    (fun x _ ↦ screen_nonneg _ hf x) t y) (exp_pos _).le

lemma charged_split (i n : ℕ) {f : Test} (hf : ∀ x, 0 ≤ f x) :
    charged i (i+n) f ≤ mean 0 i (fun s ↦ loss s * walk p gate n f s) := by
  induction n generalizing f with
  | zero =>
    apply le_of_eq
    rw [Nat.add_zero,charged,mean]
    apply sum_congr rfl
    intro y _
    unfold payoff
    split
    · rw [walk]
      ring
    ring
  | succ n ih =>
    rw [←Nat.add_assoc,walk_step]
    apply (charged_step (Nat.le_add_right _ _) hf).trans
    exact ih (mix_nonneg p_balanced (screen_nonneg _ hf))

lemma mean_mul (t : ℕ) (f : Test) (c : ℝ) :
    mean 0 t (fun s ↦ c*f s) = c * mean 0 t f := by
  unfold mean
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  unfold payoff
  split <;> ring

lemma pay_end {m y : ℕ} (h : live 0 m y) : payoff 0 m terminal y = (R^m)⁻¹ := by
  have hs : -17 ≤ position m y := by linarith [h _ le_rfl]
  rw [payoff,if_pos h,terminal,if_pos hs,mul_assoc,←exp_add,
      show theta*position m y + -theta*position m y = 0 by ring,exp_zero,mul_one]

lemma live_fenced {m y : ℕ} (h : live 0 m y) : safe m m y := by
  intro i hi
  exact ⟨by unfold wing;linarith [h i hi,wall_pos i],
    by unfold wing;linarith [h i hi,wall_pos (m-i)]⟩

lemma mean_end (i : ℕ) : mean 0 i terminal ≤ price / weight (3/2) i := by
  have hu : mean 0 i terminal ≤ ((bridges i).card:ℝ) / R^i := by
    have hr := R_pos
    rw [mean,div_eq_mul_inv,←nsmul_eq_mul,←sum_const,bridges,sum_filter]
    apply sum_le_sum
    intro y _
    by_cases h : live 0 i y
    · rw [pay_end h,if_pos (live_fenced h)]
    rw [payoff,if_neg h]
    split <;> positivity
  apply hu.trans
  have hv := bridge_cost i
  have hr := R_pos
  rw [rate] at hv
  rw [le_div_iff₀ (weight_pos _ _),div_mul_eq_mul_div,mul_comm]
  rw [div_mul_eq_mul_div] at hv
  exact hv

lemma charged_bound (i n : ℕ) :
    charged i (i+n) terminal ≤
      34*price^2 * ((weight (3/2) i)⁻¹ * (weight (3/2) n)⁻¹) := by
  let H := 34*price / weight (3/2) n
  have hL : 0 < H := div_pos (mul_pos (by norm_num) price_pos) (weight_pos _ _)
  apply (charged_split i n terminal_nonneg).trans
  have hh (s : ℝ) (hs : -(0:ℝ) ≤ s) :
      loss s * walk p gate n terminal s ≤ H * terminal s := by
    rw [neg_zero] at hs
    have h1 := mul_le_mul_of_nonneg_left (walk_bound n hs) (show 0 ≤ loss s from (exp_pos _).le)
    have h2 := mul_le_mul_of_nonneg_left (loss_terminal hs) price_pos.le
    rw [show H=34*price / weight (3/2) n from rfl, div_mul_eq_mul_div,
      le_div_iff₀ (weight_pos _ _)]
    linarith only [h1,h2]
  apply (mean_mono hh i).trans
  rw [mean_mul]
  apply (mul_le_mul_of_nonneg_left (mean_end i) hL.le).trans_eq
  unfold H
  ring

end
end CollatzVisits.Critical.Edge.Ballot
