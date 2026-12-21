import JointClocks

/-!
# A maximum bound for the odd-count deviation up to a deadline
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

open scoped Classical
variable {H : ℝ} {n x : ℕ}

def Calm (H : ℝ) (n x : ℕ) : Prop := ∀ j ≤ n, (dev j x)^2 ≤ H^2

lemma calm_period (H : ℝ) (n x : ℕ) : Calm H n (2^n+x) ↔ Calm H n x := by
  have eq (j : ℕ) (hj : j ≤ n) : dev j (2^n+x) = dev j x := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [pow_add,dev,dev,(separate j x (2^d)).1]
  exact ⟨fun h j hj ↦ (eq j hj) ▸ h j hj,fun h j hj ↦ (eq j hj).symm ▸ h j hj⟩

def reserve (H : ℝ) (n x : ℕ) : ℝ :=
  if Calm H n x then (dev n x)^2 else H^2

lemma earlier (h : Calm H (n+1) x) : Calm H n x := fun j hj ↦ h j (by omega)

lemma reserve_bound (h : Calm H n x) : reserve H (n+1) x ≤ (dev (n+1) x)^2 := by
  unfold reserve
  split
  · exact le_rfl
  next he =>
    by_contra! bad
    apply he
    intro j hj
    rcases show j ≤ n ∨ j = n+1 by omega with h'|rfl
    · exact h j h'
    · exact bad.le

lemma reserve_step (H : ℝ) (n x : ℕ) :
    reserve H (n+1) x + reserve H (n+1) (2^n+x) ≤ 2*reserve H n x+2 := by
  by_cases h : Calm H n x
  · rw [show reserve H n x = (dev n x)^2 by simp [reserve,h],←variance_step]
    exact add_le_add (reserve_bound h) (reserve_bound ((calm_period _ _ _).mpr h))
  have h1 : ¬Calm H (n+1) x := fun g ↦ h (earlier g)
  have h2 : ¬Calm H (n+1) (2^n+x) :=
    fun g ↦ h ((calm_period _ _ _).mp (earlier g))
  rw [reserve,reserve,reserve,if_neg h1,if_neg h2,if_neg h]
  linarith

lemma reserve_total (H : ℝ) (n : ℕ) :
    ∑ x ∈ range (2^n), reserve H n x ≤ 2^n*(n:ℝ) := by
  induction n with
  | zero =>
    have h : Calm H 0 0 := by
      intro j hj
      rw [show j=0 by omega,dev,odds_zero]; simp [sq_nonneg]
    simp [reserve,h,dev]
  | succ n ih =>
    rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib]
    apply (sum_le_sum fun i _ ↦ reserve_step H n i).trans
    rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    linarith

theorem early_tail (H : ℝ) (n : ℕ) :
    (#((range (2^n)).filter (fun x ↦ ¬Calm H n x)) : ℝ)*H^2 ≤ 2^n*(n:ℝ) := by
  apply le_trans _ (reserve_total H n)
  rw [← nsmul_eq_mul,← sum_const, sum_filter]
  apply sum_le_sum
  intro i _
  by_cases h : Calm H n i
  · simp [reserve,h,sq_nonneg]
  simp [reserve,h]

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.early_tail
