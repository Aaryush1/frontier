import ResidueSource

/-!
# Finite geometric recurrence for the Syracuse law
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {j : ℕ}

def folded (g : R3 j → ℝ) (x : R3 (j+1)) :=
  ∑ a ∈ Icc 1 (2*3^j), (2⁻¹:ℝ)^a * birth g (2^a*x)

def renew (g : R3 j → ℝ) (x : R3 (j+1)) :=
  (1 - (2⁻¹:ℝ)^(2*3^j))⁻¹ * folded g x

lemma folded_eq (g : R3 j → ℝ) (x : R3 (j+1)) :
    2 * folded g x - folded g (2*x) =
    (1 - (2⁻¹:ℝ)^(2*3^j)) * birth g (2*x) := by
  let P := 2*3^j
  let u : ℕ → ℝ := fun a ↦ -(2*((2⁻¹:ℝ)^a * birth g (2^a*x)))
  have ht := sum_Ico_sub u (show 1 ≤ P+1 by omega)
  rw [Ico_add_one_right_eq_Icc] at ht
  have he : u (P+1) - u 1 = (1-(2⁻¹:ℝ)^P)*birth g (2*x) := by
    unfold u P
    rw [pow_succ,pow_succ (2 : R3 (j+1)),period_two,one_mul,pow_one,pow_one]
    ring
  rw [he] at ht
  rw [←ht]
  unfold folded
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl (fun a _ ↦ ?_)
  dsimp [u]
  rw [pow_succ (2⁻¹:ℝ),pow_succ (2 : R3 (j+1)),mul_assoc _ (2 : R3 (j+1)) x]
  ring

lemma renew_eq (g : R3 j → ℝ) (x : R3 (j+1)) :
    2 * renew g x - renew g (2*x) = birth g (2*x) := by
  have h : 0 < 1 - (2⁻¹:ℝ)^(2*3^j) :=
    sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by positivity))
  unfold renew
  rw [mul_left_comm,←mul_sub,folded_eq g x,inv_mul_cancel_left₀ h.ne']

def doublePerm (j : ℕ) : Equiv.Perm (R3 j) :=
  ⟨fun x ↦ 2*x, halve, halve_double, double_halve⟩

lemma renew_balance (g : R3 j → ℝ) (u : R3 (j+1) → ℝ) :
    ∑ x : R3 (j+1), renew g x * (2*u x - u (halve x)) = ∑ v : R3 j, g v * u (grow v) := by
  have he := Equiv.sum_comp (doublePerm (j+1)) (fun x ↦ renew g x * u (halve x))
  change ∑ x : R3 (j+1), renew g (2*x) * u (halve (2*x)) = _ at he
  simp_rw [halve_double] at he
  simp only [mul_sub,sum_sub_distrib]
  rw [←he,←sum_sub_distrib,←birth_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [←renew_eq]
  ring

def Recursive (p : Law) : Prop :=
  p 0 0 = 1 ∧ ∀ j, p (j+1) = renew (p j)

lemma Recursive.balance {p : Law} (r : Recursive p) (j : ℕ) (u : R3 j → ℝ) :
    expectation p j (fun x ↦ 2*u x - u (halve x)) = landing p j u := by
  cases j with
  | zero =>
    have : Subsingleton (R3 0) := by unfold R3; rw [pow_zero]; infer_instance
    unfold expectation
    rw [sum_eq_single_of_mem 0 (mem_univ _) (fun y _ h ↦ False.elim (h (Subsingleton.elim y 0)))]
    dsimp only
    rw [Subsingleton.elim (halve (0 : R3 0)) 0,r.1,one_mul,landing]
    ring
  | succ j =>
    rw [expectation,r.2,renew_balance]
    rfl

end
end CollatzVisits.Transfer
