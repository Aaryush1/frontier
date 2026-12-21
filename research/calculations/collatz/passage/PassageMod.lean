import PassageBounds
/-!
# Time classes with arbitrary endpoint-dependent selections
-/
open Finset Real
namespace CollatzVisits.Passage
noncomputable section

def observe (m : ℕ) (W : Targets) : Entry → ℝ
  | none => 0
  | some (t,y) => if t%m ∈ W y then 1 else 0

def expected (m : ℕ) (W : Targets) : Entry → ℝ
  | none => 0
  | some (_,y) => (W y).card / (m:ℝ)

variable {m : ℕ} {W : Targets}

lemma shift_none (k : ℕ) : shift^[k] none = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,shift]

lemma shift_some (k t y : ℕ) : shift^[k] (some (t,y)) = some (t+k,y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,shift,add_assoc]

lemma observe_test (m : ℕ) (W : Targets) : Test (observe m W) := by
  rintro (_|⟨t,y⟩)
  · simp [observe]
  rw [observe]
  split <;> simp

lemma observe_period (m : ℕ) (W : Targets) (z : Entry) :
    observe m W (shift^[m] z) = observe m W z := by
  cases z with
  | none => rw [shift_none]
  | some z =>
    obtain ⟨t,y⟩ := z
    rw [shift_some,observe,observe,Nat.add_mod_right]

lemma rotating_sum (f : ℕ → ℝ) (m t : ℕ) :
    ∑ i ∈ range m,f ((t+i)%m) = ∑ i ∈ range m,f i := by
  induction t with
  | zero =>
    apply sum_congr rfl
    intro i hi
    rw [zero_add,Nat.mod_eq_of_lt (mem_range.mp hi)]
  | succ t ih =>
    have h := sum_range_sub (fun i => f ((t+i)%m)) m
    simp only [sum_sub_distrib,Nat.add_mod_right,add_zero,sub_self,sub_eq_zero] at h
    simp_rw [Nat.succ_add,Nat.add_succ] at h ⊢
    exact h.trans ih

lemma observe_avg (hm : 0 < m) (hw : ∀ y, W y ⊆ range m) (z : Entry) :
    ∑ r ∈ range m,observe m W (shift^[r] z) = m * expected m W z := by
  cases z with
  | none => simp [shift_none,observe,expected]
  | some z =>
    obtain ⟨t,y⟩ := z
    simp only [shift_some,observe,expected]
    rw [rotating_sum (fun j => if j ∈ W y then (1:ℝ) else 0) m t,
        ←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hw y),
        mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    simp

end
end CollatzVisits.Passage
