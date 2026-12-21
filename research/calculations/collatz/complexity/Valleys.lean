import TilingBounds

/-!
# Local minima in the shortcut Collatz problem

Switching from an even input to an odd one gives a strict local minimum
on a positive trajectory. The period-one instance of the templates bound
therefore controls the number of local minima.
-/
open Finset
namespace CollatzPieces
open CollatzVisits

def valleys (x t : ℕ) : ℕ := ((range t).filter fun i =>
  T^[i+1] x < T^[i] x ∧ T^[i+1] x < T^[i+2] x).card

def switches (x t : ℕ) : ℕ :=
  ∑ i ∈ range t, if Even (T^[i] x) ↔ Even (T^[i+1] x) then 0 else 1

variable {x t : ℕ}

lemma switches_add (x a b : ℕ) : switches x (a+b) = switches x a + switches (T^[a] x) b := by
  unfold switches
  rw [sum_range_add]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm a i,show i+a+1=i+1+a by omega,
    Function.iterate_add_apply T i a,Function.iterate_add_apply T (i+1) a]

lemma switches_zero (h : switches x t = 0) : Even (T^[t] x) ↔ Even x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold switches at h
    rw [sum_range_succ] at h
    obtain ⟨hs,hn⟩ := Nat.add_eq_zero_iff.mp h
    split at hn
    · rename_i he
      exact he.symm.trans (ih hs)
    · contradiction

/-- The last step is allowed to end outside the set of inputs being
encoded, so the number on the right overcounts by at most one. -/
lemma tiling_of_switches (x t : ℕ) :
    ∃ n ≤ switches x t+1, Tiling 1 n x t := by
  classical
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    by_cases ht : t = 0
    · subst t; exact ⟨0,Nat.zero_le _,.nil⟩
    by_cases h : ∃ i < t, ¬(Even (T^[i] x) ↔ Even x)
    · let a := Nat.find h
      have ha : a < t ∧ ¬(Even (T^[a] x) ↔ Even x) := Nat.find_spec h
      have hp : 0 < a := by
        by_contra! he
        have hh := ha.2
        exact hh (by rw [Nat.eq_zero_of_le_zero he]; rfl)
      have hs : 0 < switches x a := Nat.pos_of_ne_zero fun e => ha.2 (switches_zero e)
      have hrep : Repeats x a 1 := by
        intro i hi
        rw [Nat.mod_one,Function.iterate_zero_apply]
        exact of_not_not fun hn => Nat.find_min h hi ⟨hi.trans ha.1,hn⟩
      obtain ⟨n,hn,q⟩ := ih (t-a) (by omega) (T^[a] x)
      have e := switches_add x a (t-a)
      rw [Nat.add_sub_of_le ha.1.le] at e
      refine ⟨n+1,by omega,?_⟩
      have r := Tiling.cons hp (by decide : 0 < 1) le_rfl hrep q
      rwa [Nat.add_sub_of_le ha.1.le] at r
    · refine ⟨1,by omega,.one (by omega) (by decide : 0 < 1) le_rfl ?_⟩
      intro i hi
      rw [Nat.mod_one,Function.iterate_zero_apply]
      exact of_not_not fun hn => h ⟨i,hi,hn⟩

lemma is_valley {y : ℕ} (hy : 0 < y) :
    (T y < y ∧ T y < T (T y)) ↔ (Even y ∧ ¬Even (T y)) := by
  have hp := T_pos hy
  by_cases h : Even y
  · have e := peel_even h
    by_cases h' : Even (T y)
    · have e' := peel_even h'
      simp [h,h']; omega
    · have e' := peel_odd h'
      simp [h,h']; omega
  · have e := peel_odd h
    simp [h]; omega

lemma switches_valleys (hx : 0 < x) (t : ℕ) :
    switches x t + (if Even x then 1 else 0) =
      2*valleys x t + (if Even (T^[t] x) then 1 else 0) := by
  induction t with
  | zero =>
    simp only [switches,valleys,card_filter,range_zero,sum_empty,Nat.mul_zero,zero_add,Function.iterate_zero_apply]
    by_cases h : Even x <;> simp only [h, if_true, if_false]
  | succ t ih =>
    have e : T^[t+1] x = T (T^[t] x) := Function.iterate_succ_apply' _ _ _
    have e' : T^[t+2] x = T (T^[t+1] x) := Function.iterate_succ_apply' _ _ _
    have hy : (T^[t+1] x < T^[t] x ∧ T^[t+1] x < T^[t+2] x) ↔
        (Even (T^[t] x) ∧ ¬Even (T^[t+1] x)) := by
      rw [e',e]
      exact is_valley (orbit_pos hx t)
    unfold switches valleys at *
    rw [card_filter] at ih ⊢
    rw [sum_range_succ,sum_range_succ]
    simp only [hy]
    by_cases h : Even (T^[t] x) <;> by_cases h' : Even (T^[t+1] x) <;>
      simp only [h,h',iff_true,iff_false,not_false_eq_true,
        not_true_eq_false,and_true,and_false,if_true,if_false] at * <;> omega

lemma Primitive.switches_eq (h : Primitive x t) : switches x t = 2*valleys x t := by
  have hh := switches_valleys h.pos t
  rw [h.back] at hh
  omega

/-- The number of local minima of a primitive shortcut cycle grows
faster than any constant times the logarithm of its period. -/
lemma ValuationBound.local_minima (h : ValuationBound) (A : ℕ) :
    ∃ H : ℕ, ∀ {x t : ℕ}, H < t → Primitive x t → A*Nat.log 2 t < valleys x t := by
  obtain ⟨H,hH⟩ := h.cycles (2*A+1) 0
  refine ⟨max 1 H,?_⟩
  intro x t ht hx
  obtain ⟨n,hn,q⟩ := tiling_of_switches x t
  rw [hx.switches_eq] at hn
  have hh := hH (lt_of_le_of_lt (le_max_right _ _) ht) hx q (by simp)
  have hl : 1 ≤ Nat.log 2 t :=
    Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  rw [Nat.add_mul,Nat.mul_assoc,one_mul] at hh
  omega

end CollatzPieces
