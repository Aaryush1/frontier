import Endpoint

/-!
# A lower bound near the tilted mean

The identity for test functions is the binomial detailed-balance identity.
It gives the variance estimate without an asymptotic formula for factorials.
-/
open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

def a := p / (1-p)
def term (m q : ℕ) : ℝ := (m.choose q:ℝ)*a^q

lemma a_pos : 0 < a := div_pos p_pos other_pos
lemma a_min : 1 ≤ a := (le_div_iff₀ other_pos).mpr (by linarith [p_range.1])
lemma a_max : a ≤ 2 := (div_le_iff₀ other_pos).mpr (by linarith [p_range.2])

lemma term_nonneg (m q : ℕ) : 0 ≤ term m q :=
  mul_nonneg (Nat.cast_nonneg _) (pow_pos a_pos _).le

lemma total (m : ℕ) : ∑ q ∈ range (m+1), term m q = (a+1)^m := by
  rw [add_pow]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [term,mul_comm]

lemma ratio_id {q m : ℕ} (hq : q ≤ m) :
    term m (q+1) * ((q:ℝ)+1) * (1-p) = term m q * ((m:ℝ)-q) * p := by
  have he := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq m q)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hq] at he
  have ha : a*(1-p) = p := div_mul_cancel₀ p other_pos.ne'
  rw [term,term,pow_succ]
  linear_combination (a^q * (a*(1-p))) * he + ((m.choose q:ℝ)*a^q*(m-q)) * ha

lemma stein (m : ℕ) (f : ℕ → ℝ) :
    (∑ q ∈ range (m+1), term m q * ((m:ℝ)-q) * p * f (q+1)) =
      ∑ q ∈ range (m+1), term m q * q * (1-p) * f q := by
  have hh := sum_congr (s₁:=range (m+1)) (s₂:=range (m+1)) rfl
    (fun q hq ↦ congrArg (fun z ↦ z * f (q+1))
      (ratio_id (m:=m) (q:=q) (Nat.le_of_lt_succ (mem_range.mp hq))))
  rw [←hh]
  let g (q : ℕ) := term m q * q * (1-p) * f q
  have he : ∑ q ∈ range (m+1), g (q+1) = ∑ q ∈ range (m+1), g q := by
    have h1 := sum_range_succ' g (m+1)
    rw [sum_range_succ] at h1
    have h0 : g 0 = 0 := by simp [g]
    have hm : g (m+1) = 0 := by simp [g,term]
    rw [h0,hm,add_zero,add_zero] at h1
    exact h1.symm
  simpa only [g,Nat.cast_add,Nat.cast_one] using he

lemma variance (m : ℕ) :
    (∑ q ∈ range (m+1), term m q * ((q:ℝ)-m*p)^2) ≤ (m:ℝ)*(a+1)^m := by
  let f (q : ℕ) := (q:ℝ)-m*p
  have hh := stein m f
  calc
    _ = ∑ q ∈ range (m+1), (term m q * ((m:ℝ)-q) * p
          + term m q * q * (1-p) * f q
          - term m q * ((m:ℝ)-q) * p * f (q+1)) := by
      refine sum_congr rfl fun q _ ↦ ?_
      unfold f
      push_cast
      ring
    _ = ∑ q ∈ range (m+1), term m q * ((m:ℝ)-q) * p := by
      rw [sum_sub_distrib,sum_add_distrib,hh,add_sub_cancel_right]
    _ ≤ ∑ q ∈ range (m+1), term m q * m := by
      apply sum_le_sum
      intro q _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (term_nonneg _ _)
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) p_pos.le,
        mul_le_mul_of_nonneg_left p_small.le (Nat.cast_nonneg (α:=ℝ) m)]
    _ = _ := by rw [←sum_mul,total,mul_comm]

def central (m : ℕ) := ⌊((m:ℝ)+1)*p⌋₊

lemma lower_c (m : ℕ) : (central m:ℝ) ≤ ((m:ℝ)+1)*p :=
  Nat.floor_le (mul_nonneg (by positivity) p_pos.le)

lemma upper_c (m : ℕ) : ((m:ℝ)+1)*p < central m+1 := Nat.lt_floor_add_one _

lemma central_le (m : ℕ) : central m ≤ m := by
  have hh := lower_c m
  have hu : (central m:ℝ) < m+1 := hh.trans_lt
    (by nlinarith [mul_lt_mul_of_pos_left p_small (by positivity : (0:ℝ) < m+1)])
  exact Nat.le_of_lt_succ (by exact_mod_cast hu)

lemma increasing {q m : ℕ} (h : q < central m) : term m q ≤ term m (q+1) := by
  have hh : (q:ℝ)+1 ≤ (m+1)*p :=
    le_trans (by exact_mod_cast h : (q:ℝ)+1 ≤ central m) (lower_c m)
  apply le_of_mul_le_mul_right _ other_pos
  apply le_of_mul_le_mul_right _ (show 0 < (q:ℝ)+1 by positivity)
  rw [mul_right_comm _ (1-p),mul_right_comm _ (1-p),ratio_id (h.le.trans (central_le m)),
    mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (term_nonneg _ _)

lemma decreasing {q m : ℕ} (h : central m ≤ q) (hq : q ≤ m) : term m (q+1) ≤ term m q := by
  have hh := upper_c m
  have hx : (central m:ℝ) ≤ q := by exact_mod_cast h
  apply le_of_mul_le_mul_right _ other_pos
  apply le_of_mul_le_mul_right _ (show 0 < (q:ℝ)+1 by positivity)
  rw [mul_right_comm _ (1-p),mul_right_comm _ (1-p),ratio_id hq,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (term_nonneg _ _)

lemma largest {q m : ℕ} (hq : q ≤ m) : term m q ≤ term m (central m) := by
  rcases le_total q (central m) with h|h
  · have aux (c : ℕ) (hc : q ≤ c) (ht : c ≤ central m) : term m q ≤ term m c := by
      induction c, hc using Nat.le_induction with
      | base => exact le_rfl
      | succ n _ ih => exact (ih (by omega)).trans (increasing (by omega))
    exact aux _ h le_rfl
  induction q, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    exact (decreasing hn (by omega)).trans (ih (by omega))

end
end CollatzVisits.Critical.Edge.Ballot
