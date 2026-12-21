import Sparse

/-!
# Digit sums and a binary potential for the shortcut dynamics

Subtracting one before taking the binary digit sum makes the potential
decrease exactly by one at even inputs. At an odd input it can at most
double after adding a small constant. In particular an initially odd
binary-sparse integer cannot have arbitrarily long initial paths with a
bounded number of odd steps.
-/

namespace CollatzAlphabet.Digits
open CollatzVisits Finset

def weight (b x : ℕ) : ℕ := (Nat.digits b x).sum

theorem as_powers {b : ℕ} (hb : 1 < b) (x : ℕ) :
    ∃ e : Fin (weight b x) → ℕ, x = ∑ i, b^(e i) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      rw [show weight b 0 = 0 by simp [weight]]
      exact ⟨0,by simp⟩
    have hl : x/b < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) hb
    obtain ⟨e,he⟩ := ih _ hl
    rw [weight,Nat.digits_def' hb (Nat.pos_of_ne_zero hx),List.sum_cons]
    refine ⟨Fin.append (fun _ : Fin (x%b) => (0:ℕ)) (fun i => e i+1),?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,pow_zero,pow_succ',← mul_sum,sum_const,
      card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    change x = x%b + b * (∑ i, b^(e i))
    rw [← he,Nat.mod_add_div]

lemma binary_step (n : ℕ) : weight 2 n = n%2 + weight 2 (n/2) := by
  by_cases h : n = 0
  · simp [h]
  rw [weight,Nat.digits_def' (by decide : 1 < 2) (Nat.pos_of_ne_zero h),List.sum_cons]
  rfl

lemma binary_add (n m : ℕ) : weight 2 (n+m) ≤ weight 2 n + weight 2 m := by
  by_cases hn : n = 0
  · simp [hn]
  by_cases hm : m = 0
  · simp [hm]
  have hi := binary_add (n/2) (m/2)
  rw [binary_step (n+m),binary_step n,binary_step m]
  by_cases h : n%2 + m%2 < 2
  · rw [show (n+m)/2 = n/2 + m/2 by omega]
    omega
  have hj := binary_add (n/2+m/2) 1
  have ho : weight 2 1 = 1 := by decide
  rw [show (n+m)/2 = n/2 + m/2 + 1 by omega]
  omega
termination_by n+m
decreasing_by all_goals omega

lemma binary_double (n : ℕ) : weight 2 (2*n) = weight 2 n := by
  rw [binary_step (2*n),show 2*n%2 = 0 by omega,show 2*n/2 = n by omega,zero_add]

def potential (x : ℕ) := weight 2 (x-1) + 2

lemma potential_even {x : ℕ} (hx : 0 < x) (he : Even x) :
    potential (T x) + 1 = potential x := by
  have h := peel_even he
  rw [potential,potential,binary_step (x-1),show (x-1)%2 = 1 by omega,
    show (x-1)/2 = T x-1 by omega]
  omega

lemma potential_odd {x : ℕ} (he : ¬Even x) :
    potential (T x) + 1 ≤ 2*potential x := by
  have h := peel_odd he
  rw [potential,potential,← binary_double (T x-1),
    show 2*(T x-1) = 2*(x-1)+(x-1)+2 by omega]
  have hh := binary_add (2*(x-1)+(x-1)) 2
  have hi := binary_add (2*(x-1)) (x-1)
  rw [binary_double] at hi
  have : weight 2 2 = 1 := by decide
  omega

lemma potential_start {x : ℕ} (he : ¬Even x) : potential x = weight 2 x + 1 := by
  rw [Nat.even_iff] at he
  rw [potential,binary_step (x-1),binary_step x,show (x-1)/2 = x/2 by omega]
  omega

lemma orbit_cost {x : ℕ} (hx : 0 < x) (t : ℕ) :
    potential (T^[t] x) + t ≤ 2^(odds t x)*potential x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hp : 0 < T^[t] x := by
      clear ih
      induction t with
      | zero => exact hx
      | succ t ht => rw [Function.iterate_succ_apply']; exact T_pos ht
    rw [Function.iterate_succ_apply',odds_last]
    split
    next he =>
      rw [add_zero]
      have := potential_even hp he
      omega
    next he =>
      rw [pow_succ',mul_assoc]
      have := potential_odd he
      omega

theorem binary_cost {x : ℕ} (he : ¬Even x) (t : ℕ) :
    t ≤ 2^(odds t x)*(weight 2 x+1) := by
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; exact he (by simp))
  rw [← potential_start he]
  exact (Nat.le_add_left _ _).trans (orbit_cost hx t)

end CollatzAlphabet.Digits
