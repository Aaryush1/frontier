import Valleys

/-!
# A loss at every parity valley

We use x+1 as height. On positive inputs an odd step multiplies this
height by 3/2, and an even step multiplies it by at most 2/3. The
number of valleys on the whole word controls the number of factors of
3/2 that must be saved at an arbitrary cut.
-/
namespace CollatzPieces
open CollatzVisits Finset

variable {x t : ℕ}

lemma no_fixed {x : ℕ} (hx : 0 < x) : T x ≠ x := by
  by_cases he : Even x
  · have := peel_even he; omega
  have := peel_odd he; omega

lemma no_short_one (hx : 0 < x) : NoShort 1 x := by
  intro i p hp hP
  obtain rfl : p = 1 := by omega
  exact no_fixed (orbit_pos hx _)

lemma odds_add (x i j : ℕ) : odds (i+j) x = odds i x + odds j (T^[i] x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc,odds_last,ih,odds_last j,Nat.add_comm i j,
      Function.iterate_add_apply]
    omega

lemma valleys_add (hx : 0 < x) (i j : ℕ) :
    valleys x (i+j) = valleys x i + valleys (T^[i] x) j := by
  have h1 := switches_valleys hx (i+j)
  have h2 := switches_valleys hx i
  have h3 := switches_valleys (orbit_pos hx i) j
  rw [switches_add] at h1
  rw [← Function.iterate_add_apply,Nat.add_comm j i] at h3
  omega

lemma valleys_both (hx : 0 < x) (t : ℕ) :
    valleys x t + odds t x ≤ t ∧
    valleys x t ≤ odds t x + (if Even (T^[t] x) then 0 else 1) := by
  induction t with
  | zero =>
    have he : valleys x 0 = 0 := by rw [valleys,range_zero,filter_empty,card_empty]
    rw [he,odds_zero]
    omega
  | succ t ih =>
    have h1 := switches_valleys hx t
    have h2 := switches_valleys hx (t+1)
    rw [odds_last]
    rw [switches, sum_range_succ] at h2
    rw [switches] at h1
    by_cases h : Even (T^[t] x) <;> by_cases h' : Even (T^[t+1] x) <;>
      simp only [h,h',iff_true,iff_false,not_true_eq_false,
        if_true,if_false] at ih h1 h2 ⊢ <;> omega

/-- Every positive trajectory, including one entering a cycle, has
more than A log₂ t local minima for sufficiently long prefixes whose
start uses at most D times the bit length of t. -/
lemma ValuationBound.frequent (h : ValuationBound) (A D : ℕ) :
    ∃ H : ℕ, ∀ {x t : ℕ}, H < t → 0 < x →
      x ≤ 2^(D*(Nat.log 2 t+1)) → A*Nat.log 2 t < valleys x t := by
  obtain ⟨H,hH⟩ := h.templates (2*A+2) 0 D
  refine ⟨max 1 H,?_⟩
  intro x t ht hx hbits
  obtain ⟨n,hn,q⟩ := tiling_of_switches x t
  have hh := hH (lt_of_le_of_lt (le_max_right _ _) ht) q ((no_short_one hx).within t)
    hbits (by simp)
  have hl : 1 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  have hs := switches_valleys hx t
  rw [Nat.add_mul,Nat.mul_assoc 2 A] at hh
  split at hs <;> split at hs <;> omega

abbrev ratio : ℚ := 3/2

lemma ratio_pos : 0 < ratio := by norm_num [ratio]
lemma ratio_ge : 1 ≤ ratio := by norm_num [ratio]

private lemma odd_climb {n : ℕ} (h : ¬Even n) :
    (T n:ℚ)+1 = ratio * (n+1:ℚ) := by
  have he : (2:ℚ)*T n = 3*(n:ℚ)+1 := by exact_mod_cast peel_odd h
  unfold ratio; linarith

private lemma even_drop {n : ℕ} (hn : 0 < n) (h : Even n) :
    ratio * ((T n:ℚ)+1) ≤ (n+1:ℚ) := by
  have he : (2:ℚ)*T n = n := by exact_mod_cast peel_even h
  have hi : (1:ℚ) ≤ T n := by exact_mod_cast T_pos hn
  unfold ratio; linarith

lemma climb (hx : 0 < x) (t : ℕ) :
    ratio^(t - odds t x) * ((T^[t] x:ℚ)+1) ≤ ratio^(odds t x) * ((x:ℚ)+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hb := odds_le t x
    rw [odds_last,Function.iterate_succ_apply']
    by_cases h : Even (T^[t] x)
    · rw [if_pos h,Nat.add_zero (odds t x), show t+1-odds t x = t-odds t x+1 by omega,
        pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (even_drop (orbit_pos hx t) h)
        (pow_nonneg ratio_pos.le _)).trans ih
    rw [if_neg h, Nat.add_sub_add_right, pow_succ ratio (odds t x),odd_climb h,
      mul_left_comm, mul_comm _ ratio, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih ratio_pos.le

lemma climb_at_cut (hx : 0 < x) {j : ℕ} (hj : j ≤ t) :
    ratio^(valleys x t) * ((T^[j] x:ℚ)+1) ≤ ratio^(odds t x+1) * ((x:ℚ)+1) := by
  have he : valleys x t + odds j x ≤ odds t x+1+(j-odds j x) := by
    have h1 := (valleys_both hx j).1
    have h2 := (valleys_both (orbit_pos hx j) (t-j)).2
    have hv := valleys_add hx j (t-j)
    have ho := odds_add x j (t-j)
    rw [Nat.add_sub_of_le hj] at hv ho
    split at h2 <;> omega
  have hle : odds j x ≤ odds t x := by
    have u := odds_add x j (t-j)
    rw [Nat.add_sub_of_le hj] at u
    omega
  let d := odds t x+1-odds j x
  have he' : valleys x t ≤ d + (j-odds j x) := by unfold d; omega
  calc
    _ ≤ ratio^(d+(j-odds j x)) * ((T^[j] x:ℚ)+1) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ratio_ge he') (by positivity)
    _ ≤ ratio^d * (ratio^(odds j x) * ((x:ℚ)+1)) := by
      rw [pow_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left (climb hx j) (pow_nonneg ratio_pos.le _)
    _ = _ := by rw [← mul_assoc,← pow_add,show d + odds j x = odds t x + 1 by unfold d; omega]

end CollatzPieces
