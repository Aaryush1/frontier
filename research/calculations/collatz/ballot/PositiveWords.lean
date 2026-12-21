import PeakLower

/-!
# Counting parity words that stay strictly above the drift line

This adapts the integer ballot recurrence from the reachability argument
to the slope p = log 2 / log 3.
-/
open Finset Real
open scoped Classical
namespace CollatzVisits.Critical.Edge.Ballot
noncomputable section

def stays (t n : ℕ) := ∀ j : ℕ, 0 < j → j ≤ t → p*j < (odds j n:ℝ)

def exactStays (t q : ℕ) :=
  (range (2^t)).filter (fun n ↦ stays t n ∧ odds t n=q)

lemma stays_prefix {t n : ℕ} (h : stays (t+1) n) : stays t n :=
  fun j hj ht ↦ h j hj (by omega)

lemma stays_extend (t n : ℕ) :
    stays (t+1) n ↔ stays t n ∧ p*↑(t+1 : ℕ) < (odds (t+1) n:ℝ) := by
  refine ⟨fun h ↦ ⟨stays_prefix h,h _ (by omega) le_rfl⟩,?_⟩
  rintro ⟨h,h'⟩ j hj ht
  rcases eq_or_lt_of_le ht with rfl|hlt
  · exact h'
  exact h j hj (by omega)

lemma stays_lift (t n : ℕ) : stays t (2^t+n) ↔ stays t n := by
  have he (j : ℕ) (hj : j ≤ t) : odds j (2^t+n) = odds j n := by
    rw [← Nat.add_sub_of_le hj, pow_add]
    exact (lift_block _ _ _).1
  constructor
  · intro h j hj ht
    rw [← he j ht]
    exact h j hj ht
  intro h j hj ht
  rw [he j ht]
  exact h j hj ht

lemma stays_pair (t q n : ℕ) (hq : p*↑(t+1 : ℕ) < (↑(q+1 : ℕ):ℝ)) :
    (if stays (t+1) n ∧ odds (t+1) n=q+1 then 1 else 0) +
    (if stays (t+1) (2^t+n) ∧ odds (t+1) (2^t+n)=q+1 then 1 else 0) =
    (if stays t n ∧ odds t n=q then 1 else 0) +
    (if stays t n ∧ odds t n=q+1 then 1 else 0) := by
  obtain ⟨he,hf⟩ := lift_block t 1 n
  simp only [mul_one] at he hf
  have hflip : Even (T^[t] (2^t+n)) ↔ ¬Even (T^[t] n) := by
    rw [hf, Nat.even_iff, Nat.even_iff]
    have hh : Odd (3^(odds t n)) := Odd.pow (by decide)
    rw [Nat.odd_iff] at hh
    omega
  have hh (k : ℕ) : ((p*↑(t+1 : ℕ) < (k:ℝ)) ∧ k=q+1) ↔ k=q+1 :=
    ⟨And.right,fun e ↦ ⟨e.symm ▸ hq,e⟩⟩
  simp only [stays_extend t,and_assoc,hh]
  simp only [ stays_lift, odds_last, he, hflip]
  by_cases hp : stays t n
  · by_cases hh : Even (T^[t] n)
    · simp only [hp,hh,not_true,if_true,if_false, true_and,add_zero]
      split_ifs <;> omega
    simp only [hp,hh,not_false_eq_true,if_true,if_false,true_and,add_zero]
    split_ifs <;> omega
  simp [hp]

lemma recur (t q : ℕ) (hq : p*↑(t+1 : ℕ) < (↑(q+1 : ℕ):ℝ)) :
    (exactStays (t+1) (q+1)).card = (exactStays t q).card + (exactStays t (q+1)).card := by
  have hs (j r : ℕ) : (exactStays j r).card =
      ∑ n ∈ range (2^j), if stays j n ∧ odds j n=r then 1 else 0 := by simp [exactStays]
  rw [hs,hs,hs]
  rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl (fun n _ ↦ stays_pair t q n hq)

lemma ballot (t q : ℕ) :
    (q:ℝ)*t.choose q ≤ t*(p*t.choose q + (exactStays t q).card) := by
  induction t generalizing q with
  | zero => cases q <;> simp
  | succ t ih =>
    by_cases hq : p*↑(t+1:ℕ) < (q:ℝ)
    · cases q with
      | zero =>
        have hh := mul_nonneg p_pos.le (Nat.cast_nonneg (α:=ℝ) (t+1))
        rw [Nat.cast_zero] at hq
        linarith
      | succ q =>
        have hc : ((q:ℝ)+1)*(t.choose q + (t.choose (q+1):ℝ)) =
            ((t:ℝ)+1)*t.choose q := by
          have hv : (q+1)*(t.choose q + t.choose (q+1)) = (t+1)*t.choose q := by
            rw [← Nat.choose_succ_succ,mul_comm,← Nat.add_one_mul_choose_eq]
          exact_mod_cast hv
        have hu : (t.choose q:ℝ) ≤ p*(t.choose q + (t.choose (q+1):ℝ)) +
            ((exactStays t q).card + ((exactStays t (q+1)).card:ℝ)) := by
          by_cases ht : t=0
          · subst t
            have hz (n : ℕ) : stays 0 n := fun j hj hu ↦ by omega
            cases q with
            | zero => simp [exactStays,hz,p_pos.le]
            | succ q => simp [exactStays,hz]
          apply le_of_mul_le_mul_left _ (by exact_mod_cast Nat.pos_of_ne_zero ht : (0:ℝ) < t)
          have hh := ih (q+1)
          rw [Nat.cast_add,Nat.cast_one] at hh
          linarith [ih q]
        rw [recur t q hq,Nat.choose_succ_succ]
        push_cast
        rw [hc]
        exact mul_le_mul_of_nonneg_left hu (by positivity)
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt hq)
      (Nat.cast_nonneg (α:=ℝ) ((t+1).choose q))
    exact hh.trans (by
      rw [mul_comm p,mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (Nat.cast_nonneg _))

lemma ballot_lower (m : ℕ) :
    (m.choose (target m):ℝ) ≤ 2 * m * (exactStays m (target m)).card := by
  have hh := mul_le_mul_of_nonneg_right (target_lower m).le
    (Nat.cast_nonneg (α:=ℝ) (m.choose (target m)))
  linarith [ballot m (target m)]

theorem positive_many {m : ℕ} (hm : 2 ≤ m) :
    R^m ≤ 400*weight (3/2) m * (exactStays m (target m)).card := by
  apply (choose_lower hm).trans
  have hh := mul_le_mul_of_nonneg_left (ballot_lower m)
    (show 0 ≤ 200*√((m:ℝ)+8) by positivity)
  apply hh.trans
  rw [weight_sqrt,pow_succ,sq_sqrt (by positivity)]
  linarith [show 0 ≤ √((m:ℝ)+8)*(exactStays m (target m)).card by positivity]

lemma stays.nonneg {t n : ℕ} (h : stays t n) {j : ℕ} (hj : j ≤ t) : 0 ≤ position j n := by
  rcases eq_or_ne j 0 with rfl|he
  · simp [position]
  exact sub_nonneg.mpr (h j (Nat.pos_of_ne_zero he) hj).le

lemma stays.safe {m n : ℕ} (h : stays m n) : Edge.safe m m n := by
  intro i hi
  have hs := h.nonneg hi
  exact ⟨by unfold wing;linarith [wall_pos i],by unfold wing;linarith [wall_pos (m-i)]⟩

theorem positive_upper (m : ℕ) :
    rate m * (((range (2^m)).filter (stays m)).card:ℝ) ≤ 125*bridgePrice + 1000 := by
  have hh : (range (2^m)).filter (stays m) ⊆ bridges m := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.safe⟩
  exact le_trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card hh)) (rate_pos m).le) (bridge_cost _)

end
end CollatzVisits.Critical.Edge.Ballot

#print axioms CollatzVisits.Critical.Edge.Ballot.positive_many
#print axioms CollatzVisits.Critical.Edge.Ballot.positive_upper
