import WindowCoins
import WindowSpread
/-!
# Selecting distinct final heights from the binomial marginals

Choose a representative at each height j = 0,...,m. Select it if its
new odd count equals r. At the two extreme heights also allow the lower
and upper tails respectively. The selected outputs are pairwise distinct.
Averaging the selected count gives 1 + m times the binomial mass at r.
-/
open Finset Real
namespace CollatzVisits.Windows
noncomputable section

def chosen (m r j v : ℕ) := (j = 0 ∨ r ≤ v) ∧ (j = m ∨ v ≤ r)

instance (m r j v : ℕ) : Decidable (chosen m r j v) := by unfold chosen; infer_instance

def credit (m r j v : ℕ) : ℝ := if chosen m r j v then 1 else 0

lemma credit_sum (m r v : ℕ) :
    ∑ j ∈ range (m+1), credit m r j v = 1 + m * (if v = r then (1:ℝ) else 0) := by
  rcases lt_trichotomy v r with h | h | h
  · have he (j : ℕ) : credit m r j v = if j = 0 then 1 else 0 := by
      by_cases hj : j = 0
      · rw [credit,if_pos (by unfold chosen;omega),if_pos hj]
      rw [credit,if_neg (by unfold chosen;omega),if_neg hj]
    simp [he,h.ne]
  · have he (j : ℕ) : credit m r j v = 1 := by rw [credit,if_pos (by unfold chosen;omega)]
    simp only [he]
    simp [h,add_comm]
  have he (j : ℕ) : credit m r j v = if j = m then 1 else 0 := by
    by_cases hj : j = m
    · rw [credit,if_pos (by unfold chosen;omega),if_pos hj]
    rw [credit,if_neg (by unfold chosen;omega),if_neg hj]
  simp [he,h.ne']

lemma credit_average (m r n : ℕ) (p : ℕ → Label) :
    ∑ i ∈ range (2^n), ∑ j ∈ range (m+1), credit m r j (odds n (value i (p j))) =
      2^n + m * (n.choose r:ℝ) := by
  have h (j : ℕ) : ∑ i ∈ range (2^n), credit m r j (odds n (value i (p j))) =
      ∑ i ∈ range (2^n), credit m r j (odds n (value i (0,0))) :=
    (coin_sum n (p j) (credit m r j)).trans (coin_sum n (0,0) (credit m r j)).symm
  rw [sum_comm]
  simp_rw [h]
  rw [sum_comm]
  simp_rw [credit_sum]
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one,
    coin_sum n (0,0) (fun v => if v = r then 1 else 0),coin_at]
  push_cast
  rfl

lemma selected_lt {m r i n j k : ℕ} {p q : Label}
    (hj : p.1 = j) (hk : q.1 = k) (ho : j < k) (hm : k ≤ m)
    (hp : chosen m r j (odds n (value i p))) (hq : chosen m r k (odds n (value i q))) :
    (record n i p).1 < (record n i q).1 := by
  unfold chosen at hp hq
  simp only [record]
  omega

variable {m : ℕ} {B : Family}

lemma credit_le (r n i : ℕ) (p : ℕ → Label) (hp : ∀ j ≤ m, p j ∈ B ∧ (p j).1 = j) :
    ∑ j ∈ range (m+1), credit m r j (odds n (value i (p j))) ≤
      (population n i B:ℝ) := by
  simp only [credit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun j => record n i (p j))
  · intro j hj
    exact mem_image_of_mem _ (hp j (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hj).1))).1
  intro j hj k hk he
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  have hu := Nat.le_of_lt_succ (mem_range.mp hj)
  have hv := Nat.le_of_lt_succ (mem_range.mp hk)
  have eq := congrArg Prod.fst he
  rcases lt_trichotomy j k with ho | ho | ho
  · exact False.elim ((selected_lt (hp j hu).2 (hp k hv).2 ho hv hj' hk').ne eq)
  · exact ho
  exact False.elim ((selected_lt (hp k hv).2 (hp j hu).2 ho hu hk' hj').ne eq.symm)

lemma wide.select (h : wide 0 m B) (n r : ℕ) :
    (m:ℝ) * (n.choose r:ℝ) ≤ 2^n * batch n (seen excess) B := by
  choose! p hp hq using h.point
  have hs := sum_le_sum (s := range (2^n))
    (fun i _ => credit_le r n i p (fun j hj => ⟨hp j hj,hq j hj⟩))
  rw [credit_average] at hs
  rw [← sum_plain]
  simp only [excess,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  push_cast
  linarith

end
end CollatzVisits.Windows
