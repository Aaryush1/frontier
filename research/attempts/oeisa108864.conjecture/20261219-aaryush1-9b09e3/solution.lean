import FormalConjectures.OEIS.«108864»

/-!
An odd term with perfect deficiency six. The number is known from
A141548. See the updated A108864 entry of Formal Conjectures and the
formal proof it cites by Lxsoftroxs. Our argument proves a general
prefix invariant for greedy subtraction, then checks a short list of
earlier qualifying values to get a lower bound for the zero-based index.
-/

namespace OpenProblemsAttempt

open OeisA108864 Finset

def debit (n k : ℕ) := ∑ d ∈ range k, if d ∣ n then d else 0

lemma debit_eq (n : ℕ) : debit n n = ∑ d ∈ n.properDivisors, d := by
  have hf : (range n).filter (fun d => d ∣ n) = n.properDivisors := by
    ext d
    rw [mem_filter, mem_range, Nat.mem_properDivisors, and_comm]
  rw [← hf, sum_filter]
  rfl

def spend (n m d : ℕ) := if d ∣ n ∧ d ≤ m then m - d else m

lemma greedy_prefix (n k : ℕ) (h : debit n k ≤ n) :
    (List.range k).foldl (spend n) n = n - debit n k := by
  induction k with
  | zero => simp [debit]
  | succ k ih =>
    have hs : debit n (k+1) = debit n k + (if k ∣ n then k else 0) := by
      unfold debit
      rw [sum_range_succ]
    rw [hs] at h
    rw [hs, List.range_succ, List.foldl_append, ih (by omega)]
    by_cases hd : k ∣ n
    · rw [if_pos hd] at h
      have hle : k ≤ n - debit n k := by omega
      simp [spend, hd, hle, Nat.sub_sub]
    · simp [spend, hd]

lemma exact_defect {n d : ℕ} (h : (∑ i ∈ n.properDivisors, i) + d = n)
    (hlt : d < n) : perfectDeficiency n = d := by
  rw [← debit_eq] at h
  change (List.range (n+1)).foldl (spend n) n = d
  rw [List.range_succ, List.foldl_append, greedy_prefix n n (by omega),
      show n - debit n n = d by omega]
  simp [spend, not_le.mpr hlt]

lemma prime_sum (p : ℕ) (hp : p.Prime) : ∑ d ∈ p.divisors, d = 1+p := by
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self,
      Nat.sum_properDivisors_eq_one_iff_prime.mpr hp]

lemma total : (∑ i ∈ Nat.divisors 815634435, i) = 1631268864 := by
  rw [show 815634435 = 3 * (5 * (7 * (11 * (547 * 1291)))) by decide,
      Nat.Coprime.sum_divisors_mul (by decide),
      Nat.Coprime.sum_divisors_mul (by decide),
      Nat.Coprime.sum_divisors_mul (by decide),
      Nat.Coprime.sum_divisors_mul (by decide),
      Nat.Coprime.sum_divisors_mul (by decide),
      prime_sum 3 (by decide), prime_sum 5 (by decide),
      prime_sum 7 (by decide), prime_sum 11 (by decide),
      prime_sum 547 (by norm_num), prime_sum 1291 (by norm_num)]

lemma witness : A 815634435 := by
  have h := total
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  have subtract : ∀ s : ℕ, s + 815634435 = 1631268864 → s + 6 = 815634435 := by omega
  have he : perfectDeficiency 815634435 = 6 :=
    exact_defect (n := 815634435) (d := 6) (subtract _ h) (by decide)
  exact ⟨by decide, he.le.trans (by decide : 6 ≤ 10)⟩

def earlier : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22,
   24, 26, 28, 30, 32, 40, 42, 44, 50, 52, 60, 64, 68, 72, 110, 120,
   126, 128, 130, 136, 144, 150, 152, 180, 184, 204, 228, 256, 315, 462,
   496, 512, 528, 592, 656, 750, 884, 1012, 1024, 1155]

set_option maxRecDepth 65536 in
lemma earlier_valid : ∀ d ∈ earlier, d < 815634435 ∧ A d := by decide +kernel

lemma late : 58 < Nat.count A 815634435 := by
  rw [Nat.count_eq_card_filter_range]
  have hf : earlier.toFinset ⊆ (range 815634435).filter A := by
    intro i hi
    obtain ⟨hs, hx⟩ := earlier_valid i (List.mem_toFinset.mp hi)
    exact mem_filter.mpr ⟨mem_range.mpr hs, hx⟩
  exact lt_of_lt_of_le (by decide +kernel : 58 < earlier.toFinset.card) (card_le_card hf)

theorem solution : ¬ (∀ n > 58, Even (a n)) := by
  intro h
  have he := h _ late
  have ht : a (Nat.count A 815634435) = 815634435 := Nat.nth_count witness
  rw [ht] at he
  exact absurd he (by decide)

end OpenProblemsAttempt
