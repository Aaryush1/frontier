import minor.ForkPrices

/-!
# Arithmetic bounds for one pair of petals sharing two points

Let i,j,l be the three intersection sizes with the code universe, and
a,b,c the counts of allowed codes. The only tight cases for a single
sender are a full petal and the common pair. In a marked tight case,
at least 2^(k-2) codes are forbidden.
-/

namespace FranklFour.High.Twin

def tight (k i j l : ℕ) :=
  (k = 3 ∧ (i = 3 ∨ j = 3 ∨ l = 3)) ∨ (k = 2 ∧ j = 2 ∧ l = 2)

private lemma small {i a : ℕ} (hi : i ≤ 3) (ha : a ≤ 2^i - 1) :
    (i = 0 → a = 0) ∧ (i ≤ 1 → a ≤ 1) ∧ (i ≤ 2 → a ≤ 3) ∧ a ≤ 7 := by
  interval_cases i <;> norm_num at ha <;> omega

set_option maxHeartbeats 900000 in
lemma one_sender {k d i j l a b c : ℕ}
    (hk : k ≤ 3) (hd : d ≤ 1) (hd' : d ≤ k)
    (hij : i+j ≤ k) (hil : i+l ≤ k) (hjl : j+l ≤ k+2)
    (ha : a ≤ 2^i-1) (hb : b ≤ 2^j-1) (hc : c ≤ 2^l-1)
    (hs : d = 1 → tight k i j l →
      a+2^(k-2) ≤ 2^k-1 ∧ b+2^(k-2) ≤ 2^k-1 ∧ c+2^(k-2) ≤ 2^k-1) :
    4*a + 3*b + 3*c + 4*d ≤ 10*k := by
  have h₁ := small (by omega : i ≤ 3) ha
  have h₂ := small (by omega : j ≤ 3) hb
  have h₃ := small (by omega : l ≤ 3) hc
  unfold tight at hs
  interval_cases k <;> norm_num at hs <;> omega

def pairBudget (k q : ℕ) :=
  if k=3 then 3*(2^(3-q)+2^(2-q)) else 6*2^(k-q)

lemma split_pair {k q j l a b c : ℕ} (hk : k ≤ 3) (hq : q ≤ k)
    (hj : j ≤ k) (hl : l ≤ k) (hjl : j+l ≤ k+2)
    (ha : a ≤ 2^(k-q)) (hb : b ≤ 2^(j-q)) (hc : c ≤ 2^(l-q))
    (he : a=0 ∨ (b=0 ∧ c=0)) :
    4*a + 3*b + 3*c ≤ pairBudget k q := by
  have hB := hb.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hj _))
  have hC := hc.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hl _))
  rw [pairBudget]
  split
  · rename_i h3
    subst k
    have hbc : b ≤ 2^(2-q) ∨ c ≤ 2^(2-q) := by
      rcases (show j ≤ 2 ∨ l ≤ 2 by omega) with h|h
      · exact .inl (hb.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right h _)))
      exact .inr (hc.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right h _)))
    interval_cases q <;> norm_num at * <;> omega
  omega

set_option maxHeartbeats 700000 in
lemma pair_ok {k q d r : ℕ} (hk : k ≤ 3) (hq : q ≤ k) (hpos : 0 < q)
    (hd : d ≤ 1) (hr : r ≤ d) :
    (pairBudget k q : ℚ) ≤ 10 * highCap (k+1) (q+1) d r := by
  interval_cases k <;> interval_cases q <;> interval_cases d <;> interval_cases r <;>
    first | omega | norm_num [pairBudget,highCap,subCap]

end FranklFour.High.Twin
