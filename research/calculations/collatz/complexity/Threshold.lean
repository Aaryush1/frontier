import Grouping
/-!
# Uniform lower bounds for the number of compressed pieces

The constants are ineffective. All the statements below concern ordinary
integers, including when the template size varies with the length t.
-/

namespace CollatzPieces

/-- The number of bits of t, raised to any fixed positive power, is O(t). -/
lemma bits_pow (d t : ℕ) (hd : 0 < d) (ht : 0 < t) :
    (Nat.log 2 t + 1)^d ≤ d^d * t := by
  let m := Nat.log 2 t
  let k := m/d
  have hk : k+1 ≤ 2^k := Nat.lt_two_pow_self
  have h1 : m+1 ≤ d*(k+1) := by
    have := Nat.mod_lt m hd
    have := Nat.mod_add_div m d
    rw [Nat.mul_succ]
    unfold k
    omega
  have h2 : (2^k)^d ≤ t := by
    rw [← pow_mul, mul_comm k]
    exact (Nat.pow_le_pow_right (by decide) (Nat.mul_div_le m d)).trans
      (Nat.pow_log_le_self 2 ht.ne')
  calc
    _ ≤ (d*2^k)^d := Nat.pow_le_pow_left (h1.trans (Nat.mul_le_mul_left _ hk)) d
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ h2

/-- A general obstruction for sublinear description lengths. -/
lemma ValuationBound.threshold (h : ValuationBound) (A b W : ℕ) :
    ∃ H : ℕ, ∀ {L n x y t N : ℕ}, H < t → Chain L 0 n x y t → x ≤ 2^N →
      (N+L+1)^(b+1) ≤ W*t^b → A*Nat.log 2 t < n := by
  obtain ⟨C,hC⟩ := h.trade A b
  refine ⟨(C^(b+1)*W)^(b+2), ?_⟩
  intro L n x y t N ht q hx hw
  by_contra! hn
  have ht₀ := lt_of_le_of_lt (Nat.zero_le _) ht
  have main := hC q ht₀ hn hx
  apply ht.not_ge
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^(b*(b+2)) by positivity)
  calc
    t * t^(b*(b+2)) = (t^(b+1))^(b+1) := by
      rw [← pow_mul, show (b+1)*(b+1) = b*(b+2)+1 by ring, pow_succ']
    _ ≤ ((C*(N+L+1))^(b+2))^(b+1) := Nat.pow_le_pow_left main _
    _ = (C^(b+1)*(N+L+1)^(b+1))^(b+2) := by
      rw [← pow_mul, mul_comm (b+2), pow_mul, mul_pow]
    _ ≤ (C^(b+1)*(W*t^b))^(b+2) := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hw) _
    _ = (C^(b+1)*W)^(b+2)*t^(b*(b+2)) := by rw [← mul_assoc,mul_pow,pow_mul]

/-- If x has at most a constant times log t bits and each piece has
description length ≤ L with L^(b+1) ≤ t^b, the number of pieces is eventually
larger than A log₂ t. The exponent b is arbitrary, including zero. -/
lemma ValuationBound.complexity (h : ValuationBound) (A b D : ℕ) :
    ∃ H : ℕ, ∀ {L n x y t : ℕ}, H < t → Chain L 0 n x y t →
      x ≤ 2^(D*(Nat.log 2 t + 1)) → L^(b+1) ≤ t^b → A*Nat.log 2 t < n := by
  let d := b+2
  let K := (D+1)^d * d^d + 1
  obtain ⟨H,hH⟩ := h.threshold A (b+1) (2^d*K)
  refine ⟨H,?_⟩
  intro L n x y t ht q hx hL
  apply hH ht q hx
  have ht₀ := lt_of_le_of_lt (Nat.zero_le _) ht
  have hl : L^d ≤ t^(b+1) := by
    have hlt : L ≤ t := by
      by_contra! hc
      exact (Nat.pow_lt_pow_left hc (by omega : b+1 ≠ 0)).not_ge
        (hL.trans (Nat.pow_le_pow_right ht₀ (by omega)))
    unfold d
    rw [pow_succ L, pow_succ t]
    exact Nat.mul_le_mul hL hlt
  let M := (D+1)*(Nat.log 2 t+1)
  have hm : M^d ≤ K*t^(b+1) := by
    unfold M
    rw [mul_pow]
    calc
      _ ≤ (D+1)^d * (d^d*t) := Nat.mul_le_mul_left _ (bits_pow d t (by unfold d; omega) ht₀)
      _ ≤ K*t^(b+1) := by
        rw [← Nat.mul_assoc]
        apply Nat.mul_le_mul (by unfold K; omega)
        simpa only [pow_one] using Nat.pow_le_pow_right ht₀ (by omega : 1 ≤ b+1)
  have hm' : (max M L)^d ≤ K*t^(b+1) := by
    rcases le_total M L with h'|h'
    · rw [max_eq_right h']
      exact hl.trans (Nat.le_mul_of_pos_left _ (by unfold K; omega))
    · rwa [max_eq_left h']
  have hsum : D*(Nat.log 2 t+1)+L+1 ≤ 2*max M L := by
    have h1 := le_max_left M L
    have h2 := le_max_right M L
    have h3 : M = D*(Nat.log 2 t+1)+(Nat.log 2 t+1) := by unfold M; ring
    omega
  exact (Nat.pow_le_pow_left hsum d).trans
    (by rw [mul_pow, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hm')

end CollatzPieces
