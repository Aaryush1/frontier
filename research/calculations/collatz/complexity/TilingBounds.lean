import Rotate
import Threshold

/-!
# A lower bound for the number of periodic pieces

The start and template may use a sublinear number of bits, uniformly in
the trajectory. We distinguish the hypotheses needed for arbitrary finite
trajectories, nonrepeating infinite trajectories and primitive cycles.
-/
namespace CollatzPieces
open CollatzVisits

/-- A finite prefix. This also permits a starting point as large as
2^(t^(1-δ)), for any fixed δ > 0 and large t. -/
lemma ValuationBound.budget (h : ValuationBound) (A b W : ℕ) :
    ∃ H : ℕ, ∀ {P n x t N : ℕ}, H < t → Tiling P n x t → NoLocal P x t → x ≤ 2^N →
      (N+2*P+1)^(b+1) ≤ W*t^b → A*Nat.log 2 t < n := by
  obtain ⟨H,hH⟩ := h.threshold (2*A) b W
  refine ⟨H,?_⟩
  intro P n x t N ht q ht' hx hw
  have hi := hH ht (q.local_chain ht') hx hw
  rw [Nat.mul_assoc] at hi
  omega

/-- Polynomially bounded start, with one exponent to spare in the
logarithm budget. The threshold does not depend on the period chosen
by each individual segment. -/
lemma ValuationBound.templates (h : ValuationBound) (A b D : ℕ) :
    ∃ H : ℕ, ∀ {P n x t : ℕ}, H < t → Tiling P n x t → NoLocal P x t →
      x ≤ 2^(D*(Nat.log 2 t + 1)) → P^(b+1) ≤ t^b → A*Nat.log 2 t < n := by
  let d := b+2
  let K := (D+1)^d * d^d + 1
  obtain ⟨H,hH⟩ := h.budget A (b+1) (3^d*K)
  refine ⟨H,?_⟩
  intro P n x t ht q hn hx hp
  apply hH ht q hn hx
  have ht₀ := lt_of_le_of_lt (Nat.zero_le _) ht
  have hP : P ≤ t := by
    by_contra! hc
    exact (Nat.pow_lt_pow_left hc (by omega : b+1 ≠ 0)).not_ge
      (hp.trans (Nat.pow_le_pow_right ht₀ (by omega)))
  let M := (D+1)*(Nat.log 2 t+1)
  have hmp : (max M P)^d ≤ K*t^(b+1) := by
    rcases le_total M P with h'|h'
    · rw [max_eq_right h']
      apply le_trans _ (Nat.le_mul_of_pos_left _ (by unfold K; omega : 0 < K))
      unfold d
      rw [pow_succ P,pow_succ t]
      exact Nat.mul_le_mul hp hP
    · rw [max_eq_left h']
      unfold M
      rw [mul_pow]
      calc
        _ ≤ (D+1)^d * (d^d*t) := Nat.mul_le_mul_left _ (bits_pow d t (by unfold d; omega) ht₀)
        _ ≤ K*t^(b+1) := by
          rw [← Nat.mul_assoc]
          apply Nat.mul_le_mul (by unfold K; omega)
          simpa only [pow_one] using Nat.pow_le_pow_right ht₀ (by omega : 1 ≤ b+1)
  have hb : D*(Nat.log 2 t+1)+2*P+1 ≤ 3*max M P := by
    have h1 := le_max_left M P
    have h2 := le_max_right M P
    have h3 : M = D*(Nat.log 2 t+1)+(Nat.log 2 t+1) := by unfold M; ring
    omega
  exact (Nat.pow_le_pow_left hb d).trans
    (by rw [mul_pow, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hmp)

/-- Every nonrepeating trajectory would have high parity complexity,
even for segments with a growing bound on their individual periods. -/
lemma ValuationBound.nonrepeating (h : ValuationBound) {x : ℕ}
    (hi : Function.Injective (fun i => T^[i] x)) (A b : ℕ) :
    ∃ H : ℕ, ∀ {P n t : ℕ}, H < t → Tiling P n x t → P^(b+1) ≤ t^b →
      A*Nat.log 2 t < n := by
  obtain ⟨H,hH⟩ := h.templates A b x
  refine ⟨H,?_⟩
  intro P n t ht q hp
  apply hH ht q ((noShort_of_injective hi).within _) _ hp
  exact (Nat.lt_two_pow_self (n:=x)).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega)))

/-- Uniform in all primitive shortcut cycles and in the choice of start.
The factor 2 for incomplete copies and the one extra segment for the cut
at the minimum are absorbed into the quantifier over A. -/
lemma ValuationBound.cycles (h : ValuationBound) (A b : ℕ) :
    ∃ H : ℕ, ∀ {P n x t : ℕ}, H < t → Primitive x t → Tiling P n x t →
      P^(b+1) ≤ t^b → A*Nat.log 2 t < n := by
  obtain ⟨H,hH⟩ := h.templates (A+1) b 5801
  refine ⟨max 1 H,?_⟩
  intro P n x t ht hprim q hp
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have hP : P < t := by
    by_contra! h'
    have e := Nat.pow_le_pow_left h' (b+1)
    exact (Nat.pow_lt_pow_right ht1 (by omega : b < b+1)).not_ge (e.trans hp)
  obtain ⟨a,ha,hr⟩ := hprim.minimum
  obtain ⟨m,hm,q'⟩ := q.rotate hprim.back ha.le
  have hn := noShort_of_return hr hP (hprim.shift ha.le).first
  have e := hH (lt_of_le_of_lt (le_max_right _ _) ht) q' (hn.within _) hr.bits hp
  have hl : 1 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  rw [Nat.add_mul,one_mul] at e
  omega

end CollatzPieces
