import OrdinaryBounds
import Sharp

/-!
# Consequences in ordinary units of time

One ordinary step is n ↦ n/2 on an even input and n ↦ 3n+1 on an odd one.
All complexity estimates are about the ordinary parity word.
-/
namespace CollatzPieces
open CollatzConjecture CollatzVisits

/-- No short return in the given observation window. -/
def NoRawReturn (P x t : ℕ) : Prop :=
  ∀ i p : ℕ, 0 < p → p ≤ P → i+p ≤ t →
    collatzStep^[i+p] x ≠ collatzStep^[i] x

lemma Cut.local_no_return {P x t k : ℕ} (c : Cut x t k)
    (h : NoRawReturn (2*P) x (t+1)) : NoLocal P x k := by
  intro i p hp hP hi he
  let u := tick (T^[i] x) p
  have hu : 0 < u := hp.trans_le (tick_lower _ _)
  have hb : u ≤ 2*P := (tick_upper _ _).trans (Nat.mul_le_mul_left _ hP)
  have ht : tick x i + u ≤ t+1 := by
    unfold u
    rw [← tick_add]
    obtain ⟨e,he',het⟩ := c.excess
    exact ((tick_strict _).monotone hi).trans (by omega)
  apply h _ _ hu hb ht
  unfold u
  rw [← tick_add,read_tick,read_tick,Nat.add_comm i p,Function.iterate_add_apply,he]

private lemma bits_transfer {t k n m A : ℕ} (ht : t ≤ 2*k) (hk : 1 < k)
    (hm : m ≤ 2*n+1) (ha : (4*A+2)*Nat.log 2 k < m) : A*Nat.log 2 t < n := by
  have hl : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by decide) (by rw [pow_one]; omega)
  have hs : Nat.log 2 t ≤ Nat.log 2 k + 1 := by
    rw [← Nat.log_mul_base (by decide) (by omega : k ≠ 0)]
    exact Nat.log_mono_right (by omega)
  have hr := Nat.mul_le_mul_left A (show Nat.log 2 t ≤ 2*Nat.log 2 k by omega)
  rw [Nat.add_mul,Nat.mul_assoc 4] at ha
  rw [Nat.mul_left_comm] at hr
  omega

/-- No assumption on the orbit beyond time t+1. -/
lemma ValuationBound.raw_prefix (h : ValuationBound) (A b W : ℕ) :
    ∃ H : ℕ, ∀ {P n x t N : ℕ}, H < t → RawTiling P n x t →
      NoRawReturn (2*P) x (t+1) → x ≤ 2^N →
      (N+2*P+1)^(b+1) ≤ W*t^b → A*Nat.log 2 t < n := by
  obtain ⟨H,hH⟩ := h.budget (4*A+2) b (W*2^b)
  refine ⟨2*(H+1),?_⟩
  intro P n x t N ht a hn hx hw
  obtain ⟨k,hk⟩ := chooseCut x t
  have hl := hk.length.2
  obtain ⟨m,hm,q⟩ := a.compress hk
  apply bits_transfer hl (by omega) (by omega : m ≤ 2*n+1)
  apply hH (by omega) q (hk.local_no_return hn) hx
  apply hw.trans
  rw [Nat.mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl b)

private lemma absorb_factor {k t P b : ℕ} (ht : t ≤ 2*k) (hk : 2^(b*(b+2)) ≤ k)
    (hp : P^(b+1) ≤ t^b) : P^(b+2) ≤ k^(b+1) := by
  apply (Nat.pow_le_pow_iff_left (by omega : b+1 ≠ 0)).mp
  calc
    (P^(b+2))^(b+1) = (P^(b+1))^(b+2) := by rw [← pow_mul,← pow_mul,mul_comm]
    _ ≤ ((2*k)^b)^(b+2) := Nat.pow_le_pow_left (hp.trans (Nat.pow_le_pow_left ht b)) _
    _ = 2^(b*(b+2))*k^(b*(b+2)) := by rw [← pow_mul,mul_pow]
    _ ≤ k*k^(b*(b+2)) := Nat.mul_le_mul_right _ hk
    _ = (k^(b+1))^(b+1) := by
      rw [← pow_mul,show (b+1)*(b+1)=b*(b+2)+1 by ring,pow_succ']

/-- Uniform in every positive primitive cycle of the ordinary Collatz
map and every choice of starting point on it. -/
lemma ValuationBound.raw_cycles (h : ValuationBound) (A b : ℕ) :
    ∃ H : ℕ, ∀ {P n x t : ℕ}, H < t → RawPrimitive x t → RawTiling P n x t →
      P^(b+1) ≤ t^b → A*Nat.log 2 t < n := by
  obtain ⟨H,hH⟩ := h.cycles (4*A+2) (b+1)
  refine ⟨2*(H+2^(b*(b+2))+1),?_⟩
  intro P n x t ht hx a hP
  obtain ⟨y,k,m,hy,q,hk,hm⟩ := hx.transfer a
  have hpw : 1 ≤ 2^(b*(b+2)) := Nat.one_le_two_pow
  apply bits_transfer hk (by omega) hm
  exact hH (by omega) hy q (absorb_factor hk (by omega) hP)

/-- In raw units, one pays at most twice the shortcut time. -/
lemma ValuationCost.raw_sharp {d : ℕ} (h : ValuationCost (3*d+2)) (r : ℕ) :
    ∃ G : ℕ, ∀ {P n x t N : ℕ}, RawTiling P n x t → NoRawReturn (2*P) x (t+1) →
      n ≤ r → x ≤ 2^N → d*t ≤ 2*((d+1)*N + G*(P+1)) := by
  obtain ⟨G,hG⟩ := h.sharp_templates (2*r)
  refine ⟨G,?_⟩
  intro P n x t N a hn hr hx
  obtain ⟨k,hk⟩ := chooseCut x t
  obtain ⟨m,hm,q⟩ := a.compress hk
  have hi := hG q (hk.local_no_return hn) (by omega) hx
  exact (Nat.mul_le_mul_left d hk.length.2).trans (by
    rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ hi)

end CollatzPieces
