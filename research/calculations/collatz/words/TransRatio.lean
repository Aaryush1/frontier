import SparseRatio
import RootRate
import RationalTail
import LogLaw

/-!
# A transcendence obstruction for exponentially growing Collatz orbits

If the real limit of the clock-corrected heights is algebraic, the least
length of an expansion of the states as a sum of powers 2^a·3^b must tend
to infinity. In particular both binary and ternary digit sums tend to
infinity. This is a conditional constraint on possible escaping orbits.
-/

namespace CollatzAlphabet.Digits
open Filter Vocabulary Vocabulary.DigitOverlap CollatzVisits
open scoped Topology

variable {x r : ℕ} {L : ℝ}

theorem Fast.transcendental (h : Fast T x) (hL : HasRatio x L) (hp : 0 < L)
    (hr : ∃ᶠ t in atTop, Nonempty (Expansion (T^[t] x) r)) :
    Transcendental ℚ L := by
  intro ha
  obtain ⟨J,hJ,he⟩ := h
  obtain ⟨M,hM⟩ := eventually_atTop.mp he
  choose t ht hq using fun n => frequently_atTop.mp hr (M+x+(n+1)*J)
  let N (n : ℕ) := t n/J
  let X (_ : ℕ) := x
  have hn (n : ℕ) : n+1 ≤ N n :=
    (Nat.le_div_iff_mul_le hJ).mpr ((Nat.le_add_left _ _).trans (ht n))
  have hN : Tendsto N horizon atTop := tendsto_atTop_mono (f:=id)
    (fun n => (Nat.le_succ n).trans (hn n)) Nat.hyperfilter_le_atTop
  have hnt (n : ℕ) : N n ≤ t n := Nat.div_le_self _ _
  have htend : Tendsto t horizon atTop := tendsto_atTop_mono hnt hN
  have htl (n : ℕ) : t n ≤ 2*J*N n := by
    have h₁ := Nat.mod_add_div (t n) J
    have h₂ := Nat.mod_lt (t n) hJ
    have h₃ : J ≤ J*N n := Nat.le_mul_of_pos_right _ (show 0 < N n from (Nat.le_add_left _ _).trans (hn n))
    rw [mul_assoc]
    unfold N at *
    omega
  have hm (n : ℕ) : M ≤ t n := by have := ht n; omega
  have hy (n : ℕ) : T^[t n] (X n) ≤ 2^((3*(2*J))*N n) := by
    rw [mul_assoc]
    refine (IsClock.cap (f:=T) (.inl rfl) (x:=x) (i:=t n) ?_).trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (htl n)))
    have := ht n
    omega
  have hz (n : ℕ) : 0 < T^[t n] (X n) := lt_of_lt_of_le (by positivity) (hM _ (hm n))
  obtain ⟨hu,hnz,hge⟩ := sparse_ratio hN (fun n => (Nat.le_add_left _ _).trans (hn n))
    hnt htl hz hy (fun n => (hq n).some) (minpoly.coeff_zero_ne_zero ha.isIntegral hp.ne')
  have herr : ∀ᶠ n in horizon, (2:ℝ)^(N n)*|L-(corrected X t n:ℝ)| ≤ (2*J)*L :=
    Eventually.of_forall fun n => ratio_error hL hp hJ (fun i hi => hM i ((hm n).trans hi))
  have hle := polynomial_rate hN (hL.comp htend) herr (minpoly.aeval ℚ L) hu hnz
  exact (show ¬ (0:ℝ) ≤ -1/2 by norm_num) (hge.trans hle)

theorem Fast.long (h : Fast T x) (hL : HasRatio x L) (hp : 0 < L)
    (ha : IsAlgebraic ℚ L) (r : ℕ) :
    ∀ᶠ n in atTop, ∀ k ≤ r, ¬Nonempty (Expansion (T^[n] x) k) := by
  have hh (k : ℕ) : ∀ᶠ n in atTop, ¬Nonempty (Expansion (T^[n] x) k) := by
    by_contra hh
    exact h.transcendental hL hp hh ha
  simpa only [Finset.mem_range,Nat.lt_succ_iff] using
    (Finset.eventually_all (I:=Finset.range (r+1)) (p:=fun k n => ¬Nonempty (Expansion (T^[n] x) k))).mpr (fun k _ => hh k)

theorem Fast.dichotomy (h : Fast T x) (hx : 0 < x)
    (hi : Function.Injective (fun n => T^[n] x)) :
    ∃ L : ℝ, 0 < L ∧ HasRatio x L ∧
      (Transcendental ℚ L ∨
        (Tendsto (fun n => weight 2 (T^[n] x)) atTop atTop ∧
         Tendsto (fun n => weight 3 (T^[n] x)) atTop atTop)) := by
  obtain ⟨L,hl,ht⟩ := shortcutDynamics.ratio_limit (by norm_num) hx hi
  have hp : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hL : HasRatio x L := by
    apply ht.congr'
    filter_upwards with n
    simp only [scaled,oddCount,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,
      Rat.cast_ofNat]
    rw [mul_comm]
    rfl
  refine ⟨L,hp,hL,?_⟩
  by_cases ha : IsAlgebraic ℚ L
  · right
    constructor
    · refine tendsto_atTop.mpr fun r => ?_
      filter_upwards [h.long hL hp ha r] with n hn
      by_contra! hb
      obtain ⟨a,he⟩ := as_powers (b:=2) (by decide) (T^[n] x)
      exact hn _ hb.le ⟨a,0,by simpa using he⟩
    refine tendsto_atTop.mpr fun r => ?_
    filter_upwards [h.long hL hp ha r] with n hn
    by_contra! hb
    obtain ⟨a,he⟩ := as_powers (b:=3) (by decide) (T^[n] x)
    exact hn _ hb.le ⟨0,a,by simpa using he⟩
  exact .inl ha

end CollatzAlphabet.Digits
