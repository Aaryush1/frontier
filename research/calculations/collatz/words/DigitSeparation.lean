import DigitPair
import DigitPotential

/-!
# Gap theorem for sparse digit sums along the shortcut orbit

Two states of bounded ternary digit sum can only be near each other
or almost a bit length apart. The same holds for bounded binary digit
sums if the first state is odd. The estimates are uniform in the
initial integer and use no injectivity or divergence assumption.
-/

namespace CollatzAlphabet.Digits
open CollatzVisits Vocabulary.DigitOverlap Finset

/-- Either ternary digit sums are bounded at both ends, or binary digit
sums are bounded at both ends and the initial state is odd. -/
def SparsePair (r x y : ℕ) : Prop :=
  (weight 3 x ≤ r ∧ weight 3 y ≤ r) ∨
  (¬Even x ∧ weight 2 x ≤ r ∧ weight 2 y ≤ r)

theorem separation (r J R : ℕ) :
    ∃ D : ℕ, ∀ {N x t : ℕ}, D ≤ N → t ≤ R*N → x ≤ 2^(J*N) → T^[t] x ≤ 2^(J*N) →
      (∀ i ≤ t, 2^N ≤ T^[i] x) → SparsePair r x (T^[t] x) → t ≤ D := by
  choose d hd using fun a b => match_at_size a b J R
  let B := ∑ i ∈ range (r+1), ∑ j ∈ range (r+1), d i j
  have hB {a b : ℕ} (ha : a ≤ r) (hb : b ≤ r) : d a b ≤ B := by
    apply le_trans (b:=∑ j ∈ range (r+1), d a j)
    · exact single_le_sum (f:=d a) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_of_le hb))
    exact single_le_sum (f:=fun i => ∑ j ∈ range (r+1), d i j) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le ha))
  refine ⟨B+2^B*(r+1),?_⟩
  intro N x t hn ht hx hy hh hp
  have hsize : B ≤ N := by omega
  rcases hp with ⟨ha,hb⟩|⟨ho,ha,hb⟩
  · obtain ⟨a,he⟩ := as_powers (b:=3) (by decide) x
    obtain ⟨b,hf⟩ := as_powers (b:=3) (by decide) (T^[t] x)
    let p : Expansion x (weight 3 x) := ⟨0,a,by simpa using he⟩
    let q : Expansion (T^[t] x) (weight 3 (T^[t] x)) := ⟨0,b,by simpa using hf⟩
    obtain ⟨i,j,hij⟩ := hd _ _ ((hB ha hb).trans hsize) ht hx hy hh p q
    have hk := hij.trans (hB ha hb)
    simp only [gap,p,q,Pi.zero_apply,add_zero,Nat.cast_zero,sub_zero,Int.natAbs_natCast] at hk
    omega
  obtain ⟨a,he⟩ := as_powers (b:=2) (by decide) x
  obtain ⟨b,hf⟩ := as_powers (b:=2) (by decide) (T^[t] x)
  let p : Expansion x (weight 2 x) := ⟨a,0,by simpa using he⟩
  let q : Expansion (T^[t] x) (weight 2 (T^[t] x)) := ⟨b,0,by simpa using hf⟩
  obtain ⟨i,j,hij⟩ := hd _ _ ((hB ha hb).trans hsize) ht hx hy hh p q
  have hk := hij.trans (hB ha hb)
  simp only [gap,p,q,Pi.zero_apply,add_zero,Nat.cast_zero,zero_sub,Int.natAbs_neg,
    Int.natAbs_natCast] at hk
  have hu : odds t x ≤ B := by omega
  exact (binary_cost ho t).trans ((Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu)
    (Nat.add_le_add ha le_rfl)).trans (Nat.le_add_left _ _))

lemma envelope (x i : ℕ) : x ≤ 2^i*T^[i] x ∧ T^[i] x ≤ 2^i*x := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hs : T^[i] x ≤ 2*T (T^[i] x) ∧ T (T^[i] x) ≤ 2*(T^[i] x) := by
      by_cases he : Even (T^[i] x)
      · have := peel_even he
        omega
      have := peel_odd he
      rw [Nat.even_iff] at he
      omega
    rw [Function.iterate_succ_apply']
    constructor
    · rw [pow_succ,mul_assoc]
      exact ih.1.trans (Nat.mul_le_mul_left _ hs.1)
    rw [pow_succ',mul_assoc]
    exact hs.2.trans (Nat.mul_le_mul_left _ ih.2)

/-- For every fixed K, a return after an unbounded delay must cost more
than K/(K+1) times the initial base-2 logarithm rounded down. -/
theorem spacing (r K : ℕ) :
    ∃ B : ℕ, ∀ x t, SparsePair r x (T^[t] x) →
      (K+1)*t ≤ K*Nat.log 2 x → t ≤ B := by
  obtain ⟨D,hD⟩ := separation r (2*K+2) K
  refine ⟨D+K*D,?_⟩
  intro x t hp h
  rw [add_mul,one_mul] at h
  let p := Nat.log 2 x
  let N := p-t
  have ht : t ≤ K*N := by
    rw [show K*N = K*p - K*t from Nat.mul_sub _ _ _]
    unfold p
    omega
  by_cases hn : N ≤ D
  · exact ht.trans ((Nat.mul_le_mul_left K hn).trans (Nat.le_add_left _ _))
  have hn' : 1 ≤ N := by omega
  have hx : x ≠ 0 := by
    rintro rfl
    simp [N,p] at hn'
  have hsum : p = N+t := by unfold N at *; omega
  have hw : 2^p ≤ x := Nat.pow_log_le_self 2 hx
  have hx' : x ≤ 2^(p+1) := (Nat.lt_pow_succ_log_self (by decide) _).le
  have he : t+(p+1) ≤ (2*K+2)*N := by
    rw [add_mul,mul_assoc]
    omega
  have hu : x ≤ 2^((2*K+2)*N) := hx'.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.le_add_left _ _).trans he))
  have hv : T^[t] x ≤ 2^((2*K+2)*N) := by
    apply (envelope x t).2.trans
    apply (Nat.mul_le_mul_left _ hx').trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) he
  have hh (i : ℕ) (hi : i ≤ t) : 2^N ≤ T^[i] x := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^i)
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide) (show i+N ≤ p by omega)).trans
      (hw.trans (envelope x i).1)
  exact (hD (by omega) ht hu hv hh hp).trans (Nat.le_add_right _ _)

end CollatzAlphabet.Digits
