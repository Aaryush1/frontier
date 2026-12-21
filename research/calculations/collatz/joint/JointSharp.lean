import JointLower
import JointGrowth

/-!
# Fourth-root periods on a sequence of first-entry scales
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Clocks
open CollatzVisits.Twins CollatzVisits.Transfer
noncomputable section

variable {q : ℕ}

lemma upper_span (q : ℕ) : spanX (4*q^2) = 2^(32*q^4) := by
  unfold spanX steps
  ring_nf

lemma lower_span (h : 4 ≤ q) :
    2^(q^4)*(cutoff (4*q^2)+1) ≤ spanX (4*q^2) := by
  let s := 4*q^2
  have hhi : (q^4+2)*3+5*pivot s ≤ steps s * 3 := by
    have hq : 16 ≤ q^2 := by nlinarith
    have hh := Nat.mul_le_mul_right (q^2) hq
    unfold pivot steps s
    nlinarith
  have hp : 0 < 3^pivot s := by positivity
  calc
    _ ≤ 2^(q^4) * (4 * 3^pivot s) := Nat.mul_le_mul_left _ (by
      change 2*3^pivot s + 1 ≤ 4*3^pivot s
      omega)
    _ = 2^(q^4+2)*3^pivot s := by rw [pow_add];ring
    _ ≤ spanX s := by
      apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ) ≠ 0)).mp
      rw [mul_pow,←pow_mul,←pow_mul,mul_comm (pivot s),pow_mul 3]
      calc
        _ ≤ 2^((q^4+2)*3)*(2^5)^pivot s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
        _ = 2^((q^4+2)*3+5*pivot s) := by rw [pow_add,pow_mul 2 5]
        _ ≤ _ := by rw [spanX,← pow_mul 2 (steps s)]; exact Nat.pow_le_pow_right (by decide) hhi

def ClockError (M X m : ℕ) [NeZero m] (ε : ℝ) :=
  Balanced M X ((1,1) : ZMod m × ZMod m) (0,1) ε

theorem matching_scale :
    ∃ E : ℝ, 0 < E ∧ ∀ H : ℕ, 4 ≤ H → ∃ q M X : ℕ,
      H ≤ q ∧ q ≤ 4^H ∧ X = 2^(32*q^4) ∧ 2^(q^4)*(M+1) ≤ X ∧
      (∀ m : ℕ, [NeZero m] → ClockError M X m (E*m/q)) ∧
      ∀ m : ℕ, [NeZero m] → 54*q ≤ m →
        ∀ ε : ℝ, ClockError M X m ε → 1/8 ≤ ε := by
  obtain ⟨E,hE,sc⟩ := favorable_scales
  refine ⟨E,hE,fun H hh ↦ ?_⟩
  obtain ⟨q,hq,hq',step⟩ := sc H hh
  have hq4 := hh.trans hq
  have low := lower_span hq4
  refine ⟨q,cutoff (4*q^2),spanX (4*q^2),hq,hq',upper_span _,low,?_,?_⟩
  · intro m hm
    apply step _ _ _ m _ _ (covers_clocks m m) _ _ (NeZero.pos _) low
    · ext <;> simp [nsmul_eq_mul]
    · ext <;> simp [nsmul_eq_mul]
  intro m hm hbig ε he
  have hsq : 16 ≤ q^2 := by nlinarith
  have hlow : cutoff (4*q^2) ≤ spanX (4*q^2) :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^(q^4))).trans low)
  apply many_tags _ _ (by omega : 2 ≤ 4*q^2) hlow _ he
  rw [Fintype.card_prod,ZMod.card]
  nlinarith [Nat.mul_le_mul hbig hbig]

end
end CollatzVisits.Clocks

#print axioms CollatzVisits.Clocks.matching_scale
