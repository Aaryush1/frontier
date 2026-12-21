import TransportLaw

/-!
# Measured heights relative to an arbitrary dyadic base
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


variable {Q M a m t : ℕ} {p : Law} {f : ℕ → ℝ}

def based (a : ℕ) (F : Process) : Process := fun j v l ↦ F j v (a+l)

lemma Test.based (hf : Test M f) (hq : 0 < Q) (hM : M ≤ 2^(a+Q^4)) :
    Dynamics Q (Transfer.based a (sums f (Q^3))) := by
  constructor
  · intro j v l
    rw [←Nat.cast_pow]
    exact J_size (f:=fun i ↦ f (phase v i)) (fun _ ↦ ⟨hf.lo _,hf.hi _⟩) _ _
  · intro j v l k
    have h := J_lip (f:=fun i ↦ f (phase v i)) (fun _ ↦ ⟨hf.lo _,hf.hi _⟩)
      (a+l) (a+k) (Q^3)
    rw [Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub] at h
    exact h
  intro j v l hl
  have hp : 0 < Q^4 := by positivity
  have high : M < 2^(a+l) := hM.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have h2 : Q^2 ≤ Q^4 := Nat.pow_le_pow_right hq (by decide)
  exact (hf.sums_step v high _).trans (mul_le_mul_of_nonneg_left (small_weight hq
    (show Q^2 ≤ a+l by omega)) (by norm_num))

lemma Test.after_base (c : Coherent p) (hf : Test M f) (hq : 0 < Q) (hM : M ≤ 2^(a+Q^4))
    (hm : a+8*Q^4 ≤ m) (ht : t ≤ Q^4) :
    |J f m (Q^3) - landing p t (fun v ↦ sums f (Q^3) t v (m-2*t))| ≤ 5*(Q:ℝ)^2 := by
  have h := c.transport (hf.based hq hM) hq (show 8*Q^4 ≤ m-a by omega) ht
  unfold Transfer.based at h
  rw [show a+(m-a)=m by omega,sums_zero,show a+(m-a-2*t)=m-2*t by omega] at h
  exact h

end
end CollatzVisits.Transfer
