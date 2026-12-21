import QuadraticCharge

/-!
# Transport to the residue immediately after an odd departure

The input from the Syracuse law is a single finite linear identity.
The proof does not require error estimates for random stopping times.
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


abbrev Law := (j : ℕ) → R3 j → ℝ

def expectation (p : Law) (j : ℕ) (g : R3 j → ℝ) := ∑ z : R3 j, p j z * g z

def landing (p : Law) : (j : ℕ) → (R3 j → ℝ) → ℝ
  | 0, g => g 0
  | j+1, g => expectation p j (fun z ↦ g (grow z))

structure Coherent (p : Law) : Prop where
  nonneg : ∀ j z, 0 ≤ p j z
  mass : ∀ j, ∑ z : R3 j, p j z = 1
  balance : ∀ j (g : R3 j → ℝ),
    expectation p j (fun z ↦ 2*g z - g (halve z)) = landing p j g

variable {j Q t m M : ℕ} {p : Law} {F : Process} {f : ℕ → ℝ}

lemma Coherent.mono (c : Coherent p) {g h : R3 j → ℝ} (le : ∀ z, g z ≤ h z) :
    expectation p j g ≤ expectation p j h :=
  sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (le z) (c.nonneg j z)

lemma Coherent.const (c : Coherent p) (j : ℕ) (a : ℝ) :
    expectation p j (fun _ ↦ a) = a := by
  rw [expectation,←sum_mul,c.mass,one_mul]

lemma Coherent.landing_mono (c : Coherent p) {g h : R3 j → ℝ} (le : ∀ z, g z ≤ h z) :
    landing p j g ≤ landing p j h := by
  cases j with
  | zero => exact le _
  | succ j => exact c.mono (fun z ↦ le (grow z))

lemma Coherent.landing_add (c : Coherent p) (j : ℕ) (g : R3 j → ℝ) (a : ℝ) :
    landing p j (fun z ↦ g z + a) = landing p j g + a := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [landing,expectation,mul_add,sum_add_distrib,←sum_mul,c.mass,one_mul]

lemma Coherent.landing_sub (c : Coherent p) (j : ℕ) (g : R3 j → ℝ) (a : ℝ) :
    landing p j (fun z ↦ a - g z) = a - landing p j g := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [landing,expectation,mul_sub,sum_sub_distrib,←sum_mul,c.mass,one_mul]

lemma Coherent.chain (c : Coherent p) (d : Dynamics Q F) (hq : 0 < Q)
    (hm : 8*Q^4 ≤ m) (ht : t ≤ Q^4) (hj : j ≤ t) :
    envelope F Q m t 0 0 ≤ landing p j (envelope F Q m t j) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    apply (ih (by omega)).trans
    rw [←c.balance]
    exact c.mono (d.advance hq hm ht hj)

lemma Coherent.upper (c : Coherent p) (d : Dynamics Q F) (hq : 0 < Q)
    (hm : 8*Q^4 ≤ m) (ht : t ≤ Q^4) :
    F 0 0 m ≤ landing p t (fun v ↦ F t v (m-2*t)) + 5*(Q:ℝ)^2 := by
  have le : 2*t ≤ m := by omega
  have h := (c.chain d hq hm ht (le_refl _)).trans (c.landing_mono (d.finish hq le))
  rw [c.landing_add] at h
  linarith [Dynamics.start hq ht F m]

theorem Coherent.transport (c : Coherent p) (d : Dynamics Q F) (hq : 0 < Q)
    (hm : 8*Q^4 ≤ m) (ht : t ≤ Q^4) :
    |F 0 0 m - landing p t (fun v ↦ F t v (m-2*t))| ≤ 5*(Q:ℝ)^2 := by
  have h := c.upper d.flip hq hm ht
  unfold flipProcess at h
  rw [c.landing_sub] at h
  exact abs_le.mpr ⟨by linarith,by linarith [c.upper d hq hm ht]⟩

theorem Test.after_odds (c : Coherent p) (hf : Test M f) (hq : 0 < Q) (hM : M ≤ 2^(Q^4))
    (hm : 8*Q^4 ≤ m) (ht : t ≤ Q^4) :
    |J f m (Q^3) - landing p t (fun v ↦ sums f (Q^3) t v (m-2*t))| ≤ 5*(Q:ℝ)^2 := by
  rw [←sums_zero]
  exact c.transport (hf.dynamics hq hM) hq hm ht

end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.Test.after_odds
