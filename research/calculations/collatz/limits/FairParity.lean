import LandingParity

/-!
# A sharp threshold for the independence of future parity bits
-/
open Finset Real CollatzConjecture
namespace CollatzVisits.Transfer
open CollatzVisits.Twins
noncomputable section


open Filter Topology
open scoped Classical
variable {M X x y z j k d n R : ℕ}

def wordBias (M j k : ℕ) (μ : BarrierLaw) (g : ℕ → ℕ)
    (E : ℕ × ℕ → Parities k → Prop) :=
  μ (onLanding (fun y ↦ E (marked j g y) (coinWord k y))) -
  meanAt M μ (fun y ↦ (wordCount k (E (marked j g y)) : ℝ)/2^k)

lemma word_to_residue (M j k : ℕ) (μ : BarrierLaw) (g : ℕ → ℕ)
    (E : ℕ × ℕ → Parities k → Prop) :
    wordBias M j k μ g E = bias M j (2^k) μ g (fun a r ↦ E a (coinWord k r)) := by
  simp only [bias,eventFor,independent,wordBias,coin_reduced,word_count,Nat.cast_pow,Nat.cast_ofNat]

lemma residue_to_word (M j k : ℕ) (μ : BarrierLaw) (g : ℕ → ℕ)
    (E : ℕ × ℕ → ℕ → Prop) :
    bias M j (2^k) μ g E = wordBias M j k μ g (fun a w ↦ E a (indexOfWord k w)) := by
  have h (a : ℕ × ℕ) :
      ruleCount (2^k) (fun i ↦ E a (i%2^k)) = ruleCount (2^k) (E a) := by
    unfold ruleCount
    exact congrArg card (filter_congr (fun i hi ↦ by rw [Nat.mod_eq_of_lt (mem_range.mp hi)]))
  rw [word_to_residue]
  simp only [bias,eventFor,independent,index_of_coin,Nat.mod_mod,h]

/-- Compare with fresh independent fair bits, with the landing's last j trits
and its label under an arbitrary partition with at most B cuts visible. -/
def Fair (M j k B : ℕ) (μ : BarrierLaw) (ε : ℝ) : Prop :=
  ∀ g : ℕ → ℕ, Cuts B g → ∀ E, |wordBias M j k μ g E| ≤ ε

lemma fair_iff (M j k B : ℕ) (μ : BarrierLaw) (ε : ℝ) :
    Fair M j k B μ ε ↔ Balanced M j (2^k) B μ ε := by
  constructor
  · intro h g hg E
    rw [residue_to_word]
    exact h g hg _
  intro h g hg E
  rw [word_to_residue]
  exact h g hg _

def FairAsymptotic (μ : ℕ → BarrierLaw) (p k b : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ M ≥ N, Fair M (p M) (k M) (b M) (μ M) ε

theorem fair_parities_iff {μ : ℕ → BarrierLaw} {b p k : ℕ → ℕ}
    (s : ∀ M, FirstLaw M (μ M)) (hk : ∀ M, 0 < k M) (hb : ∀ M, 0 < b M) :
    FairAsymptotic μ p k b ↔
    Tendsto (fun M : ℕ ↦ (↑(b M * (3^p M * 2^k M):ℕ):ℝ)/M) atTop (𝓝 0) := by
  have hp (M : ℕ) : 2 ≤ 2^k M := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k M from hk M))
  simp only [FairAsymptotic,fair_iff]
  exact independence_iff (p:=p) (q:=fun M ↦ 2^k M) s hp
    (fun _ ↦ Nat.Coprime.pow_left _ (by decide)) hb


end
end CollatzVisits.Transfer

#print axioms CollatzVisits.Transfer.fair_parities_iff
