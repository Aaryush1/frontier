import FiniteBlock
import Splice

/-!
# A finite number of observed factors suffices

Replace the unobserved continuation by an aperiodic tail with linear
factor complexity. The selected prefixes agree exactly with the original
trajectory. No claims of injectivity or low complexity outside the stated
finite range are needed.
-/

namespace CollatzAlphabet
open CollatzVisits Finset

theorem finite_marks {x C n m D : ℕ}
    (h : Set.InjOn (fun t => T^[t] x) (Set.Iic (cutoff C m D * n)))
    (hf : #((range (cutoff C m D * n)).image (Rauzy.word (bits x) (4*n))) ≤ C*(4*n))
    (hn : 0 < n) :
    ∃ (V : Finset Letter) (t : Fin m → ℕ) (a b : ℕ),
      #V ≤ 6*(C+5)+1 ∧ (∀ v ∈ V, v.1 ≤ (4*(C+5)+1)*n) ∧
      b ≤ marksRadius (C+5) m D*n ∧ (∀ i, a ≤ t i ∧ t i ≤ b) ∧
      (∀ i j, i < j → t i + D*n ≤ t j) ∧
      (∀ i, ∃ s ≤ 4*(C+5)*marksRadius (C+5) m D + 1, Parses (bits x) V 0 (t i) s) ∧
      (∀ u, a ≤ u → u ≤ b → 2^n ≤ T^[u] x) := by
  obtain ⟨z,hz,hcount,hsep⟩ := splice (by omega : 0 < 4*n) hf
  have hp : TracePrefix x (cutoff C m D*n) z := ⟨hz,h⟩
  apply hp.high_marks hsep hcount hn
  rw [cutoff,Nat.add_mul,Nat.mul_assoc]

end CollatzAlphabet
