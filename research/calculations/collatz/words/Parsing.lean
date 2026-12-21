import GraphTiling
import ParseGraph

/-!
# The bounded-vocabulary parsing law for aperiodic words of linear complexity
-/

namespace CollatzAlphabet
open Finset

theorem parse_linear {y : ℕ → Bool} {C : ℕ}
    (hc : ∀ n : ℕ, 0 < n → factors y n ≤ C*n)
    (ha : ∀ i j : ℕ, i < j → ∃ k, y (i+k) ≠ y (j+k))
    (R n t : ℕ) (hn : 0 < n) (ht : t ≤ R*n) :
    ∃ (V : Finset Letter) (s : ℕ), #V ≤ 6*C+2 ∧ (∀ v ∈ V, v.1 ≤ (4*C+1)*n) ∧
      s ≤ 4*C*R+2 ∧ Parses y V 0 t s :=
  graph_family (fun _ h ↦ parseGraph_exists hc ha h) R n t hn ht

theorem parsingLaw : ParsingLaw := by
  intro y C hc ha
  refine ⟨6*C+2,4*C+1,fun R ↦ ⟨4*C*R+2,1,?_⟩⟩
  intro n hn t ht
  exact parse_linear hc ha R n t hn ht

end CollatzAlphabet
