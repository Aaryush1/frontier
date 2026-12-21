import GraphIntervals
import Parsing

/-!
# Parsing at a single low-complexity scale

A bound at one width m suffices. This version applies on arbitrary
subsequences of low-complexity widths. The dictionary has a common
core for every interval, with two extra letters allowed for its ends.
-/

namespace CollatzAlphabet
open Finset
variable {y : ℕ → Bool} {C m : ℕ}

theorem parse_low_uniform (hc : factors y m ≤ C*m)
    (ha : ∀ i j : ℕ, i < j → ∃ k, y (i+k) ≠ y (j+k)) (hm : 4 ≤ m) :
    ∃ W : Finset Letter, #W ≤ 12*C ∧ ∀ i R t : ℕ, t ≤ R*m →
      ∃ (V : Finset Letter) (s : ℕ), W ⊆ V ∧ #V ≤ #W+2 ∧
        (∀ v ∈ V, v.1 ≤ (2*C+1)*m) ∧ s ≤ 56*C*R+2 ∧ Parses y V i t s := by
  obtain ⟨G⟩ := parseGraph_at_width hc ha hm
  refine ⟨G.V,by have := G.cv;omega,?_⟩
  intro i R t ht
  have hu : t ≤ 7*R*(m/4) :=
    ht.trans ((Nat.mul_le_mul_left R (by omega : m ≤ 7*(m/4))).trans_eq (by ring))
  obtain ⟨V,s,hsub,hcard,hsize,hs,p⟩ := G.interval (by omega) i hu
  refine ⟨V,s,hsub,hcard,fun v hv ↦ (hsize v hv).trans ?_,?_,p⟩
  · calc
      _ = 2*C*(4*(m/4)) + m/4 := by ring
      _ ≤ 2*C*m + m := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
      _ = _ := by ring
  exact hs.trans_eq (by ring)

theorem parse_low_interval (hc : factors y m ≤ C*m)
    (ha : ∀ i j : ℕ, i < j → ∃ k, y (i+k) ≠ y (j+k)) (hm : 4 ≤ m)
    (i R t : ℕ) (ht : t ≤ R*m) :
    ∃ (V : Finset Letter) (s : ℕ), #V ≤ 12*C+2 ∧ (∀ v ∈ V, v.1 ≤ (2*C+1)*m) ∧
      s ≤ 56*C*R+2 ∧ Parses y V i t s := by
  obtain ⟨W,hW,h⟩ := parse_low_uniform hc ha hm
  obtain ⟨V,s,_,hcard,hsize,hs,p⟩ := h i R t ht
  exact ⟨V,s,by omega,hsize,hs,p⟩

theorem parse_low (hc : factors y m ≤ C*m)
    (ha : ∀ i j : ℕ, i < j → ∃ k, y (i+k) ≠ y (j+k)) (hm : 4 ≤ m)
    (R t : ℕ) (ht : t ≤ R*m) :
    ∃ (V : Finset Letter) (s : ℕ), #V ≤ 12*C+2 ∧ (∀ v ∈ V, v.1 ≤ (2*C+1)*m) ∧
      s ≤ 56*C*R+2 ∧ Parses y V 0 t s :=
  parse_low_interval hc ha hm 0 R t ht

theorem low_subsequence (hc : ∀ N : ℕ, ∃ m ≥ N, factors y m ≤ C*m)
    (ha : ∀ i j : ℕ, i < j → ∃ k, y (i+k) ≠ y (j+k)) :
    ∀ N : ℕ, ∃ m ≥ N, factors y m ≤ C*m ∧ ∀ i R t : ℕ, t ≤ R*m →
      ∃ (V : Finset Letter) (s : ℕ), #V ≤ 12*C+2 ∧ (∀ v ∈ V, v.1 ≤ (2*C+1)*m) ∧
        s ≤ 56*C*R+2 ∧ Parses y V i t s := by
  intro N
  obtain ⟨m,hm,h⟩ := hc (max N 4)
  exact ⟨m,by omega,h,parse_low_interval h ha (by omega)⟩

end CollatzAlphabet
