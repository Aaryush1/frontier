import CommonClock
import PaletteDependence
import IndexedCoding

/-!
# Dependence among many endpoints with one parsing vocabulary

The monomials carrying the linear relation use the same variables as the
normalized endpoint clocks. All scalar coefficients of the parsed words
are common to every row. Their number, independent of the number of
segments, bounds the rank.
-/

namespace CollatzAlphabet
open Vocabulary Vocabulary.SequenceLattice CollatzVisits Finset
open scoped Classical

theorem parsed_dependence_seq {ι : Type} [Fintype ι] {q H R r : ℕ}
    (x N : ℕ → ℕ) (hN : ∀ n, 1 ≤ N n) (g : Scale BoundaryField)
    (hmem : ∀ y, Moderate N y → y ∈ g.ring)
    (V : ℕ → Finset Letter) (hq : ∀ n, #(V n) ≤ q)
    (hH : ∀ n, ∀ v ∈ V n, v.1 ≤ H*N n)
    (t k : ι → ℕ → ℕ) (ht : ∀ i n, t i n ≤ R*N n) (hk : ∀ i n, k i n ≤ t i n)
    (hp : ∀ i n, ∃ s ≤ r, Parses (bits (x n)) (V n) 0 (t i n) s)
    (hcard : 2*q+2 < Fintype.card ι) :
    ∃ (s : ℕ) (φ : Vocabulary.Poly (Fin s) →ₐ[ℚ] BoundaryField) (w : Place → Weight (Fin s))
      (E : Expn (Fin s)) (d : ι → Expn (Fin s)) (c : ι → ℚ) (Q : ι → Vocabulary.Poly (Fin s)),
      UnitMap g φ w ∧ (∀ i, c i ≠ 0) ∧
      (∀ i, mv φ (d i) * integral (fun n => (2:ℤ)^(t i n)) =
        algebraMap ℚ BoundaryField (c i) * mv φ E * integral (fun n => (3:ℤ)^(k i n))) ∧
      (∃ i, Q i ≠ 0) ∧ evaluate φ (fun i => integral (fun n => (T^[t i n] (x n) : ℤ))) Q = 0 := by
  choose D z a b p hD _ _ hab he using fun n =>
    indexed_coding (hN n) (hq n) (hH n) (fun i => t i n) (fun i => hp i n)
  let A := fun (i : ι) (j : Fin (2*r+1)) n => a n i j
  let B := fun (i : ι) (j : Fin (2*r+1)) n => b n i j
  let C := fun (v : ι × Fin (2*r+1)) n => z n (p n v.1 v.2)
  let X := fun (i : ι) n => (T^[t i n] (x n) : ℤ)
  let M := fun n => R*N n
  obtain ⟨s,φ,w,E,d,c,e,P,U,hc,hclock,hP⟩ := common_clock N hN g hmem t k ht hk A B
    (fun i j n => hab n i j)
  have hq' (n : ℕ) : #(univ.image (fun v => C v n)) ≤ 2*q+2 := by
    have hs : univ.image (fun v => C v n) ⊆ univ.image (z n) := by
      intro a ha
      obtain ⟨v,_,rfl⟩ := mem_image.mp ha
      exact mem_image_of_mem _ (mem_univ _)
    simpa using (card_le_card hs).trans card_image_le
  let γ := mv φ e * integral (fun n => (2:ℤ)^(M n) * D n)
  have hγ : γ ≠ 0 := mul_ne_zero (U.nz e) (denominator_ne M D hD)
  have eq (i : ι) : γ * integral (X i) = ∑ j, φ (P i j) * integral (C (i,j)) := by
    have h := padded_sum M (t i) D (X i) (A i) (B i) (fun j => C (i,j))
      (ht i) (fun n => he n i)
    unfold γ
    rw [mul_assoc,h,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_assoc,← hP]
  obtain ⟨Q,hQ,h⟩ := palette_dep φ (fun i => integral (X i)) C P hq' hcard hγ eq
  exact ⟨s,φ,w,E,d,c,Q,U,hc,hclock,hQ,h⟩

theorem parsed_dependence {ι : Type} [Fintype ι] {x q H R r : ℕ}
    (N : ℕ → ℕ) (hN : ∀ n, 1 ≤ N n) (g : Scale BoundaryField)
    (hmem : ∀ y, Moderate N y → y ∈ g.ring)
    (V : ℕ → Finset Letter) (hq : ∀ n, #(V n) ≤ q)
    (hH : ∀ n, ∀ v ∈ V n, v.1 ≤ H*N n)
    (t k : ι → ℕ → ℕ) (ht : ∀ i n, t i n ≤ R*N n) (hk : ∀ i n, k i n ≤ t i n)
    (hp : ∀ i n, ∃ s ≤ r, Parses (bits x) (V n) 0 (t i n) s)
    (hcard : 2*q+2 < Fintype.card ι) :
    ∃ (s : ℕ) (φ : Vocabulary.Poly (Fin s) →ₐ[ℚ] BoundaryField) (w : Place → Weight (Fin s))
      (E : Expn (Fin s)) (d : ι → Expn (Fin s)) (c : ι → ℚ) (Q : ι → Vocabulary.Poly (Fin s)),
      UnitMap g φ w ∧ (∀ i, c i ≠ 0) ∧
      (∀ i, mv φ (d i) * integral (fun n => (2:ℤ)^(t i n)) =
        algebraMap ℚ BoundaryField (c i) * mv φ E * integral (fun n => (3:ℤ)^(k i n))) ∧
      (∃ i, Q i ≠ 0) ∧ evaluate φ (fun i => integral (fun n => (T^[t i n] x : ℤ))) Q = 0 := by
  exact parsed_dependence_seq (fun _ => x) N hN g hmem V hq hH t k ht hk hp hcard

end CollatzAlphabet
