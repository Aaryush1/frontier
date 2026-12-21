import GraphWeights

/-!
# Three occurrences per point, with different weights at each generator

Each generator u has a positive allowance b, independent of the other
generators. A nonempty hit of u earns at least half that allowance.
When necessary, a second step in the same fiber supplies the rest.
-/

open Finset UnionClosed FranklGraph FranklLinear FranklResidual FranklWeights
open scoped Classical
namespace FranklOverlap
noncomputable section

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
variable {s t u v x y : Finset n} {W : Weights n} {b : ℕ}


structure Plan (G : Finset (Finset n)) (u : Finset n) (W : Weights n) (b : ℕ) : Prop where
  pos : 0 < b
  room : 2*b < mass W u u
  hit : ∀ v ∈ G, (u ∩ v).Nonempty → b ≤ 2*mass W u (u ∩ v)
  pair : ∀ v ∈ G, v ≠ u → 2*mass W u (u ∩ v) ≤ mass W u u
  triple : ∀ x ∈ G, ∀ y ∈ G, u ≠ x → u ≠ y → x ≠ y →
    mass W u (u ∩ x ∩ y) ≤ b
  extra : ∀ v ∈ G, v ≠ u → 2*b + mass W u (u ∩ v) ≤ mass W u u

omit [DecidableEq n] in
lemma below {s t : Finset n} (W : Weights n) (u : Finset n) (hs : s ⊆ t) :
    mass W u s ≤ mass W u t :=
  sum_le_sum_of_subset_of_nonneg hs (by intros;omega)

lemma Plan.low (p : Plan G u W b) (gen : Generates A G) (hs : s ∈ A)
    (h : (u ∩ s).Nonempty) : b ≤ 2*mass W u (u ∩ s) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨hu,hx⟩ := mem_inter.mp hi
  obtain ⟨v,hv,hvi,hvs⟩ := gen.2 _ hs _ hx
  apply (p.hit v hv ⟨i,mem_inter.mpr ⟨hu,hvi⟩⟩).trans
  exact Nat.mul_le_mul_left 2 (below W u (inter_subset_inter (Subset.refl _) hvs))

lemma Plan.cap (p : Plan G u W b) (gv : v ∈ G) (ne : v ≠ u)
    (h : s ⊆ u) (hv : s ⊆ v) : 2*mass W u s ≤ mass W u u :=
  le_trans (Nat.mul_le_mul_left 2 (below W u (subset_inter h hv))) (p.pair _ gv ne)

lemma Plan.big_fresh (p : Plan G u W b) (c : Clean G u s)
    (h : mass W u u < 2*mass W u (u \ s)) : Fresh G u s := by
  refine ⟨c,?_⟩
  intro y gy he
  by_contra hy
  exact not_le_of_gt h (p.cap gy hy sdiff_subset (he ▸ sdiff_subset))

lemma Plan.score_lt (p : Plan G u W b) (gen : Generates A G)
    (uc : IsUnionClosed A) (rare : Rare A) (hu : u ∈ G) :
    (∑ s ∈ A, score W G u s) < ∑ s ∈ A, mass W u (u \ s) := by
  rw [score_sum,absent_sum]
  have hh (i) (hi : i ∈ u) :
      (A.filter (Regular G u i)).card + (A.filter (Double G u i)).card +
      (A.filter (PartialRow u i)).card < (A.filter (i ∉ ·)).card := by
    have h := row_bound gen uc hu hi
    have r := rare i
    have c := card_filter_add_card_filter_not (s:=A) (i ∈ ·)
    omega
  apply sum_lt_sum (fun i hi ↦ Nat.mul_le_mul_left _ (hh i hi).le)
  have ex : ∃ i ∈ u, 0 < W u i := by
    by_contra! hn
    have hz : mass W u u = 0 := sum_eq_zero (fun i hi ↦ Nat.eq_zero_of_le_zero (hn i hi))
    have := p.room
    omega
  obtain ⟨i,hi,hp⟩ := ex
  exact ⟨i,hi,Nat.mul_lt_mul_of_pos_left (hh i hi) hp⟩

end
end FranklOverlap
