import study.Footprint
import study.PriceSound

/-!
# Six shapes with explicit tables

Shape 11 branches according to the first marked point among 0, 1, 2.
Shape 13 branches on point 2. All other table choices are independent
of which points are marked.
-/
namespace FranklFour.High.Tab
open Finset

lemma branch {S : Finset Cell} {U : Cell} {h : Point → Option Point} {r : Table}
    {N B : Cell} (hm : Marked S U h) (hg : good r = true)
    (hc : r.petals.toFinset = S.image enc ∧ r.petals.Nodup ∧ r.need = enc N ∧ r.ban = enc B)
    (hn : N ⊆ U) (hb : Disjoint B U) : ∃ W, Prices S U h W := by
  apply sound ⟨hc.1,hc.2.1⟩ hg hm
  rw [Fits,hc.2.2.1,hc.2.2.2,←enc_inter,←enc_inter,inter_eq_left.mpr hn,
    disjoint_iff_inter_eq_empty.mp hb,enc_empty]
  exact ⟨rfl,rfl⟩

theorem shape00 {U : Cell} {h : Point → Option Point} (hm : Marked {{0,1}, {2,3}} U h) :
    ∃ W, Prices {{0,1}, {2,3}} U h W :=
  branch hm pass00A foot00A (empty_subset _) (by simp)

theorem shape01 {U : Cell} {h : Point → Option Point} (hm : Marked {{0,1}, {2,3,4}} U h) :
    ∃ W, Prices {{0,1}, {2,3,4}} U h W :=
  branch hm pass01A foot01A (empty_subset _) (by simp)

theorem shape06 {U : Cell} {h : Point → Option Point}
    (hm : Marked {{0,1}, {0,2,3}, {1,2,3}} U h) :
    ∃ W, Prices {{0,1}, {0,2,3}, {1,2,3}} U h W :=
  branch hm pass06A foot06A (empty_subset _) (by simp)

theorem shape11 {U : Cell} {h : Point → Option Point}
    (hm : Marked {{0,3,4}, {1,2,5}, {0,1,2}} U h) :
    ∃ W, Prices {{0,3,4}, {1,2,5}, {0,1,2}} U h W := by
  by_cases h0 : 0 ∈ U
  · exact branch hm pass11D foot11D (singleton_subset_iff.mpr h0) (by simp)
  by_cases h1 : 1 ∈ U
  · exact branch hm pass11C foot11C (singleton_subset_iff.mpr h1) (disjoint_singleton_left.mpr h0)
  by_cases h2 : 2 ∈ U
  · exact branch hm pass11B foot11B (singleton_subset_iff.mpr h2) (by simp [h0,h1])
  exact branch hm pass11A foot11A (empty_subset _) (by simp [h0,h1,h2])

theorem shape13 {U : Cell} {h : Point → Option Point}
    (hm : Marked {{0,1,4}, {0,2,3}, {1,2,3}} U h) :
    ∃ W, Prices {{0,1,4}, {0,2,3}, {1,2,3}} U h W := by
  by_cases h2 : 2 ∈ U
  · exact branch hm pass13B foot13B (singleton_subset_iff.mpr h2) (by simp)
  exact branch hm pass13A foot13A (empty_subset _) (disjoint_singleton_left.mpr h2)

theorem shape14 {U : Cell} {h : Point → Option Point}
    (hm : Marked {{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}} U h) :
    ∃ W, Prices {{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}} U h W :=
  branch hm pass14A foot14A (empty_subset _) (by simp)

end FranklFour.High.Tab
