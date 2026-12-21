import TwoCost
import Improved

/-!
# Selecting a second coordinate

Under a putative frequency cap below half, there is a nonempty row
missing the most frequent point. Apply the general 0.4005 bound inside
this closed subfamily.
-/
open Real Finset FranklEntropy
namespace FranklPoint

theorem exists_second {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (huc : IsUnionClosed F) (hne : HasNonemptySet F) (h0 : ∅ ∈ F)
    (i : α) (d a : ℝ) (hd : d < 1/2) (hf : elementFreq F i ≤ d)
    (hi : ∀ j, elementFreq F j ≤ elementFreq F i) (ha : a ≤ 1)
    (heq : a * elementFreq F i = 0.4005) :
    ∃ j, TiltBound F i j d (a * elementFreq F j) := by
  let B := F.filter (i ∉ ·)
  have hu : IsUnionClosed B := by
    intro x hx y hy
    obtain ⟨hx, hxi⟩ := mem_filter.mp hx
    obtain ⟨hy, hyi⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨huc _ hx _ hy, fun h => (mem_union.mp h).elim hxi hyi⟩
  have hm : (0:ℝ) < F.card := by exact_mod_cast card_pos_of_hasNonemptySet hne
  have hm2 : (2:ℝ) ≤ F.card := by
    obtain ⟨s, hs, h⟩ := hne
    exact_mod_cast one_lt_card.mpr ⟨s, hs, ∅, h0, nonempty_iff_ne_empty.mp h⟩
  have hb : ((F.filter (i ∈ ·)).card : ℝ) + B.card = (F.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := F) (i ∈ ·)
  have hf' := (div_le_iff₀ hm).mp (show _ / (F.card : ℝ) ≤ d from hf)
  have hb' : (1-d)*F.card ≤ B.card := by linarith
  have hn : HasNonemptySet B := by
    have h1 : (1:ℝ) < B.card := by linarith [mul_lt_mul_of_pos_right hd hm]
    obtain ⟨s, hs, t, ht, hst⟩ := one_lt_card.mp (by exact_mod_cast h1 : 1 < B.card)
    by_cases h : s = ∅
    · exact ⟨t, ht, nonempty_iff_ne_empty.mpr (fun hh => hst (h.trans hh.symm))⟩
    · exact ⟨s, hs, nonempty_iff_ne_empty.mpr h⟩
  obtain ⟨j,hj⟩ := Frankl4005.frequency B hu hn
  refine ⟨j, hf', ?_, ?_⟩
  · have hsecond : elementFreq F j ≤ d + a * elementFreq F j - 0.4005 := by
      linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (hi j))]
    exact (div_le_iff₀ hm).mp hsecond
  · have hbm : (0:ℝ) < B.card := by exact_mod_cast card_pos_of_hasNonemptySet hn
    have hi' := (lt_div_iff₀ hbm).mp (show 4005/10000 < _ / (B.card : ℝ) from hj)
    change _ ≤ ((B.filter (j ∈ ·)).card : ℝ)
    linarith

end FranklPoint
#print axioms FranklPoint.exists_second
