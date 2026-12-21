import aggregate.Global
import minor.MinorPrice

/-!
# Simultaneous choice of charges

Each price construction can be made pointwise. The pointwise estimates
also control the whole array because each output bound refers to just
one point at a time.
-/

namespace FranklFour
open Finset FranklTransversal
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
  {P t B : Finset n} {h : n → n} {p : n}

/-- The remaining price construction at a heavy pivot. -/
def HeavyPrices (A G : Finset (Finset n)) (P : Finset n) : Prop :=
  ∀ p ∈ P, ¬ Light G p → ∃ w : Finset n → Finset n → ℚ,
    (∀ s ∈ A, Unavailable A p s → weight G P p ≤ ∑ t ∈ A.filter (Extends A s p), w s t) ∧
    (∀ t ∈ A, ∀ B ∈ Blocks A t, p ∈ senders A t B →
      (∑ s ∈ Inputs A p t, w s t) ≤ min ((Inputs A p t).card : ℚ)
        (highCap B.card (senders A t B).card (B \ P).card (senders A t B \ P).card))

private lemma pointwise (base : Setup A G P h) (heavy : HeavyPrices A G P) (hp : p ∈ Active A) :
    ∃ w : Finset n → Finset n → ℚ,
      (∀ s ∈ A, Unavailable A p s → weight G P p ≤ ∑ t ∈ A.filter (Extends A s p), w s t) ∧
      ∀ t ∈ A, ∀ B ∈ Blocks A t, p ∈ senders A t B →
        (p ∈ Lights G P → (∑ s ∈ Inputs A p t, w s t) ≤ (1/3) * (Inputs A p t).card) ∧
        (p ∈ P → ¬ Light G p → (∑ s ∈ Inputs A p t, w s t) ≤
          min ((Inputs A p t).card : ℚ)
            (highCap B.card (senders A t B).card (B \ P).card (senders A t B \ P).card)) ∧
        (p ∉ P → (∑ s ∈ Inputs A p t, w s t) ≤ weight G P p *
          min ((Inputs A p t).card : ℚ) (subCap B.card (senders A t B).card : ℚ)) := by
  by_cases hr : p ∈ P
  · by_cases hl : Light G p
    · obtain ⟨w,lo,hi⟩ := base.light_price hp (mem_filter.mpr ⟨hr,hl⟩)
      refine ⟨w,lo,?_⟩
      intro t ht B hb hs
      exact ⟨fun _ ↦ hi t ht B hb hs,fun _ hn ↦ (hn hl).elim,fun hn ↦ (hn hr).elim⟩
    obtain ⟨w,lo,hi⟩ := heavy p hr hl
    refine ⟨w,lo,?_⟩
    intro t ht B hb hs
    exact ⟨fun hm ↦ (hl (mem_filter.mp hm).2).elim,fun _ _ ↦ hi t ht B hb hs,fun hn ↦ (hn hr).elim⟩
  obtain ⟨w,lo,hi⟩ := base.sub_price hp hr
  refine ⟨w,lo,?_⟩
  intro t ht B hb hs
  exact ⟨fun hm ↦ (hr (mem_filter.mp hm).1).elim,fun hm ↦ (hr hm).elim,fun _ ↦ hi t ht B hb hs⟩

private lemma sender_active (hs : p ∈ senders A t B) : p ∈ Active A := by
  obtain ⟨s,ha⟩ := sender_pair hs
  exact (mem_sigma.mp (mem_filter.mp ha).1).1

theorem Setup.price_book (base : Setup A G P h) (heavy : HeavyPrices A G P) :
    ∃ w : n → Finset n → Finset n → ℚ, Upper A G P w ∧
      ∀ p ∈ Active A, ∀ s ∈ A, Unavailable A p s →
        weight G P p ≤ ∑ t ∈ A.filter (Extends A s p), w p s t := by
  choose! w lo hi using fun p (hp : p ∈ Active A) ↦ pointwise base heavy hp
  refine ⟨w,⟨?_,?_,?_⟩,lo⟩
  · intro t ht B hb p hs
    exact (hi p (sender_active hs) t ht B hb hs).1
  · intro t ht B hb p hs
    exact (hi p (sender_active hs) t ht B hb hs).2.1
  intro t ht B hb p hs
  exact (hi p (sender_active hs) t ht B hb hs).2.2

theorem Setup.no_rare (base : Setup A G P h) (heavy : HeavyPrices A G P)
    (mixed : ∀ w, Upper A G P w →
      (∑ t ∈ A, ∑ B ∈ (Blocks A t).filter (fun B ↦ (B ∩ Lights G P).Nonempty),
        net A (weight G P) w t B) ≤ 0) : False := by
  obtain ⟨w,up,lo⟩ := base.price_book heavy
  exact global_contradiction base up lo (mixed w up)

end
end FranklFour
