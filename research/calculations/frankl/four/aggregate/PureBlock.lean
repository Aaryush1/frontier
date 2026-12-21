import aggregate.PrivateSender
import aggregate.PureArithmetic

/-!
# Pure block capacity

On a block without a light point, the individual sender bounds imply
that all charges fit inside the total price of the locks.
-/

namespace FranklFour
open Finset UnionClosed FranklGraph FranklTransversal
noncomputable section
open scoped Classical

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
  {P t B : Finset n} {h : n → n} {p : n} {w : n → Finset n → Finset n → ℚ}

private lemma high_here (hn : ¬(B ∩ Lights G P).Nonempty) (hp : p ∈ B) (hr : p ∈ P) :
    ¬ Light G p := fun hl ↦ hn ⟨p,mem_inter.mpr ⟨hp,mem_filter.mpr ⟨hr,hl⟩⟩⟩

private lemma corrected_bound (upper : Upper A G P w) (ht : t ∈ A) (hb : B ∈ Blocks A t)
    (hn : ¬(B ∩ Lights G P).Nonempty) (lo : 2 ≤ B.card) (hp : p ∈ senders A t B) :
    charge A w t p + (face P p - weight G P p) +
      (if (senders A t B).card = 1 then weight G P p else 0) ≤
      if p ∈ P then highAll B.card (senders A t B).card (B \ P).card (senders A t B \ P).card
      else subAll B.card (senders A t B).card := by
  by_cases hr : p ∈ P
  · have hh := high_here hn (sender_subset hp) hr
    have hv : weight G P p = 1 := by rw [weight,if_pos hr,if_neg hh]
    rw [face,if_pos hr,hv,sub_self,add_zero,if_pos hr,highAll]
    exact add_le_add_left ((upper.heavy _ ht _ hb _ hp hr hh).trans (min_le_right _ _)) _
  rw [face,if_neg hr,if_neg hr]
  have hu : weight G P p ≤ 3/5 := by
    rw [weight,if_neg hr]
    split <;> norm_num
  exact sub_majorant lo (point_nonneg _ _ _) hu (upper.sub _ ht _ hb _ hp hr)

private lemma corrected_total (base : Setup A G P h) (upper : Upper A G P w)
    (ht : t ∈ A) (hb : B ∈ Blocks A t) (hn : ¬(B ∩ Lights G P).Nonempty) :
    (∑ p ∈ senders A t B, (charge A w t p + (face P p - weight G P p) +
      (if (senders A t B).card = 1 then weight G P p else 0))) ≤ ∑ q ∈ B, face P q := by
  obtain ⟨lo,hi,dd⟩ := block_dimensions base ht hb
  have apos := card_pos.mpr (sender_exists hb)
  have rd : (senders A t B \ P).card ≤ (B \ P).card :=
    card_le_card (sdiff_subset_sdiff sender_subset (Subset.refl P))
  refine (sum_le_sum (fun _ hp ↦ corrected_bound upper ht hb hn lo hp)).trans ?_
  rw [sum_split_price,sum_face]
  exact total_majorant lo hi apos rd dd

/-- A private subordinate has price zero. Every one in the block
is a sender, so the correction over senders covers the full block. -/
private lemma corrected_prices (base : Setup A G P h) (ht : t ∈ A) (hb : B ∈ Blocks A t)
    (hn : ¬(B ∩ Lights G P).Nonempty) :
    (∑ p ∈ senders A t B, (face P p - weight G P p)) =
      ∑ p ∈ B, (face P p - weight G P p) := by
  apply sum_subset sender_subset
  intro p hp ns
  rw [sub_eq_zero]
  by_cases hr : p ∈ P
  · rw [face,if_pos hr,weight,if_pos hr,if_neg (high_here hn hp hr)]
  have sh : FranklQuartic.Shared G p :=
    by by_contra hpr; exact ns (private_sender base.gen base.uc ht hb hp hpr)
  rw [face,if_neg hr,weight,if_neg hr,if_pos sh]

private lemma paid_locks (base : Setup A G P h) (hb : B ∈ Blocks A t) :
    (∑ p ∈ B, weight G P p) ≤ (∑ p ∈ B ∩ Locks A t, weight G P p) +
      ∑ p ∈ senders A t B, if (senders A t B).card = 1 then weight G P p else 0 := by
  by_cases one : (senders A t B).card = 1
  · obtain ⟨p,hp⟩ := card_eq_one.mp one
    have hs : p ∈ senders A t B := by rw [hp];simp
    simp only [hp,sum_singleton]
    rw [←sum_erase_add _ _ (sender_subset hs)]
    exact add_le_add_left (sum_le_sum_of_subset_of_nonneg (lock_others base.uc hs)
      (fun _ _ _ ↦ point_nonneg _ _ _)) _
  have pos := card_pos.mpr (sender_exists hb)
  rw [lock_all base.uc (show 2 ≤ (senders A t B).card by omega)]
  simp [one]

theorem pure_nonpos (base : Setup A G P h) (upper : Upper A G P w)
    (ht : t ∈ A) (hb : B ∈ Blocks A t) (hn : ¬(B ∩ Lights G P).Nonempty) :
    net A (weight G P) w t B ≤ 0 := by
  have hu := corrected_total base upper ht hb hn
  rw [sum_add_distrib,sum_add_distrib,corrected_prices base ht hb hn,sum_sub_distrib] at hu
  unfold net
  linarith only [hu,paid_locks base hb]

end
end FranklFour
