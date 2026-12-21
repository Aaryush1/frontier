import minor.MinorLight
import minor.MinorCodes

/-!
# Prices for light and subordinate pivots

A shared subordinate chooses two distinct supports. Give 3/10 to every
minimal extension lying below the union with each chosen support. In a
four-point block at least one support omits a point of the block. This
gives a better average bound when the block has one or two senders.
-/

namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
    {P B x y t s : Finset n} {h : n → n} {p : n}

namespace Minor

lemma proper (hb : B.card = 4) (hx : x.card ≤ 4) (hne : B ≠ x) :
    (B ∩ x).card ≤ 3 := by
  by_contra! hh
  have he : B ∩ x = B := eq_of_subset_of_card_le inter_subset_left (by omega)
  have hs : B ⊆ x := he ▸ (show B ∩ x ⊆ x from inter_subset_right)
  exact hne (eq_of_subset_of_card_le hs (by omega))

lemma two_caps (H : Setup A G P h) (ht : t ∈ A) (hp : p ∈ senders A t B)
    (hx : x ∈ G) (hy : y ∈ G) (hne : x ≠ y) :
    (rows A p t x).card + (rows A p t y).card ≤
      2 * min (Inputs A p t).card (subCap B.card (senders A t B).card) := by
  rw [mul_min_of_nonneg _ _ (show (0:ℕ) ≤ 2 by decide)]
  refine le_min ?_ ?_
  · rw [two_mul]
    exact Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)
  have cx := count H ht hp (x:=x) (card_le_card inter_subset_left)
  have cy := count H ht hp (x:=y) (card_le_card inter_subset_left)
  by_cases hb : B.card = 4 ∧ ((senders A t B).card = 1 ∨ (senders A t B).card = 2)
  · have hs : (rows A p t x).card ≤ cap 3 (senders A t B).card ∨
        (rows A p t y).card ≤ cap 3 (senders A t B).card := by
      by_cases he : B = x
      · exact .inr (count H ht hp (proper hb.1 (H.small _ hy) (he ▸ hne)))
      exact .inl (count H ht hp (proper hb.1 (H.small _ hx) he))
    obtain ⟨e,f|f⟩ := hb <;> norm_num [e,f,cap,subCap] at cx cy hs ⊢ <;> omega
  have he : subCap B.card (senders A t B).card = cap B.card (senders A t B).card := by
    by_cases ha : (senders A t B).card = 1
    · have hb' : B.card ≠ 4 := by omega
      simp [subCap,cap,ha,hb']
    have hb' : ¬(B.card = 4 ∧ (senders A t B).card = 2) := by omega
    rw [subCap,cap,if_neg ha,if_neg ha,if_neg hb']
  rw [he,two_mul]
  exact Nat.add_le_add cx cy

def fee (x s t : Finset n) : ℚ := if t ⊆ s ∪ x then 3/10 else 0

lemma fee_lower (H : Setup A G P h) (hs : s ∈ A) (ha : Unavailable A p s)
    (hx : x ∈ G) (hpx : p ∈ x) :
    3/10 ≤ ∑ t ∈ A.filter (Extends A s p), fee x s t := by
  obtain ⟨t,ht,he,hl⟩ := extension_exists ha (H.uc _ hs _ (H.gen.1 hx)) subset_union_left
    (mem_union_right _ hpx)
  have eq : (3:ℚ)/10 = fee x s t := by rw [fee,if_pos hl]
  exact eq.le.trans (single_le_sum (f:=fee x s)
    (fun u _ => by unfold fee; split <;> norm_num) (mem_filter.mpr ⟨ht,he⟩))

lemma fee_total (A : Finset (Finset n)) (p : n) (x t : Finset n) :
    ∑ s ∈ Inputs A p t, fee x s t = (rows A p t x).card * (3/10:ℚ) := by
  unfold fee rows
  rw [← sum_filter,sum_const,nsmul_eq_mul]

end Minor

theorem Setup.sub_price (H : Setup A G P h) (_ha : p ∈ Active A)
    (hp : p ∉ P) :
    ∃ w : Finset n → Finset n → ℚ,
      (∀ s ∈ A, Unavailable A p s → weight G P p ≤ ∑ t ∈ A.filter (Extends A s p), w s t) ∧
      (∀ t ∈ A, ∀ B ∈ Blocks A t, p ∈ senders A t B →
        (∑ s ∈ Inputs A p t, w s t) ≤ weight G P p *
          min ((Inputs A p t).card : ℚ) (subCap B.card (senders A t B).card : ℚ)) := by
  by_cases hsh : FranklQuartic.Shared G p
  · obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < (G.filter (p ∈ ·)).card from hsh)
    obtain ⟨gx,px⟩ := mem_filter.mp hx
    obtain ⟨gy,py⟩ := mem_filter.mp hy
    have hw : weight G P p = 3/5 := by rw [weight,if_neg hp,if_pos hsh]
    refine ⟨fun s t => Minor.fee x s t + Minor.fee y s t,?_,?_⟩
    · intro s hs ha
      rw [hw,sum_add_distrib]
      exact le_trans (by norm_num : (3:ℚ)/5 ≤ 3/10+3/10)
        (add_le_add (Minor.fee_lower H hs ha gx px) (Minor.fee_lower H hs ha gy py))
    intro t ht B _ hB
    rw [hw,sum_add_distrib,Minor.fee_total,Minor.fee_total]
    have hb : ((Minor.rows A p t x).card : ℚ) + (Minor.rows A p t y).card ≤
        2 * min ((Inputs A p t).card : ℚ) (subCap B.card (senders A t B).card : ℚ) := by
      exact_mod_cast Minor.two_caps H ht hB gx gy hne
    linarith only [hb]
  exact ⟨fun _ _ => 0,by simp [weight,hp,hsh]⟩

end
end FranklFour
