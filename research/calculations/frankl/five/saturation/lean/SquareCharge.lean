import SquareDef

/-!
# Directing charges towards short generators

Ordinary maximal points and shared subordinate points use the same
mechanism as FranklFive, with different price constants. At a short
point direct a surcharge through one chosen short generator.
-/

namespace FranklSquare
open Finset UnionClosed FranklGraph FranklTransversal
open FranklFour (senders charge)
open FranklFour.Minor (rows cap sender_data)
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
    {P B x y t s : Finset n} {h : n → n} {p : n} {m : ℕ}

lemma code_data (H : Base A G P h) (ht : t ∈ A) (hp : p ∈ senders A t B)
    (hs : s ∈ rows A p t x) :
    s ⊆ t ∧ senders A t B ⊆ t \ s ∧ t \ s ⊆ B ∩ x ∧
      ((senders A t B).card = 1 → senders A t B ⊂ t \ s) := by
  obtain ⟨hi,hx⟩ := mem_filter.mp hs
  obtain ⟨ha,hb,_⟩ := sender_data hp
  have hh : (⟨p,s⟩ : Entry n) ∈ FranklTransversal.Group A t B :=
    mem_filter.mpr ⟨mem_sigma.mpr ⟨ha,hi⟩,hb⟩
  obtain ⟨_,he,_,hsub,_⟩ := group_data hh
  have hm : senders A t B ⊆ t \ s := by
    intro q hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hq
    exact mem_sdiff.mpr ⟨(group_data hz).2.1.2.2.1,group_miss H.uc hz hh⟩
  refine ⟨he.2.1,hm,?_,?_⟩
  · intro q hq
    obtain ⟨qt,qs⟩ := mem_sdiff.mp hq
    exact mem_inter.mpr ⟨hsub hq,(mem_union.mp (hx qt)).resolve_left qs⟩
  intro hc
  obtain ⟨u,hu⟩ := extension_extra ht he
  obtain ⟨ut,us⟩ := mem_sdiff.mp hu
  have ne : u ≠ p := fun h => us (mem_insert.mpr (.inl h))
  refine ⟨hm,fun hle => ?_⟩
  have hs' := hle (mem_sdiff.mpr ⟨ut,fun h => us (mem_insert_of_mem h)⟩)
  exact (show 1 < (senders A t B).card from one_lt_card.mpr ⟨u,hs',p,hp,ne⟩).ne hc.symm

lemma count (H : Base A G P h) (ht : t ∈ A) (hp : p ∈ senders A t B)
    (hm : (B ∩ x).card ≤ m) :
    (rows A p t x).card ≤ cap m (senders A t B).card := by
  by_cases he : (rows A p t x).Nonempty
  · obtain ⟨s,hs⟩ := he
    obtain ⟨_,h₁,h₂,_⟩ := code_data H ht hp hs
    have hsub := h₁.trans h₂
    have hinj : Set.InjOn (fun u => t \ u) ↑(rows A p t x) := by
      intro u hu v hv heq
      change t \ u = t \ v at heq
      rw [←Finset.sdiff_sdiff_eq_self (code_data H ht hp hu).1,heq,
        Finset.sdiff_sdiff_eq_self (code_data H ht hp hv).1]
    have hpow := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2)
      (Nat.sub_le_sub_right hm (senders A t B).card)
    rw [cap]
    split
    · rename_i hc
      apply le_trans (b:=(Ioc (senders A t B) (B ∩ x)).card)
      · refine card_le_card_of_injOn (fun u => t \ u) ?_ hinj
        intro u hu
        obtain ⟨_,_,hs',hlt⟩ := code_data H ht hp hu
        exact mem_Ioc.mpr ⟨hlt hc,hs'⟩
      rw [card_Ioc_finset hsub]
      exact Nat.sub_le_sub_right hpow _
    apply le_trans (b:=(Icc (senders A t B) (B ∩ x)).card)
    · refine card_le_card_of_injOn (fun u => t \ u) ?_ hinj
      intro u hu
      obtain ⟨_,hl,hu',_⟩ := code_data H ht hp hu
      exact mem_Icc.mpr ⟨hl,hu'⟩
    rw [card_Icc_finset hsub]
    exact hpow
  rw [not_nonempty_iff_eq_empty.mp he,card_empty]
  exact Nat.zero_le _

lemma proper (hb : B.card = 5) (hx : x.card ≤ 5) (hne : B ≠ x) :
    (B ∩ x).card ≤ 4 := by
  by_contra! hh
  have he : B ∩ x = B := eq_of_subset_of_card_le inter_subset_left (by omega)
  have hs : B ⊆ x := he ▸ (show B ∩ x ⊆ x from inter_subset_right)
  exact hne (eq_of_subset_of_card_le hs (by omega))

def fee (x s t : Finset n) : ℚ := if t ⊆ s ∪ x then 120 else 0

lemma fee_lower (H : Base A G P h) (hs : s ∈ A) (ha : Unavailable A p s)
    (hx : x ∈ G) (hpx : p ∈ x) :
    120 ≤ ∑ t ∈ A.filter (Extends A s p), fee x s t := by
  obtain ⟨t,ht,he,hl⟩ := extension_exists ha (H.uc _ hs _ (H.gen.1 hx)) subset_union_left
    (mem_union_right _ hpx)
  have eq : (120:ℚ) = fee x s t := by rw [fee,if_pos hl]
  exact eq.le.trans (single_le_sum (f:=fee x s)
    (fun u _ => by unfold fee; split <;> norm_num) (mem_filter.mpr ⟨ht,he⟩))

lemma fee_total (A : Finset (Finset n)) (p : n) (x t : Finset n) :
    ∑ s ∈ Inputs A p t, fee x s t = (rows A p t x).card * (120:ℚ) := by
  unfold fee rows
  rw [← sum_filter,sum_const,nsmul_eq_mul]

def cap2 (A : Finset (Finset n)) (p : n) (t B : Finset n) :=
  if B.card = 5 then min (Inputs A p t).card (cap 4 (senders A t B).card)
  else (Inputs A p t).card

lemma two_caps (H : Base A G P h) (ht : t ∈ A) (hp : p ∈ senders A t B)
    (hx : x ∈ G) (hy : y ∈ G) (hne : x ≠ y) :
    (rows A p t x).card + (rows A p t y).card ≤
      (Inputs A p t).card + cap2 A p t B := by
  have hx' : (rows A p t x).card ≤ (Inputs A p t).card := card_filter_le _ _
  have hy' : (rows A p t y).card ≤ (Inputs A p t).card := card_filter_le _ _
  rw [cap2]
  split
  · rename_i hb
    by_cases he : B = x
    · exact Nat.add_le_add hx' (le_min hy' (count H ht hp (proper hb (H.small _ hy) (he ▸ hne))))
    rw [add_comm]
    exact Nat.add_le_add hy' (le_min hx' (count H ht hp (proper hb (H.small _ hx) he)))
  exact Nat.add_le_add hx' hy'

lemma sub_price (H : Base A G P h) (hp : p ∉ P) :
    ∃ w : Finset n → Finset n → ℚ,
      (∀ s ∈ A, Unavailable A p s → price G P p ≤ ∑ t ∈ A.filter (Extends A s p), w s t) ∧
      (∀ t ∈ A, ∀ B ∈ Blocks A t, p ∈ senders A t B →
        (∑ s ∈ Inputs A p t, w s t) ≤ price G P p / 2 *
          ((Inputs A p t).card + (cap2 A p t B : ℚ))) := by
  by_cases hsh : FranklQuartic.Shared G p
  · obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < (G.filter (p ∈ ·)).card from hsh)
    obtain ⟨gx,px⟩ := mem_filter.mp hx
    obtain ⟨gy,py⟩ := mem_filter.mp hy
    have hw : price G P p = 240 := by rw [price,if_neg hp,if_pos hsh]
    refine ⟨fun s t => fee x s t + fee y s t,?_,?_⟩
    · intro s hs ha
      rw [hw,sum_add_distrib]
      exact le_trans (by norm_num : (240:ℚ) ≤ 120+120)
        (add_le_add (fee_lower H hs ha gx px) (fee_lower H hs ha gy py))
    intro t ht B _ hB
    rw [hw,sum_add_distrib,fee_total,fee_total]
    have hb : ((rows A p t x).card : ℚ) + (rows A p t y).card ≤
        (Inputs A p t).card + (cap2 A p t B : ℚ) := by
      exact_mod_cast two_caps H ht hB gx gy hne
    linarith only [hb]
  exact ⟨fun _ _ => 0,by simp [price,hp,hsh]⟩

lemma Base.high (H : Base A G P h) (hp : p ∈ P) : High G p 2 := by
  intro S hs hit
  obtain ⟨t,ht,pt⟩ := mem_biUnion.mp (H.psub hp)
  obtain ⟨x,hx,px,_⟩ := H.gen.2 _ ht _ pt
  obtain ⟨u,hu⟩ := hit _ hx px
  have us := (mem_inter.mp hu).2
  by_contra! small
  have e : u = p := H.maximal _ hp u (by
    intro y hy py
    obtain ⟨v,hv⟩ := hit _ hy py
    have eq := card_le_one.mp (by omega : S.card ≤ 1) _ us _ (mem_inter.mp hv).2
    rw [eq]
    exact (mem_inter.mp hv).1)
  exact hs (e ▸ us)

theorem Base.flow (H : Base A G P h) : ∃ w, Flow A G P w := by
  choose! u hu hv using (fun p (hp : p ∉ P) => sub_price H hp)
  choose! z hz hpz hsz using (fun p (hp : Short G P p) => hp.2)
  refine ⟨fun p => if p ∈ P then
    (if Short G P p then fun s t => 1560 + 8 * fee (z p) s t
      else fun _ _ => 1620) else u p, ?_, ?_, ?_, ?_⟩
  · intro p _ s hs ha
    split
    · rename_i hp
      have hh : (2:ℚ) ≤ (A.filter (Extends A s p)).card := by
        exact_mod_cast many_targets H.gen H.uc (H.high hp) hs ha
      rw [price,if_pos hp]
      split
      · rename_i sh
        have hl := fee_lower H hs ha (hz p sh) (hpz p sh)
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
        linarith only [hh,hl]
      rw [sum_const,nsmul_eq_mul]
      linarith only [hh]
    exact hu _ ‹p ∉ P› _ hs ha
  · intro p hp np s t
    simp only [if_pos hp,if_neg np]
  · intro p sh
    refine ⟨z p,hz _ sh,hsz _ sh,?_⟩
    intro s t
    simp only [if_pos sh.1,if_pos sh,fee]
    split <;> norm_num
  intro t ht B hb p ht' hp
  simp only [charge,if_neg hp]
  exact hv p hp _ ht _ hb ht'

end
end FranklSquare
#print axioms FranklSquare.Base.flow
