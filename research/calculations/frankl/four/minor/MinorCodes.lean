import QuarticDef

/-!
# Counting extensions under one support

For a fixed output row t and a block B, write Z for the senders. Every
input row s for the pivot gives a different code t ∖ s. When t lies
under s ∪ x, all codes are in the interval from Z to B ∩ x. For a
singleton Z, unavailability excludes the lower endpoint.
-/

namespace FranklFour.Minor
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal
noncomputable section
open scoped Classical
variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)}
    {P B x t s : Finset n} {h : n → n} {p : n} {m : ℕ}

def rows (A : Finset (Finset n)) (p : n) (t x : Finset n) :=
  (Inputs A p t).filter fun s => t ⊆ s ∪ x

def cap (b a : ℕ) : ℕ := if a = 1 then 2^(b-a)-1 else 2^(b-a)

lemma sender_data (hp : p ∈ senders A t B) : p ∈ Active A ∧ Lost A t p = B ∧ p ∈ B := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  exact ⟨(mem_sigma.mp (mem_filter.mp ha).1).1,(group_data ha).2.2.1,
    (group_data ha).2.2.2.2⟩

lemma sender_subset (A : Finset (Finset n)) (t B : Finset n) :
    senders A t B ⊆ B := fun _ hp => (sender_data hp).2.2

lemma code_data (H : Setup A G P h) (ht : t ∈ A) (hp : p ∈ senders A t B)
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

lemma count (H : Setup A G P h) (ht : t ∈ A) (hp : p ∈ senders A t B)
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

end
end FranklFour.Minor
