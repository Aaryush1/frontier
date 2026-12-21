import QuarticDef

/-!
# Small clutters with empty intersection

In a minimal collection with empty intersection each petal has a
point missed by that petal and present in all the others. This gives
at most four petals when each petal has size at most three, with the
four-petal case determined up to relabeling.
-/

namespace FranklFour
open Finset

variable {n : Type*} [DecidableEq n] {S C : Finset (Finset n)} {e f : Finset n}

def Misses (S : Finset (Finset n)) : Prop := ∀ q, ∃ e ∈ S, q ∉ e

lemma two_miss (sep : ¬ (e ∩ f).Nonempty) : Misses {e,f} := by
  intro q
  by_cases h : q ∈ e
  · exact ⟨f,by simp,fun g => sep ⟨q,mem_inter.mpr ⟨h,g⟩⟩⟩
  exact ⟨e,by simp,h⟩

lemma misses_pair (he : e ∈ S) (hf : f ∈ S) (size : S.card = 2)
    (ne : e ≠ f) (miss : Misses S) : ¬ (e ∩ f).Nonempty := by
  rintro ⟨q,hq⟩
  have sub : ({e,f} : Finset (Finset n)) ⊆ S := insert_subset he (singleton_subset_iff.mpr hf)
  have eq := eq_of_subset_of_card_le sub (by simp [ne,size])
  obtain ⟨g,hg,ng⟩ := miss q
  rw [← eq,mem_insert,mem_singleton] at hg
  obtain ⟨qe,qf⟩ := mem_inter.mp hq
  rcases hg with rfl|rfl
  · exact ng qe
  exact ng qf

lemma minimal_misses (miss : Misses C) :
    ∃ S ⊆ C, Misses S ∧ ∀ e ∈ S, ¬ Misses (S.erase e) := by
  classical
  let I := C.powerset.filter Misses
  obtain ⟨S,hs,hmin⟩ := exists_min_image I card
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,miss⟩⟩
  obtain ⟨sc,ms⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp sc
  refine ⟨S,sub,ms,?_⟩
  intro e he hm
  exact (card_erase_lt_of_mem he).not_ge
    (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),hm⟩))

lemma private_point (miss : Misses S) (min : ∀ e ∈ S, ¬ Misses (S.erase e))
    (he : e ∈ S) : ∃ q, q ∉ e ∧ ∀ f ∈ S, f ≠ e → q ∈ f := by
  have h := min e he
  unfold Misses at h
  push Not at h
  obtain ⟨q,hq⟩ := h
  obtain ⟨g,hg,ng⟩ := miss q
  have ge : g = e := by
    by_contra ne
    exact ng (hq g (mem_erase.mpr ⟨ne,hg⟩))
  exact ⟨q,ge ▸ ng,fun f hf ne => hq f (mem_erase.mpr ⟨ne,hf⟩)⟩

lemma four_corners [Nonempty n] (miss : Misses S) (min : ∀ e ∈ S, ¬ Misses (S.erase e))
    (size : ∀ e ∈ S, e.card ≤ 3) (many : 4 ≤ S.card) :
    S.card = 4 ∧ ∃ v : Finset n, v.card = 4 ∧ S = v.powersetCard 3 := by
  choose! z hz using (fun e (he : e ∈ S) => private_point miss min he)
  let v := S.image z
  have inj : Set.InjOn z (↑S : Set (Finset n)) := by
    intro e he f hf eq
    by_contra ne
    apply (hz f hf).1
    rw [← eq]
    exact (hz e he).2 f hf (Ne.symm ne)
  have count : v.card = S.card := card_image_of_injOn inj
  have in_v (e) (he : e ∈ S) : z e ∈ v := mem_image_of_mem _ he
  have sub (e) (he : e ∈ S) : v.erase (z e) ⊆ e := by
    intro q hq
    obtain ⟨ne,qv⟩ := mem_erase.mp hq
    obtain ⟨f,hf,rfl⟩ := mem_image.mp qv
    exact (hz f hf).2 e he (fun h => ne (congrArg z h.symm))
  obtain ⟨e,he⟩ := card_pos.mp (by omega : 0 < S.card)
  have sc : S.card = 4 := by
    have h := (card_le_card (sub e he)).trans (size e he)
    have hc := card_erase_add_one (in_v e he)
    omega
  have vc : v.card = 4 := count.trans sc
  refine ⟨sc,v,vc,eq_of_subset_of_card_le ?_ ?_⟩
  · intro f hf
    have hc := card_erase_add_one (in_v f hf)
    have eq := eq_of_subset_of_card_le (sub f hf) (by have := size f hf; omega)
    have hv : f ⊆ v := eq ▸ erase_subset _ _
    exact mem_powersetCard.mpr ⟨hv,by rw [← eq]; omega⟩
  rw [card_powersetCard,vc,sc]
  decide

end FranklFour
#print axioms FranklFour.four_corners
