import «class».Projection
import QuarticDef

/-!
# Selecting maximal columns and reducing the conjecture

Choose a point dominating each nonempty incidence column. Any nonempty
row hitting at most two of the chosen points would map rows missing both
injectively to rows containing both, contradicting strict rarity.
-/

namespace FranklFour
open Finset UnionClosed FranklGraph FranklLinear FranklTransversal FranklQuartic

variable {n : Type*} [DecidableEq n] {A G : Finset (Finset n)} {x y P : Finset n} {p q : n}
  {h : n → n}

def maximalSet (A : Finset (Finset n)) : Finset n :=
  (Active A).filter fun p => ∀ q ∈ Active A, col A p ⊆ col A q → col A p = col A q

lemma choose_maximal (hp : p ∈ Active A) :
    ∃ q ∈ maximalSet A, ∀ x ∈ A, p ∈ x → q ∈ x := by
  let K := (Active A).filter (fun q => col A p ⊆ col A q)
  obtain ⟨q,hq,max⟩ := exists_max_image K (fun q => (col A q).card)
    ⟨p,mem_filter.mpr ⟨hp,Subset.rfl⟩⟩
  obtain ⟨aq,pq⟩ := mem_filter.mp hq
  refine ⟨q,mem_filter.mpr ⟨aq,?_⟩,fun _ hx px => (col_of_row hx).mp (pq ((col_of_row hx).mpr px))⟩
  intro r ar qr
  exact eq_of_subset_of_card_le qr (max r (mem_filter.mpr ⟨ar,pq.trans qr⟩))

lemma maximal_through (sep : Separate A) (gen : Generates A G) (hp : p ∈ maximalSet A)
    (all : ∀ x ∈ G, p ∈ x → q ∈ x) : q = p := by
  obtain ⟨ap,max⟩ := mem_filter.mp hp
  have force (s) (hs : s ∈ A) (ps : p ∈ s) : q ∈ s := by
    obtain ⟨x,hx,px,xs⟩ := gen.2 s hs p ps
    exact xs (all x hx px)
  obtain ⟨s,hs,ps⟩ := mem_biUnion.mp ap
  have aq := act_of_point hs (force s hs ps)
  apply Eq.symm
  apply sep p ap q aq (max q aq ?_)
  intro x hx
  obtain ⟨ha,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨ha,force _ ha hp⟩

lemma cover_two {t : Finset n} (hn : t.Nonempty) (hs : #t ≤ 2) :
    ∃ i ∈ t, ∃ j ∈ t, ∀ a ∈ t, a = i ∨ a = j := by
  obtain ⟨i,hi⟩ := hn
  by_cases h : (t.erase i).Nonempty
  · obtain ⟨j,hj⟩ := h
    have hc := card_erase_add_one hi
    exact ⟨i,hi,j,(mem_erase.mp hj).2,fun a ha => or_iff_not_imp_left.mpr
      (fun h => card_le_one.mp (by omega : #(t.erase i) ≤ 1)
        a (mem_erase.mpr ⟨h,ha⟩) j hj)⟩
  exact ⟨i,hi,i,hi,fun a ha => .inl (by
    by_contra he
    exact h ⟨a,mem_erase.mpr ⟨he,ha⟩⟩)⟩

theorem three_maximal (uc : IsUnionClosed A) (rare : Rare A)
    (dom : ∀ u ∈ Active A, h u ∈ P ∧ ∀ s ∈ A, u ∈ s → h u ∈ s)
    (hx : x ∈ A) (hex : x.Nonempty) : 3 ≤ (x ∩ P).card := by
  obtain ⟨p,hp⟩ := hex
  obtain ⟨hh,ph⟩ := dom p (act_of_point hx hp)
  have hne : (x ∩ P).Nonempty := ⟨h p,mem_inter.mpr ⟨ph _ hx hp,hh⟩⟩
  by_contra! hshort
  obtain ⟨i,hi,j,hj,hcover⟩ := cover_two hne (by omega)
  let B := (A.filter (j ∉ ·)).filter (i ∉ ·)
  let C := (A.filter (i ∈ ·)).filter (j ∈ ·)
  have miss (Y : Finset n) (hy : Y ∈ B) (a : n) (ha : a ∈ Y) : a ∉ x := by
    intro hax
    obtain ⟨hb,hb'⟩ := dom a (act_of_point hx hax)
    obtain ⟨hy,hiy⟩ := mem_filter.mp hy
    obtain ⟨hy,hjy⟩ := mem_filter.mp hy
    have hby := hb' _ hy ha
    rcases hcover (h a) (mem_inter.mpr ⟨hb' _ hx hax,hb⟩) with he|he
    · exact hiy (he ▸ hby)
    exact hjy (he ▸ hby)
  have le : #B ≤ #C := by
    apply card_le_card_of_injOn (fun Y => Y ∪ x)
    · intro Y hy
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨uc _ (mem_filter.mp (mem_filter.mp hy).1).1 _ hx,
          mem_union_right _ (mem_inter.mp hi).1⟩,mem_union_right _ (mem_inter.mp hj).1⟩
    intro Y hy Z hz he
    change Y ∪ x = Z ∪ x at he
    ext a
    constructor
    · intro h
      have hm := mem_union_left x h
      rw [he] at hm
      exact (mem_union.mp hm).resolve_right (miss Y hy a h)
    intro h
    have hm := mem_union_left x h
    rw [← he] at hm
    exact (mem_union.mp hm).resolve_right (miss Z hz a h)
  have same : (A.filter (i ∈ ·)).filter (j ∉ ·) = (A.filter (j ∉ ·)).filter (i ∈ ·) := by
    ext Y
    simp only [mem_filter]
    tauto
  have h1 := A.card_filter_add_card_filter_not (j ∈ ·)
  have h2 := (A.filter (i ∈ ·)).card_filter_add_card_filter_not (j ∈ ·)
  have h3 := (A.filter (j ∉ ·)).card_filter_add_card_filter_not (i ∈ ·)
  rw [same] at h2
  have h4 := rare i
  have h5 := rare j
  unfold B C at le
  omega

lemma reduce_quartic (uc : IsUnionClosed A) (gen : Generates A G) (small : Limit G)
    (rare : Rare A) (hne : (Active A).Nonempty) :
    ∃ (A' G' : Finset (Finset n)) (P : Finset n) (h : n → n), Setup A' G' P h := by
  obtain ⟨B,H,ub,gb,sb,rb,nb,sep⟩ := eliminate_twins uc gen small rare hne
  obtain ⟨p,hp⟩ := nb
  let _ : Nonempty n := ⟨p⟩
  choose! h hh using
    (fun u (hu : u ∈ Active B) => choose_maximal hu)
  exact ⟨B,H,maximalSet B,h,ub,gb,rb,sb,⟨_,(hh p hp).1⟩,filter_subset _ _,
    fun _ hq _ all => maximal_through sep gb hq all,hh,
      fun _ hx ne => three_maximal ub rb hh hx ne⟩

theorem four_half [Nonempty n]
    (contr : ∀ (A G : Finset (Finset n)) (P : Finset n) (h : n → n), Setup A G P h → False)
    (hne : A ≠ {∅}) (uc : IsUnionClosed A) (gen : Generates A G)
    (small : ∀ x ∈ G, x.card ≤ 4) :
    ∃ i, (1 / 2 : ℚ) * A.card ≤ (A.filter (i ∈ ·)).card := by
  by_contra! he
  have rare : Rare A := by
    intro p
    have hq : 2 * ((A.filter (p ∈ ·)).card : ℚ) < A.card := by linarith [he p]
    exact_mod_cast hq
  have ne : (Active A).Nonempty := by
    by_contra nn
    obtain ⟨p⟩ := ‹Nonempty n›
    have hp := rare p
    have sub : A ⊆ {∅} := by
      intro s hs
      apply mem_singleton.mpr
      exact eq_empty_of_forall_notMem (fun q hq => nn ⟨q,act_of_point hs hq⟩)
    exact hne (eq_of_subset_of_card_le sub (by rw [card_singleton]; omega))
  obtain ⟨B,H,P,h,c⟩ := reduce_quartic uc gen small rare ne
  exact contr B H P h c

end FranklFour
#print axioms FranklFour.three_maximal
#print axioms FranklFour.reduce_quartic
#print axioms FranklFour.four_half
